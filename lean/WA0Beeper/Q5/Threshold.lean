import WA0Beeper.Trials
import WA0Beeper.Tables.Actions

/-! The trial with parameter `k = 2^e` reads the first-row threshold at width `2*k`. -/

namespace WA0Beeper.Q5
open FiniteTable

theorem small_period {d : Nat} (hd : d ≤ 4) : period d 1 < 32 := by
  obtain ⟨i, hi, eq⟩ := period_is_power_two tables d 1 _ (period_spec ..)
  rw [eq]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i < 5)

/-- Rows within the last `2^e` places vanish at column `2^e`. -/
private theorem near_end {d a e : Nat} (ha : a < 2^d) (h : 2^d ≤ a + 2^e) :
    (tables d).mul a (2^e) = 0 := by
  have hb := (tables d).period_bound ha (period_spec d a)
  obtain ⟨i, _, eq⟩ := period_is_power_two tables d a _ (period_spec ..)
  rw [zero_iff, eq]
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega))

/-- While each intermediate row has a zero at column `a`, its next
entry in column `a+1` is the same as in column one. -/
private theorem consecutive {N a b : Nat} (T : FiniteTable N) (hb : 0 < b)
    (h : a + b < N) (hz : ∀ i, 0 < i → i < b → T.mul (a+i) a = 0) :
    T.mul a b = a + b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases z : b = 0
    · subst b
      rw [T.mul_one, Nat.mod_eq_of_lt h]
    have prev := ih (by omega) (by omega) (fun i hi hi' => hz i hi (by omega))
    rw [T.row_recurrence, prev, T.periodic_of_zero (hz b (by omega) (by omega)),
      T.mul_one, Nat.mod_eq_of_lt (by omega : a+b+1 < N), Nat.add_assoc]

/-- In the table of width `4k`, row `k` begins at `k+1` and reaches `2k`
without a skip. One lift from width `2k` bounds the intermediate periods. -/
private theorem first_quarter (e : Nat) {b : Nat} (hb : 0 < b) (fit : b ≤ 2^e) :
    (tables (e+2)).mul (2^e) b = 2^e + b := by
  have big : 2^(e+2) = 2^e * 4 := by rw [Nat.pow_add]
  have med : 2^(e+1) = 2^e * 2 := Nat.pow_succ ..
  apply consecutive _ hb (by omega)
  intro i pos lt
  let a := 2^e + i
  have ha : a < 2^(e+1) := by unfold a; omega
  have bound := (tables (e+1)).period_bound ha (period_spec (e+1) a)
  obtain ⟨j, _, hj⟩ := period_is_power_two tables (e+1) a _ (period_spec ..)
  have small : j < e := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    unfold a at *
    omega
  change (tables (e+2)).mul a (2^e) = 0
  rw [zero_iff]
  rcases period_stays_or_doubles (tables (e+2)) (tables (e+1))
      (period_spec _ a) (period_spec _ a) with eq | eq
  · rw [eq, hj]
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt small)
  · rw [eq, hj, Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow 2 small

/-- The period at this row is exactly `2k`. It cannot be smaller since
the entry in column `k` is nonzero. -/
private theorem quarter_period (e : Nat) : period (e+2) (2^e) = 2^(e+1) := by
  have bound := (tables (e+2)).period_bound
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : e < e+2)) (period_spec ..)
  obtain ⟨i, _, eq⟩ := period_is_power_two tables (e+2) (2^e) _ (period_spec ..)
  have ne : ¬ i ≤ e := by
    intro le
    have z : (tables (e+2)).mul (2^e) (2^e) = 0 :=
      (zero_iff ..).mpr (eq ▸ Nat.pow_dvd_pow 2 le)
    rw [first_quarter e (Nat.two_pow_pos e) (Nat.le_refl _)] at z
    have := Nat.two_pow_pos e
    omega
  have lt : i < e+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have := Nat.two_pow_pos e
    omega
  rw [eq, show i=e+1 by omega]

/-- A short calculation at width 32. The three large rows used here
are obtained from the same period estimates as the general trial. -/
private theorem four_four : (tables 5).mul 4 4 = 8 := by
  have h8 : (tables 5).mul 8 8 = 16 := first_quarter 3 (by decide) (by decide)
  have h16 : (tables 5).mul 16 8 = 24 := by
    apply consecutive _ (by decide) (by decide)
    intro i pos lt
    exact near_end (e:=4) (by omega) (by omega)
  have h24 (i : Nat) (hi : 0 < i) (lt : i < 8) : (tables 5).mul 24 i = 24+i := by
    apply consecutive _ hi (by omega)
    intro j pos lj
    rw [zero_iff]
    exact Nat.dvd_trans ((zero_iff ..).mp (near_end (e:=3) (by omega) (by omega)))
      (by decide : (2:Nat)^3 ∣ 24)
  have z24 : (tables 5).mul 24 8 = 0 := near_end (e:=3) (by decide) (by decide)
  have z30 : (tables 5).mul 30 6 = 0 := by
    rw [zero_iff]
    exact Nat.dvd_trans ((zero_iff ..).mp (near_end (e:=1) (by decide) (by decide)))
      (by decide : (2:Nat)^1 ∣ 6)
  have z31 : (tables 5).mul 31 7 = 0 := by
    rw [zero_iff]
    exact Nat.dvd_trans ((zero_iff ..).mp (near_end (e:=0) (by decide) (by decide)))
      (by decide : (2:Nat)^0 ∣ 7)
  have h73 : (tables 5).mul 7 3 = 24 := by
    rw [(tables 5).row_recurrence 7 2, (tables 5).row_recurrence 7 1, (tables 5).mul_one]
    change (tables 5).mul ((tables 5).mul 8 8) 8 = 24
    rw [h8, h16]
  have z7 : (tables 5).mul 7 4 = 0 := by
    rw [(tables 5).row_recurrence 7 3, h73]
    exact z24
  have h62 : (tables 5).mul 6 2 = 24 := by
    rw [(tables 5).row_recurrence 6 1, (tables 5).mul_one]
    exact ((tables 5).periodic_of_zero z7 3).trans h73
  have z6 : (tables 5).mul 6 4 = 0 := by
    rw [(tables 5).row_recurrence 6 3, (tables 5).row_recurrence 6 2, h62,
      h24 7 (by decide) (by decide)]
    exact z31
  have h52 : (tables 5).mul 5 2 = 24 := by
    rw [(tables 5).row_recurrence 5 1, (tables 5).mul_one]
    exact ((tables 5).periodic_of_zero z6 2).trans h62
  have z5 : (tables 5).mul 5 4 = 0 := by
    rw [(tables 5).row_recurrence 5 3, (tables 5).row_recurrence 5 2, h52,
      h24 6 (by decide) (by decide)]
    exact z30
  apply consecutive _ (by decide) (by decide)
  intro i pos lt
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl
  · exact z5
  · exact z6
  · exact z7

/-- An entry equal to half the width fixes its valuation in every lift. -/
private theorem action_at {d a x r : Nat} (hr : r+1 ≤ d)
    (eq : (tables (r+1)).mul a (2^x) = 2^r) : act tables d a x = r := by
  have lo : r ≤ act tables d a x := by
    rw [le_act_iff tables d a x r (by omega), ← project (Nat.le_succ r), eq, Nat.mod_self]
  have hi : ¬ r+1 ≤ act tables d a x := by
    rw [le_act_iff tables d a x _ hr, eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  omega

/-- Row 5 at column 8 and row 1 at column 16 have the same capped valuation. -/
private theorem row_five {d : Nat} (hd : 5 ≤ d) :
    act tables d 5 3 = act tables d 1 4 := by
  have big : 32 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have succ (a x : Nat) (ha : a+1 < 2^d) :
      act tables d (a+1) (act tables d a x) = act tables d a (act tables d 1 x) := by
    have eq := act_application tables d a 1 x
    rwa [(tables d).mul_one, Nat.mod_eq_of_lt ha] at eq
  have a10 : act tables d 1 0 = 1 :=
    action_at (by omega) ((tables 2).mul_one 1)
  have a11 : act tables d 1 1 = 2 := by
    apply action_at (by omega)
    rw [(tables 3).row_recurrence 1 1, (tables 3).mul_one]
    exact first_quarter 1 (b:=2) (by decide) (by decide)
  have a30 : act tables d 3 0 = 2 :=
    action_at (by omega) ((tables 3).mul_one 3)
  have a31 : act tables d 3 1 = 3 := by
    apply action_at (by omega)
    rw [(tables 4).row_recurrence 3 1, (tables 4).mul_one]
    exact first_quarter 2 (b:=4) (by decide) (by decide)
  have a21 : act tables d 2 1 = 2 := by
    have h := succ 1 0 (by omega)
    rwa [a10, a11] at h
  -- The product 3 ⋆ 2 agrees with 8 modulo 32. Its action on 3
  -- therefore agrees with the action of 8, which is still below 5.
  have a32 : act tables d 3 2 = 4 := by
    have eight : act tables d 8 3 = 4 :=
      action_at hd (first_quarter 3 (b:=8) (by decide) (by decide))
    have same : congruent d 5 8 ((tables d).mul 3 2) := by
      rw [congruent, Nat.min_eq_left hd, project hd, (tables 5).row_recurrence 3 1,
        (tables 5).mul_one]
      exact four_four.symm
    have eq := congruent_read tables d (x:=3) same (by omega)
    have h := act_application tables d 3 2 1
    rw [a31, a21, ← eq, eight] at h
    exact h.symm
  have a22 : act tables d 2 2 = 4 := by
    have h := succ 2 1 (by omega)
    rw [a21, a11] at h
    exact h.symm.trans a32
  have a12 : act tables d 1 2 = 4 := by
    have h := succ 1 1 (by omega)
    rw [a11] at h
    exact h.symm.trans a22
  have a24 := succ 1 2 (by omega)
  rw [a12] at a24
  have a34 := succ 2 2 (by omega)
  rw [a22, a12, a24] at a34
  have a42 := succ 3 0 (by omega)
  rw [a30, a10, a31] at a42
  have a44 := succ 3 2 (by omega)
  rw [a32, a12, a34] at a44
  have a53 := succ 4 2 (by omega)
  rwa [a42, a12, a44] at a53

private theorem row_five_iff {d : Nat} (hd : 4 ≤ d) :
    (tables d).mul 5 8 ≠ 0 ↔ 32 ≤ period d 1 := by
  by_cases eq : d = 4
  · subst d
    have bound := (tables 4).period_bound (by decide : 5 < 2^4) (period_spec ..)
    obtain ⟨i, _, hi⟩ := period_is_power_two tables 4 5 _ (period_spec ..)
    have lt : i < 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    rw [ne_eq, zero_iff, hi]
    exact iff_of_false (fun h => h (Nat.pow_dvd_pow 2 (by omega : i ≤ 3)))
      (Nat.not_le_of_lt (small_period (Nat.le_refl 4)))
  have z : (tables d).mul 5 8 = 0 ↔ (tables d).mul 1 16 = 0 := by
    change (tables d).mul 5 (2^3) = 0 ↔ (tables d).mul 1 (2^4) = 0
    rw [← le_act_iff tables d 5 3 d (Nat.le_refl _),
      ← le_act_iff tables d 1 4 d (Nat.le_refl _), row_five (by omega)]
  obtain ⟨i, _, hi⟩ := period_is_power_two tables d 1 _ (period_spec ..)
  rw [ne_eq, z, zero_iff, hi]
  change (¬ 2^i ∣ 2^4) ↔ 2^5 ≤ (2:Nat)^i
  rw [Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2),
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

/-- In width `4k`, distribute row `k` over the product and reduce the
inner entry modulo the period `2k` of that row. -/
private theorem trial_value {e : Nat} (he : 4 ≤ e) :
    Backward.neg (e+2) (Backward.mul (3*2^e-5) (3*2^e-8)) =
      (tables (e+2)).mul (2^e) ((tables (e+1)).mul 5 8) := by
  have large : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have width : 2^(e+2) = 2^e * 4 := by rw [Nat.pow_add]
  have left : Backward.neg (e+2) (3*2^e-5) = 2^e+5 := by
    rw [Backward.neg_small (by omega) (by omega)]
    omega
  have right : Backward.neg (e+2) (3*2^e-8) = 2^e+8 := by
    rw [Backward.neg_small (by omega) (by omega)]
    omega
  rw [Backward.neg_mul, left, right,
    ← first_quarter e (by decide : 0 < 5) (by omega),
    ← first_quarter e (by decide : 0 < 8) (by omega),
    ← (tables (e+2)).mul_distrib,
    (tables (e+2)).reduce_period (period_spec (e+2) (2^e)).2.1,
    quarter_period, project (Nat.le_succ (e+1))]

/-- A nonzero trial is equivalent to reaching the target period at order `e+1`. -/
theorem trial_iff {e : Nat} (he : 4 ≤ e) :
    Backward.mul (3*2^e-5) (3*2^e-8) ≠ 0 ↔ 32 ≤ period (e+1) 1 := by
  have large : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have width : 2^(e+2) = 2^e * 4 := by rw [Nat.pow_add]
  have fit := Backward.mul_lt_left (by omega : 0 < 3*2^e-5) (3*2^e-8)
  have z := Backward.neg_eq_zero_iff (e+2) (Backward.mul (3*2^e-5) (3*2^e-8))
  rw [Nat.mod_eq_of_lt (by omega : Backward.mul (3*2^e-5) (3*2^e-8) < 2^(e+2)),
    trial_value he, zero_iff, quarter_period, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt ((tables (e+1)).mul_lt 5 8)] at z
  exact (not_congr z.symm).trans (row_five_iff (by omega))

/-- At the first successful order the row-5 entry is nonzero but reduces
to zero at half the width. The machine therefore returns exactly `2k`. -/
theorem trial_first {e : Nat} (he : 4 ≤ e) (hp : period e 1 < 32)
    (hs : 32 ≤ period (e+1) 1) :
    Backward.mul (3*2^e-5) (3*2^e-8) = 2^(e+1) := by
  have prev : (tables e).mul 5 8 = 0 := by
    exact Classical.byContradiction fun nz => Nat.not_le_of_lt hp ((row_five_iff he).mp nz)
  have v : (tables (e+1)).mul 5 8 = 2^e := by
    have h := multiple_below_twice ((tables (e+1)).mul_lt 5 8)
      ((project (Nat.le_succ e) 5 8).trans prev)
    exact h.resolve_left ((row_five_iff (by omega)).mpr hs)
  have test := trial_value he
  rw [v, first_quarter e (Nat.two_pow_pos e) (Nat.le_refl _),
    ← Nat.mul_two, ← Nat.pow_succ] at test
  have out := congrArg (Backward.neg (e+2)) test
  have large : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have width : 2^(e+2) = 2^e * 4 := by rw [Nat.pow_add]
  have half : 2^(e+1) = 2^e * 2 := Nat.pow_succ ..
  have fit := Backward.mul_lt_left (by omega : 0 < 3*2^e-5) (3*2^e-8)
  rw [Backward.neg_neg, Nat.mod_eq_of_lt (by omega :
      Backward.mul (3*2^e-5) (3*2^e-8) < 2^(e+2)),
    Backward.neg_small (Nat.two_pow_pos (e+1)) (by omega)] at out
  omega

end WA0Beeper.Q5
