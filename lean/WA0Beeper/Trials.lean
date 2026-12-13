import WA0Beeper.Tables.Backward
import Mathlib.Data.Nat.Find

namespace WA0Beeper
open FiniteTable Backward

/-- The least positive period, defined on the constructed ordinary table. -/
noncomputable def period (d a : Nat) := Classical.choose ((tables d).exists_firstZero a)

theorem period_spec (d a : Nat) : (tables d).FirstZero a (period d a) :=
  Classical.choose_spec _

theorem least_period (d a : Nat) :
    (∀ b, (tables d).mul a (period d a+b) = (tables d).mul a b) ∧
    ∀ k, 0<k → (∀ b, (tables d).mul a (k+b) = (tables d).mul a b) → period d a ≤ k :=
  (tables d).firstZero_is_period (period_spec d a)

def FirstRowUnbounded : Prop := ∀ k, ∃ d, k < period d 1

/-- The least period supplies any requested power-of-two threshold. -/
theorem periodThresholds (h : FirstRowUnbounded) : UnboundedPeriods tables := by
  intro k
  obtain ⟨d,large⟩ := h (2^k)
  exact ⟨d,fun p hp => Nat.le_trans (Nat.le_of_lt large)
    ((tables d).firstZero_le_of_zero (period_spec d 1) hp.1 hp.2.1)⟩

def RowLive (a : Nat) := ∀ k, ∃ d, (tables d).mul a (2^k) ≠ 0

theorem zero_iff (d a b : Nat) : (tables d).mul a b = 0 ↔ period d a ∣ b :=
  ((tables d).firstZero_iff_mod (period_spec ..) b).trans Nat.dvd_iff_mod_eq_zero.symm

theorem firstRow_iff : FirstRowUnbounded ↔ RowLive 1 := by
  constructor
  · intro h k
    obtain ⟨d,hd⟩ := h (2^k)
    exact ⟨d, (period_spec d 1).2.2 _ (Nat.two_pow_pos _) hd⟩
  · intro h k
    obtain ⟨d,hd⟩ := h k
    obtain ⟨e,_,he⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have hn : ¬ e ≤ k := fun le => hd ((zero_iff ..).2 (he ▸ Nat.pow_dvd_pow 2 le))
    exact ⟨d, by have := Nat.lt_two_pow_self (n:=e); omega⟩

theorem project {s d : Nat} (h : s ≤ d) (a b : Nat) :
    (tables d).mul a b % 2^s = (tables s).mul a b :=
  (tables d).projection (tables s) (Nat.pow_dvd_pow 2 h) a b

private theorem ld_succ (d a z : Nat) :
    (tables d).mul (a+1) ((tables d).mul a z) =
    (tables d).mul a ((tables d).mul 1 z) := by
  rw [(tables d).mul_distrib a 1 z,(tables d).mul_one,(tables d).mul_mod_left]

/-- If one zero column has a nonzero residue modulo 2^s, the period
divides 2^s. This lets us avoid choosing explicit 2-adic valuations. -/
private theorem cutoff {d a z s : Nat} (hz : (tables d).mul a z = 0)
    (hn : z % 2^s ≠ 0) : period d a ∣ 2^s := by
  obtain ⟨e,_,he⟩ := period_is_power_two tables d a _ (period_spec ..)
  have h := (zero_iff ..).1 hz
  rw [he] at *
  apply Nat.pow_dvd_pow
  apply Classical.byContradiction
  intro hh
  exact hn (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : s ≤ e)) h))

private theorem zero_multiple {d a p : Nat} (hz : (tables d).mul a p = 0)
    {b : Nat} (h : p ∣ b) : (tables d).mul a b = 0 :=
  (zero_iff ..).2 (Nat.dvd_trans ((zero_iff ..).1 hz) h)

/-- Unbounded periods in the first row propagate to each fixed positive row. -/
theorem rowLive_succ (first : RowLive 1) {a : Nat} (live : RowLive a) :
    RowLive (a+1) := by
  intro k
  obtain ⟨s,hs⟩ := first k
  obtain ⟨v,hv⟩ := live s
  let d := max v s
  refine ⟨d, fun dead => ?_⟩
  have col : 2^k ∣ (tables d).mul a (2^k) := by
    by_cases h : k ≤ d
    · apply Nat.dvd_of_mod_eq_zero
      rw [project h, ← (tables k).mul_mod_right a (2^k), Nat.mod_self, (tables k).mul_zero]
    · have dvd := Nat.pow_dvd_pow 2 (by omega : d ≤ k)
      rw [← (tables d).mul_mod_right a (2^k), Nat.mod_eq_zero_of_dvd dvd,(tables d).mul_zero]
      exact Nat.dvd_zero _
  have z := zero_multiple dead col
  rw [ld_succ] at z
  have dvd := cutoff z (by rwa [project (Nat.le_max_right v s)] : (tables d).mul 1 (2^k) % 2^s ≠ 0)
  have z' := (zero_iff ..).2 dvd
  apply hv
  rw [← project (Nat.le_max_left v s), z', Nat.zero_mod]

theorem all_rows_live (first : FirstRowUnbounded) (a : Nat) : RowLive (a+1) := by
  induction a with
  | zero => exact firstRow_iff.mp first
  | succ a ih => exact rowLive_succ (firstRow_iff.mp first) ih

def trial (N : Nat) := Backward.mul (N-2) N

theorem trial_projection {N : Nat} (h : 2 ≤ N) (d : Nat) :
    neg d (trial N) = (tables d).mul (neg d N + 2) (neg d N) := by
  rw [trial, neg_mul, ← (tables d).mul_mod_left (neg d N + 2)]
  have t := negate_succ d (N-1)
  rw [show N-1+1=N by omega] at t
  have u := negate_succ d (N-2)
  rw [show N-2+1=N-1 by omega] at u
  rw [show neg d N + 2 = (neg d N + 1)+1 by omega, ← Nat.mod_add_mod, t, u]


private theorem first_half (e : Nat) : (tables (e+1)).mul 1 (2^e) = 0 := by
  induction e with
  | zero => exact (tables 1).mul_one 1
  | succ e ih =>
    obtain ⟨p,hp⟩ := (tables (e+1+1)).exists_firstZero 1
    have hq := period_spec (e+1) 1
    have div := (zero_iff ..).1 ih
    have next := period_stays_or_doubles (tables (e+1+1)) (tables (e+1)) hp hq
    apply ((tables _).firstZero_iff_mod hp _).2
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.pow_succ]
    rcases next with h|h
    · exact h ▸ Nat.dvd_trans div (Nat.dvd_mul_right ..)
    · rw [h,Nat.mul_comm 2]
      exact Nat.mul_dvd_mul_right div 2

private theorem row_at_multiple {d s b : Nat} (ds : s ≤ d) (div : 2^s ∣ b) (c : Nat) :
    (tables d).mul b c % 2^s = c % 2^s := by
  rw [project ds, ← (tables s).mul_mod_left b, Nat.mod_eq_zero_of_dvd div, (tables s).zero_mul]

private theorem neg_dvd {d s N : Nat} (ds : s ≤ d) (div : 2^s ∣ N) : 2^s ∣ neg d N := by
  apply Nat.dvd_of_mod_eq_zero
  rw [neg_project ds, (neg_eq_zero_iff ..).2 (Nat.mod_eq_zero_of_dvd div)]

/-- A uniform bound on first-row periods gives a power of two whose
multiples all fail the fresh trial. -/
theorem bounded_trials (h : ¬ FirstRowUnbounded) :
    ∃ s, ∀ N, 2 ≤ N → 2^s ∣ N → trial N = 0 := by
  classical
  have existsBound : ∃ e, ∀ d, (tables d).mul 1 (2^e) = 0 := by
    have bad : ¬ RowLive 1 := fun v => h (firstRow_iff.mpr v)
    simpa only [RowLive, Classical.not_forall, not_exists, not_not] using bad
  let m := Nat.find existsBound
  have allZero : ∀ d, (tables d).mul 1 (2^m) = 0 := Nat.find_spec existsBound
  have hm : m ≠ 0 := by
    intro zm
    have z := allZero 2
    rw [zm] at z
    change (tables 2).mul 1 1 = 0 at z
    rw [(tables 2).mul_one] at z
    contradiction
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have prev : ¬ ∀ d, (tables d).mul 1 (2^e) = 0 :=
    Nat.find_min existsBound (show e < m by omega)
  obtain ⟨l,hl⟩ := Classical.not_forall.mp prev
  let s := max l (m+1)
  refine ⟨s, fun N hN div => ?_⟩
  let d := max s ((trial N).log2+1)
  have sd : s ≤ d := Nat.le_max_left ..
  have ls : l ≤ s := Nat.le_max_left ..
  have ms : m+1 ≤ s := Nat.le_max_right ..
  let b := neg d N
  have bd : 2^s ∣ b := neg_dvd sd div
  have sub {j : Nat} (h : j ≤ s) : 2^j ∣ b := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) bd
  have id₁ := row_at_multiple (Nat.le_trans ms sd) (sub ms) (2^m)
  have small : 2^m < 2^(m+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
  rw [Nat.mod_eq_of_lt small] at id₁
  have z₁ : (tables d).mul (b+1) ((tables d).mul b (2^m)) = 0 := by
    rw [ld_succ,allZero,(tables d).mul_zero]
  have nonzero : (tables d).mul b (2^m) % 2^(m+1) ≠ 0 := by rw [id₁]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have pd := cutoff z₁ nonzero
  have divides := (Nat.dvd_mod_iff pd).2 ((zero_iff ..).1 z₁)
  rw [id₁] at divides
  have mid : 2^m ∣ (tables d).mul 1 (2^e) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [project (by omega : m ≤ d),he,first_half]
  have z₂ : (tables d).mul (b+2) ((tables d).mul (b+1) (2^e)) = 0 := by
    rw [ld_succ]
    exact (zero_iff ..).2 (Nat.dvd_trans divides mid)
  have proj₂ := project (Nat.le_trans ls sd) (b+1) (2^e)
  have row : (b+1)%2^l = 1%2^l := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (sub ls),Nat.zero_add]
  rw [← (tables l).mul_mod_left (b+1),row,(tables l).mul_mod_left] at proj₂
  have pd₂ := cutoff z₂ (by rwa [proj₂] : (tables d).mul (b+1) (2^e) % 2^l ≠ 0)
  have z := (zero_iff ..).2 (Nat.dvd_trans pd₂ (sub ls))
  have proj := trial_projection hN d
  rw [show neg d N = b from rfl,z] at proj
  have rem := (neg_eq_zero_iff ..).1 proj
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right s _)))] at rem


/-- Squaring preserves an odd quotient after extracting one additional two. -/
private theorem nine_square (j : Nat) :
    ∃ a, 9^(2^j) = 1 + 2^(j+3)*(2*a+1) := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a + 2^(j+1)*(2*a+1)^2, ?_⟩
    rw [Nat.pow_succ 2 j,Nat.pow_mul,ha]
    simp only [Nat.pow_succ]
    grind

private theorem nine_hits (j : Nat) : ∃ i, 2^(j+3) ∣ 9^i+7 := by
  induction j with
  | zero => exact ⟨0,1,rfl⟩
  | succ j ih =>
    obtain ⟨i,v,hv⟩ := ih
    obtain ⟨a,ha⟩ := nine_square j
    by_cases h : v%2=0
    · refine ⟨i,v/2,?_⟩
      rw [hv,show 2^(j+1+3)=2^(j+3)*2 from Nat.pow_succ ..,Nat.mul_assoc]
      exact congrArg _ (by omega : v=2*(v/2))
    · have odd : 9^i%2=1 := by simp [Nat.pow_mod 9 i 2]
      have parity : (v+9^i*(2*a+1))%2=0 := by
        rw [Nat.add_mod,Nat.mul_mod,odd]; omega
      refine ⟨i+2^j,(v+9^i*(2*a+1))/2,?_⟩
      rw [Nat.pow_add,ha,show 2^(j+1+3)=2^(j+3)*2 from Nat.pow_succ ..,Nat.mul_assoc,
        ← show v+9^i*(2*a+1)=2*((v+9^i*(2*a+1))/2) by omega]
      grind

/-- Any endless sequence of tripled trial sizes encounters a nonzero test
when first-row periods are unbounded. -/
theorem live_trials (h : FirstRowUnbounded) {N : Nat} (hn : 2 ≤ N) :
    ∃ i, trial (3^i*N) ≠ 0 := by
  let r := 7*N
  obtain ⟨d,hd⟩ := all_rows_live h (r+1) r
  have entry_ne : (tables d).mul (r+2) r ≠ 0 := by
    intro hz
    have small : r < 2^r := Nat.lt_two_pow_self
    have dvd := cutoff hz (by rw [Nat.mod_eq_of_lt small]; dsimp [r]; omega : r % 2^r ≠ 0)
    exact hd ((zero_iff ..).2 dvd)
  obtain ⟨i,hi⟩ := nine_hits d
  let K := 3^(2*i)*N
  have hk : 2 ≤ K := by dsimp [K]; have := Nat.pow_pos (by decide : 0<3) (n:=2*i); exact Nat.le_trans hn (Nat.le_mul_of_pos_left _ (by omega))
  have div : 2^d ∣ K+r := by
    have small := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : d≤d+3)) hi
    have eqv : K+r=(9^i+7)*N := by simp [K,r,Nat.pow_mul,Nat.add_mul]
    rw [eqv]; exact Nat.dvd_mul_right_of_dvd small _
  have inv : r%2^d = neg d K := by
    apply unique_inverse (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd div]
  refine ⟨2*i,fun z => entry_ne ?_⟩
  have eqv := trial_projection hk d
  change trial K=0 at z
  rw [z,neg_zero,← inv,← (tables d).mul_mod_left (r%2^d+2),Nat.mod_add_mod,
    (tables d).mul_mod_left,(tables d).mul_mod_right] at eqv
  exact eqv.symm

end WA0Beeper
