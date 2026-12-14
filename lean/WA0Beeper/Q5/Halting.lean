import WA0Beeper.Q5.Marks
import WA0Beeper.Q5.Rounds
import WA0Beeper.Q5.Work

/-! The first successful trial, its elapsed time, and its final tape. -/
namespace WA0Beeper.Q5

/-- The least order d with first-row period at least 32, when it exists.
The table at that order has width 2^d. -/
noncomputable def q5 (h : ∃ d, 32 ≤ period d 1) : Nat := by
  classical
  exact Nat.find h

theorem q5_spec (h : ∃ d, 32 ≤ period d 1) :
    32 ≤ period (q5 h) 1 ∧ ∀ d, d < q5 h → period d 1 < 32 := by
  classical
  exact ⟨Nat.find_spec h, fun _ hd => Nat.lt_of_not_ge (Nat.find_min h hd)⟩

private theorem not_halted {t s : Nat} {c : Cfg}
    (runTo : run t initial = some c) (le : s ≤ t) : run s initial ≠ none := by
  intro stop
  rw [← Nat.add_sub_of_le le, run_add, stop] at runTo
  contradiction

private theorem halt_next {t : Nat} {c : Cfg} (runTo : run t initial = some c)
    (stop : step c = none) : HaltsAt (t+1) := by
  refine ⟨?_, fun s hs => not_halted runTo (by omega)⟩
  rw [run_add, runTo]
  change (step c).bind (run 0) = none
  rw [stop]
  rfl

/-- The active value p uses p−1 ones. Counting the spare leaves
both guards and the counter mark, for p+2 ones in the live block. -/
private theorem finish (p n : Nat) (hp : 0 < p) (g : Side) :
    ∃ c, Path (active p (ones (n+2) blank) g) 0 c ∧ step c = none ∧
      MarksAtLeast c (p+2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have start := enterCounter a n blank g
  rw [show O blank = blank from push_blank] at start
  obtain ⟨c, last, stop, marks⟩ := marks_of_counter a (n+1) g
  rw [show O blank = blank from push_blank] at last
  exact ⟨c, start.trans last, stop, marks⟩

/-- At the first successful order, the same blank-tape run witnesses both
bounds. The (t+1)-st instruction is the halt, with c immediately before it. -/
theorem halts_with_bounds (h : ∃ d, 32 ≤ period d 1) :
    ∃ t c, run t initial = some c ∧ step c = none ∧ HaltsAt (t+1) ∧
      2^(2^(q5 h)) < t+1 ∧ MarksAtLeast c (2^(q5 h)+2) := by
  obtain ⟨large, prev⟩ := q5_spec h
  have five : 5 ≤ q5 h := by
    by_contra lt
    exact Nat.not_le_of_lt (small_period (by omega : q5 h ≤ 4)) large
  obtain ⟨e, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show q5 h ≠ 0 by omega)
  rw [eq] at large prev ⊢
  have he : 4 ≤ e := by omega
  obtain ⟨g, before⟩ := reach_trial (e:=e) (by omega) (fun d hd => prev d (by omega))
  obtain ⟨g', trial⟩ := run_trial he g
  rw [trial_first he (prev e (by omega)) large] at trial
  have k : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨c, last, stop, marks⟩ := finish _ (3*2^e-6) (Nat.two_pow_pos (e+1)) g'
  rw [show 3*2^e-6+2=3*2^e-4 by omega] at last
  obtain ⟨t, time, runTo⟩ := (before.trans trial).trans last
  have copies := work_gt cost (fun p n hp hn ne => Nat.le_of_eq (cost_eq p n hp hn ne).symm) he
  exact ⟨t, c, runTo, stop, halt_next runTo stop, Nat.lt_of_lt_of_le copies (by omega), marks⟩

/-- Without a successful order, arbitrarily late trials are reachable,
contradicting any finite halting time. -/
theorem halts_iff : Halts ↔ ∃ d, 32 ≤ period d 1 := by
  constructor
  · rintro ⟨t, stop, _⟩
    by_contra no
    have small (d : Nat) : period d 1 < 32 :=
      Nat.lt_of_not_ge fun large => no ⟨d, large⟩
    obtain ⟨_, _, late, runTo⟩ := reach_trial (e:=t+2) (by omega) (fun d _ => small d)
    exact not_halted runTo (by omega) stop
  · intro h
    obtain ⟨_, _, _, _, atHalt, _⟩ := halts_with_bounds h
    exact ⟨_, atHalt⟩

theorem halts_of_unbounded (hu : FirstRowUnbounded) : Halts :=
  halts_iff.mpr (hu 31)

/-- Strict lower bound on the actual first halting time. -/
theorem halting_time_gt {t : Nat} (stop : HaltsAt t) :
    2^(2^(q5 (halts_iff.mp ⟨t, stop⟩))) < t := by
  obtain ⟨s, c, runTo, _, _, bound, _⟩ := halts_with_bounds (halts_iff.mp ⟨t, stop⟩)
  have later : s < t := Nat.lt_of_not_ge (fun le => not_halted runTo le stop.1)
  exact Nat.lt_of_lt_of_le bound later

end WA0Beeper.Q5
