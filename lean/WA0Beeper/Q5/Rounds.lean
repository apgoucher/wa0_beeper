import WA0Beeper.Q5.Evaluator
import WA0Beeper.Q5.Threshold

/-! Reach each trial in order by popping the spare after a zero result. -/
namespace WA0Beeper.Q5

/-- For `e ≥ 4` both trial arguments lie in the window ending at `4*2^e`. -/
theorem run_trial {e : Nat} (he : 4 ≤ e) (g : Side) :
    ∃ g', Path (counter (3*2^e-6) (3*2^e-8) (O (ones (3*2^e-4) blank)) g)
      (cost (3*2^e-5) (3*2^e-8))
      (active (Backward.mul (3*2^e-5) (3*2^e-8)) (ones (3*2^e-4) blank) g') := by
  have large : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have width : 2^(e+2) = 2^e * 4 := by rw [Nat.pow_add]
  have h := evalWindow (3*2^e-6) (3*2^e-8) (e+2) (by omega) (by omega) (by omega)
    (ones (3*2^e-5) blank) g
  rw [show 3*2^e-6+1 = 3*2^e-5 by omega] at h
  rw [show 3*2^e-4 = 3*2^e-5+1 by omega]
  exact h

/-- The first two trials have count 4 and 16. Later trials use the
row-5 threshold test. In either case the spare is ready to pop. -/
private theorem failed_trial {e : Nat} (he : 2 ≤ e) (small : period (e+1) 1 < 32)
    (g : Side) :
    ∃ g', Path (counter (3*2^e-6) (3*2^e-8) (O (ones (3*2^e-4) blank)) g) 0
      (active 0 (ones (3*2^e-4) blank) g') := by
  by_cases big : 4 ≤ e
  · have z : Backward.mul (3*2^e-5) (3*2^e-8) = 0 :=
      Classical.byContradiction fun nz => Nat.not_le_of_lt small ((trial_iff big).mp nz)
    obtain ⟨g', p⟩ := run_trial big g
    rw [z] at p
    exact ⟨g', p.weaken (Nat.zero_le _)⟩
  rcases (show e = 2 ∨ e = 3 by omega) with rfl | rfl
  · exact donePower 6 4 (ones 7 blank) g (by decide)
  · exact donePower 18 16 (ones 19 blank) g (by decide)

private theorem prepare_trial {e w : Nat} (hw : 2*w+12 = 3*2^e)
    (g : Side) (clean : w = 0 → g = blank) :
    ∃ g', Path (R .E (O (O g)) (ones w blank)) 1
      (counter (3*2^e-6) (3*2^e-8) (O (ones (3*2^e-4) blank)) g') := by
  obtain ⟨g', p⟩ := prepare w g clean
  have q := enterF (2*w+6) (2*w) (ones (2*w+8) blank) g'
  rw [show 3*2^e-6 = 2*w+6 by omega, show 3*2^e-8 = 2*w+4 by omega,
    show 3*2^e-4 = 2*w+8 by omega]
  exact ⟨g', p.trans q⟩

/-- The two instructions W and O erase the first two bits of the spare.
Its remaining length `w` satisfies `2*w+12 = 3*2^(e+1)`. -/
private theorem next_trial {e : Nat} (he : 2 ≤ e) (g : Side) :
    ∃ g', Path (active 0 (ones (3*2^e-4) blank) g) 1
      (counter (3*2^(e+1)-6) (3*2^(e+1)-8) (O (ones (3*2^(e+1)-4) blank)) g') := by
  have large : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  let w := 3*2^e-6
  have hw : 2*w+12 = 3*2^(e+1) := by unfold w; rw [Nat.pow_succ]; omega
  have pop : Path (active 0 (ones (w+2) blank) g) 0
      (R .E (O (O (O (O g)))) (ones w blank)) := ⟨2, by decide, rfl⟩
  obtain ⟨g', p⟩ := prepare_trial hw (O (O g)) (by unfold w; omega)
  rw [show 3*2^e-4 = w+2 by unfold w; omega]
  exact ⟨g', pop.trans p⟩

/-- Before reaching the threshold, each completed trial advances the
exponent by one and contributes at least one instruction. -/
theorem reach_trial {e : Nat} (he : 2 ≤ e) (small : ∀ d, d ≤ e → period d 1 < 32) :
    ∃ g, Path initial (e-2)
      (counter (3*2^e-6) (3*2^e-8) (O (ones (3*2^e-4) blank)) g) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le he
  induction n with
  | zero =>
    obtain ⟨g, p⟩ := prepare_trial (e:=2) (w:=0) rfl blank (fun _ => rfl)
    rw [show O blank = blank from push_blank, show O blank = blank from push_blank] at p
    exact ⟨g, p.weaken (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨g, p⟩ := ih (by omega) (fun d hd => small d (by omega))
    obtain ⟨g', q⟩ := failed_trial (e:=2+n) (by omega) (small _ (by omega)) g
    obtain ⟨g'', r⟩ := next_trial (e:=2+n) (by omega) g'
    exact ⟨g'', ((p.trans q).trans r).weaken (by omega)⟩

end WA0Beeper.Q5
