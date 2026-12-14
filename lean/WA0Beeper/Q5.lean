import WA0Beeper.Q5.Halting
import WA0Beeper.Q5.BusyBeaver

/-! A 24-state, two-symbol witness for q(5).

`halts_iff` proves the exact criterion from the blank tape.
`halts_with_bounds` gives the time and final tape of the successful run.
The bounds on the two Busy Beaver functions only require the threshold
to be attained once. -/
namespace WA0Beeper.Q5

theorem busy_beaver_bounds (h : ∃ d, 32 ≤ period d 1) :
    Sigma24 ≤ S24 ∧ 2^(q5 h)+2 ≤ Sigma24 ∧ 2^(2^(q5 h)) < S24 := by
  obtain ⟨_, _, runTo, stop, atHalt, time, marks⟩ := halts_with_bounds h
  exact ⟨Sigma24_le_S24, marks_le_Sigma24 runTo stop marks,
    Nat.lt_of_lt_of_le time (steps_le_S24 atHalt)⟩

theorem busy_beaver_of_unbounded (hu : FirstRowUnbounded) :
    Sigma24 ≤ S24 ∧ 2^(q5 (hu 31)) < Sigma24 ∧ 2^(2^(q5 (hu 31))) < S24 := by
  obtain ⟨le, marks, time⟩ := busy_beaver_bounds (hu 31)
  exact ⟨le, by omega, time⟩

end WA0Beeper.Q5
