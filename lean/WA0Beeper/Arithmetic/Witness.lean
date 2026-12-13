import WA0Beeper.Tables.Finite

namespace WA0Beeper

/-- Some finite left-distributive table with cyclic successor in column
one has a nonzero entry at (1,K). The size is part of the witness. -/
def TableWitness (K : Nat) : Prop := ∃ N : Nat, ∃ T : FiniteTable N, T.mul 1 K ≠ 0

end WA0Beeper
