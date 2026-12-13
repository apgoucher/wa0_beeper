import WA0Beeper.Theory.VonNeumannArithmetic

/-!
# Definable recursion on the membership relation

A range operation maps each value v to a set of objects u. Recursion
takes the union of these sets over the values already assigned to the
members of the input. Both the operation and the resulting class function
are defined by pure formulas.
-/

namespace WA0Beeper.Theory
open LaverWA0 SetArithmetic

variable {V : Type} {m : V → V → Prop}

structure RangeOperation (m : V → V → Prop) where
  rel : V → V → Prop
  formula : HF.Formula 2
  spec : ∀ u v, Holds m formula (two u v) ↔ rel u v
  total : ∀ v, ∃ a, ∀ u, m u a ↔ rel u v

structure RecursiveValue (G : RangeOperation m) where
  fn : V → V
  formula : HF.Formula 2
  spec : ∀ x y, Holds m formula (two x y) ↔ y = fn x
  mem : ∀ x u, m u (fn x) ↔ ∃ y, m y x ∧ G.rel u (fn y)

end WA0Beeper.Theory
