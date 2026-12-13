import WA0Beeper.Arithmetic.ModelOrder

/-! A table on a bounded initial segment of the model's natural numbers.
The defining formula may use arbitrary set parameters from the model. -/

namespace WA0Beeper.Arithmetic.Model

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
  (h : SatisfiesZFWA0 m j) (F : Numbers m I)

def TableGraph (r : N h F → N h F → N h F → Prop) : Prop :=
  ∃ n, ∃ p : HF.Formula (n+3), ∃ ρ : Fin n → V, ∀ x y z : N h F,
    SetArithmetic.Holds m p (Fin.cases (F.name x)
      (Fin.cases (F.name y) (Fin.cases (F.name z) ρ))) ↔ r x y z

def TableCoding (A : NumberSystem I) : Prop :=
  ∀ s : N h F, 0 < s → ∀ r, TableGraph h F r →
    (∀ x : N h F, x < s → ∀ y : N h F, y < s → ∃! z : N h F, z < s ∧ r x y z) →
    ∃ a b : Number I, ∀ x : N h F, x < s → ∀ y : N h F, y < s →
      ∀ z : N h F, z < s → r x y z → (InternalCode.mk s a b).entry A x y = z

end WA0Beeper.Arithmetic.Model
