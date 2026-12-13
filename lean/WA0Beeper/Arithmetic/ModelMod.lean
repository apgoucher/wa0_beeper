import WA0Beeper.Arithmetic.Model

/-! Remainder arithmetic in the internal model. -/

namespace WA0Beeper.Arithmetic.Model

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

theorem one_le {x : N h F} (pos : 0 < x) : 1 ≤ x := (succ_le ..).mpr pos

/-- In a candidate division equation the bound on the quotient follows
from positivity of the modulus. -/
theorem mod_eq_of_eq {x d z q : N h F} (lt : z < d) (eq : z + d*q = x) : x % d = z := by
  apply (rem_iff ..).mp
  refine ⟨Or.inr lt,q,?_,eq⟩
  calc
    q = 1*q := (one_mul _).symm
    _ ≤ d*q := mul_le_mul_of_nonneg_right (one_le (lt_of_le_of_lt zero_le lt)) zero_le
    _ ≤ z+d*q := le_add_self
    _ = x := eq

end WA0Beeper.Arithmetic.Model
