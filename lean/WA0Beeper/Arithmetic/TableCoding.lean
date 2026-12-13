import WA0Beeper.Arithmetic.BetaInduction
import WA0Beeper.Arithmetic.Flatten
import WA0Beeper.Arithmetic.ModelMod

/-!
# Coding internally finite tables

The graph can use arbitrary set parameters, and the size s need not be
the interpretation of any standard numeral. The result uses exactly the
remainder and row-major indexing in the Σ₁ table witness.
-/
namespace WA0Beeper.Arithmetic.Model
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

private theorem index_bound {x y s : N h F} (hx : x < s) (hy : y < s) :
    s*x + y < s*s := by
  calc
    s*x + y < s*x + s := add_lt_add_right hy _
    _ = s * succ x := (mul_succ ..).symm
    _ ≤ s*s := mul_le_mul_right ((succ_le ..).mpr hx) _

theorem tableCoding (h : SatisfiesZFWA0 m j) (F : Numbers m I) :
    TableCoding h F (modelNumberSystem h F) := by
  intro s _ r graph unique
  obtain ⟨k,p,ρ,spec⟩ := flatten_definable s graph
  obtain ⟨a,b,hb,read⟩ := Beta.encode (s*s) s p ρ spec (flatten_unique s unique)
  refine ⟨a,b,?_⟩
  intro x hx y hy z hz value
  let i := s*x+y
  obtain ⟨q,eq⟩ := read i z (index_bound hx hy) ⟨x,y,hx,hy,hz,rfl,value⟩
  change a % succ (succ i * b) = z
  rw [succ_eq,succ_eq]
  have lt : z < Beta.modulus b i := lt_of_lt_of_le (lt_trans hz hb)
    ((le_mul_of_one_le_left zero_le le_add_self).trans le_self_add)
  exact mod_eq_of_eq lt eq.symm

end WA0Beeper.Arithmetic.Model
