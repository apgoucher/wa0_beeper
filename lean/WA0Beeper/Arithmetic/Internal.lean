import WA0Beeper.Arithmetic.Table

/-!
# Reading a nonstandard table inside a model of set theory

The number sort below need not be standard. A presentation of the
internal finite ordinals and a code for an internally finite table suffice
to verify the translated Σ₁ sentence.
-/

namespace WA0Beeper.Arithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 RawEndpoint WholenessProof
open Item1SchemaChallenge (sig)

variable {V : Type} {m : V → V → Prop} {I : Structure sig} {K : Nat}

theorem witnessSentence_in_model (inh : Nonempty V) (j : V → V)
    (P : SetArithmetic.Presentation m ArithmeticPath.canonical I) (A : NumberSystem I) (K : Nat) :
    (translation (witnessSentence K)).TrueIn (model inh m j) ↔
      ∃ c : InternalCode I, c.Valid A ∧ c.Nonzero A K :=
  (translation_spec inh j P _ (witnessSentence_sigmaOne K).arithmetic).trans
    (witnessSentence_internal A K)

/-- The size, both code parameters, the table entries and all bounded
quantifiers here are internal to the set model. Only K is external. -/
def HasInternalWitness (m : V → V → Prop) (K : Nat) : Prop :=
  ∃ I : Structure.{0,0,0,0} sig, Nonempty (SetArithmetic.Presentation m ArithmeticPath.canonical I) ∧
    ∃ (A : NumberSystem I) (c : InternalCode I), c.Valid A ∧ c.Nonzero A K

theorem HasInternalWitness.trueIn (h : HasInternalWitness m K) (inh : Nonempty V) (j : V → V) :
    (translation (witnessSentence K)).TrueIn (model inh m j) := by
  obtain ⟨I,⟨P⟩,A,c,valid,hn⟩ := h
  exact (witnessSentence_in_model inh j P A K).mpr ⟨c,valid,hn⟩

end WA0Beeper.Arithmetic
