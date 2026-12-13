import WA0Beeper.Choice.GenericRank
import WA0Beeper.Choice.LiftGraph

/-!
# Reduction to the forcing construction

Each world is a set-forcing extension of the ground model. The rank
laws and Choice at the first rank let us build finite towers that
preserve an arithmetic counterexample from the ground model.
-/

namespace WA0Beeper.Choice
open YesMetaZFC.Logic FirstOrder
open LaverWA0 CutoffReflection WholenessProof HereditaryModel
open Item1SchemaChallenge (sig)
open SetForcing.Extension

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The ambient structure is the generic quotient up to a change of carrier. -/
def IsExtension (h : SatisfiesZFWA0 m j) {S} (R : Ranks S) : Prop :=
  ∃ (P : SetForcing.Order m) (G : P.Generic) (f : Obj h G ≃ R.V),
    ∀ x y, mem h G x y ↔ R.mem (f x) (f y)

/-- S indexes the eligible stages in the smaller ground model. The
hypotheses are uniform in the arithmetic sentence and desired height. -/
structure ForcingData (h : SatisfiesZFWA0 m j) where
  S : Type
  order : Preorder S
  iteration : @Iteration S order
  forcing : @RankForcing S order iteration
  laws : @RankAxioms S order iteration forcing
  ac : ∀ {δ}, @LT.lt S order.toLT iteration.κ δ → ∀ G : (iteration.Q δ).Generic,
    (forcing.world G).Reflects iteration iteration.κ δ → SatisfiesChoice ((forcing.world G).inner iteration.κ)
  extension : ∀ {δ}, @LT.lt S order.toLT iteration.κ δ → ∀ G : (iteration.Q δ).Generic,
    IsExtension h (forcing.world G)

theorem ForcingData.tower {h : SatisfiesZFWA0 m j} (B : ForcingData h) (e : Sentence sig)
    (ok : Item1IntrinsicArithmeticLeaves.Arithmetic e)
    (neg : ¬SetArithmetic.Holds m (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0)
    (n : Nat) : ∃ T : RankTower n, AtBase T choiceFormula ∧
      ¬AtBase T (SetArithmetic.sentence ArithmeticPath.canonical e) := by
  letI := B.order
  refine B.forcing.finiteTower B.laws (SetArithmetic.sentence ArithmeticPath.canonical e) ?_ ?_ n
  · intro δ lt G ref
    let R := B.forcing.world G
    let s := B.iteration.κ
    have inh : Nonempty (R.At s) := ⟨⟨_,(B.laws G).inhabited ref |>.choose_spec⟩⟩
    apply (R.sentence s _).mp
    exact (pureSentence_spec inh _ id choiceFormula).mp
      ((choice_spec inh _ id).mpr (B.ac lt G ref))
  · intro δ lt G ref yes
    obtain ⟨P,H,f,hf⟩ := B.extension lt G
    exact neg ((rank_arithmetic h H _ f hf (B.laws G) ref e ok).mpr yes)

end WA0Beeper.Choice
