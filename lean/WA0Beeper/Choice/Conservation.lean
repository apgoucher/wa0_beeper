import WA0Beeper.Choice.Countermodel
import WA0Beeper.Choice.Schemas
import WA0Beeper.Choice.Cumulative
import WA0Beeper.Choice.GroundArithmetic
import WA0Beeper.Theory.Presentation
import WA0Beeper.Theory

/-!
# Conservation via arbitrarily long finite towers

This route avoids a separate invocation of n-huge conservativity. In
particular the finite height needed by a fixed proof is obtained by
contradiction, without assigning a rank to each step of the proof.
-/

namespace WA0Beeper.Choice
open YesMetaZFC.Logic FirstOrder
open LaverWA0 WholenessProof CutoffReflection HereditaryModel

abbrev AtBase {n : Nat} (T : RankTower n) (p : HF.Formula 0) :=
  Eval (· = ·) T.mem (T.cut 0) p Fin.elim0

/-- If a pure sentence has a proof, some fixed finite height suffices to
force its truth at the bottom of *every* such tower with Choice there. -/
theorem finite_height {p : HF.Formula 0} (d : HilbertDerivation ZFCWA0 [] (pureSentence p)) :
    ∃ n : Nat, ∀ T : RankTower n, AtBase T choiceFormula → AtBase T p := by
  by_contra bad
  have counter : ∀ n, ∃ T : RankTower n, AtBase T choiceFormula ∧ ¬AtBase T p := by
    intro n
    simpa using (show ¬∀ T : RankTower n, AtBase T choiceFormula → AtBase T p
      from fun h => bad ⟨n,h⟩)
  let D : Limit.Towers := fun n => (counter n).choose
  have facts (n) : AtBase (D n) choiceFormula ∧ ¬AtBase (D n) p := (counter n).choose_spec
  let inh : Nonempty (Limit.Obj D) := ⟨Limit.obj (Limit.base D)⟩
  have h : Theory.Models (model inh Limit.mem Limit.j) ZFCWA0 := by
    apply (models_zfc_iff _).mpr
    exact ⟨schemaSound inh _ _ (Limit.wholeness D),
      (pureSentence_spec inh _ _ choiceFormula).mpr ((Limit.sentence D _).mpr
        (Filter.Eventually.of_forall fun n => (facts n).1))⟩
  have hp := (pureSentence_spec inh _ _ p).mp (d.sound h Env.empty)
  obtain ⟨n,ht⟩ := ((Limit.sentence D _).mp hp).exists
  exact (facts n).2 ht

/-- Both the table argument and the Choice argument need a countermodel
with a cofinal critical sequence. Passing to the ground cut preserves the
failure of the numerical sentence, including with nonstandard naturals. -/
theorem arithmetic_countermodel {e : Sentence Item1SchemaChallenge.sig}
    (ok : Item1IntrinsicArithmeticLeaves.Arithmetic e)
    (h : ¬Provable ZFWA0 (RawEndpoint.translation e)) :
    ∃ (V : Type) (m : V → V → Prop) (j : V → V) (C : CriticalRank m j),
      Countable C.W ∧ ¬SetArithmetic.Holds C.mem
        (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 := by
  obtain ⟨V,inh,m,j,hc,hm,hn⟩ := countermodel h
  have H := (schema_iff inh m j).mp hm
  let O := WA0Beeper.Theory.omegaOfZF H
  obtain ⟨C⟩ := (Cumulative.ofModel H).critical H O
  obtain ⟨I,⟨F⟩⟩ := O.numbers H
  refine ⟨V,m,j,C,Subtype.val_injective.countable,fun he => hn ?_⟩
  exact (pureSentence_spec inh m j _).mpr ((C.arithmetic F e ok).mpr he)

end WA0Beeper.Choice
