import WA0Beeper.Theory.WholenessProof
import WA0Beeper.Foundation.Automation.SyntaxNatCoding
import WA0Beeper.Foundation.Logic.FirstOrder.Completeness.StrongCompleteness
import Mathlib.Data.Countable.Basic

/-!
# Countable countermodels in the language of WA₀

The forcing argument starts with a countable, possibly ill-founded model.
Use the Henkin construction itself to obtain countability. A representative of
a canonical-model element is a closed term, which can be coded by the sentence
equating it with itself. No external well-foundedness or ω-standardness of the
model is used.
-/

namespace WA0Beeper.Choice
open YesMetaZFC.Logic FirstOrder HenkinSignature Completeness Henkin
open YesMetaZFC.Automation.SyntaxNatCoding
open LaverWA0.WholenessProof

private def symbols : SymbolCoding lang where
  sort := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  function := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  relation := ⟨fun _ => 0, fun _ _ _ => rfl⟩

private theorem countableCarriers {T : Theory (HSignature lang)}
    {B : Background T} (r : Result B) :
    Countable ((CanonicalModel.model r).Carrier ()) := by
  let rep := fun x : CanonicalModel.Carrier r () => CanonicalModel.representative r x
  let S := formula_coding symbols.henkin
  apply Function.Injective.countable
    (f := fun x : CanonicalModel.Carrier r () => S.encode (.equal (rep x) (rep x)))
  intro x y h
  have eq := S.injective h
  have e : rep x = rep y := by injection eq
  exact (CanonicalModel.classOf_representative r x).symm.trans
    ((congrArg (CanonicalModel.classOf r) e).trans (CanonicalModel.classOf_representative r y))

private theorem countableReduct {T : Theory lang} {s : Sentence lang}
    (h : ¬ Provable T s) :
    ∃ M : Structure.{0,0,0,0} lang, Countable (M.Carrier ()) ∧
      Theory.Models M T ∧ ¬s.TrueIn M := by
  have nd : ¬Derives (liftTheory T) [] (liftFormula s) :=
    fun d => h (Derives.lowerHenkin d)
  let b : Background (liftTheory T) :=
    ⟨fun f => nd (Derives.falsum_elim f), fun t => liftTheory_avoids t⟩
  let r := Construction.refutation_result b (schedule symbols) (liftFormula s) nd
  refine ⟨henkinReduct (CanonicalModel.model r), countableCarriers r,
    models_henkinReduct (CanonicalModel.models_background r), ?_⟩
  have hn : r.candidate (.neg (liftFormula s)) :=
    Construction.refutation_result_contains_neg b (schedule symbols) _ nd
  have hn' := (CanonicalModel.truth_lemma r (.neg (liftFormula s))).mpr hn
  intro hs
  exact hn' ((trueIn_liftFormula s).mpr hs)

/-- In this single-sorted signature a structure is given by the two
interpretations of ∈ and j. -/
private theorem unpack (M : Structure.{0,0,0,0} lang) :
    ∃ (V : Type) (h : Nonempty V) (m : V → V → Prop) (j : V → V),
      M = model h m j := by
  obtain ⟨D, ne, f, r⟩ := M
  refine ⟨D (), ne (), fun x y => r () (.cons x (.cons y .nil)),
    fun x => f () (.cons x .nil), ?_⟩
  have hf : f = (model (ne ()) (fun x y => r () (.cons x (.cons y .nil)))
      (fun x => f () (.cons x .nil))).funcInterp := by
    funext a v
    cases a
    cases v with | cons x v => cases v; rfl
  have hr : r = (model (ne ()) (fun x y => r () (.cons x (.cons y .nil)))
      (fun x => f () (.cons x .nil))).relInterp := by
    funext a v
    cases a
    cases v with | cons x v => cases v with | cons y v => cases v; rfl
  exact (congrArg₂ (fun f r => Structure.mk (σ := lang) D ne f r) hf hr)

/-- Countable completeness specialized to actual membership structures. -/
theorem countermodel {T : Theory lang} {s : Sentence lang} (h : ¬ Provable T s) :
    ∃ (V : Type) (inh : Nonempty V) (m : V → V → Prop) (j : V → V),
      Countable V ∧ Theory.Models (model inh m j) T ∧ ¬s.TrueIn (model inh m j) := by
  obtain ⟨M, hc, hm, hn⟩ := countableReduct h
  obtain ⟨V, inh, m, j, rfl⟩ := unpack M
  exact ⟨V, inh, m, j, hc, hm, hn⟩

end WA0Beeper.Choice
