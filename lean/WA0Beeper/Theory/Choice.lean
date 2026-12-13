import WA0Beeper.Theory.WholenessProof

/-! Choice in the pure language of sets. A family of pairwise disjoint
nonempty sets has a transversal meeting each member in exactly one point. -/

namespace LaverWA0.WholenessProof

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffReflection (Eval)

/-- All quantifiers range over the given model, including the quantifier
over the transversal. -/
def SatisfiesChoice {V : Type} (m : V → V → Prop) : Prop :=
  ∀ a, (∀ x, m x a → ∃ y, m y x) →
    (∀ x, m x a → ∀ y, m y a → ∀ z, m z x → m z y → x = y) →
    ∃ c, ∀ x, m x a → ∃ y, m y x ∧ m y c ∧ ∀ z, m z x → m z c → z = y

private def ex {n} (p : HF.Formula (n+1)) : HF.Formula n :=
  .imp (.all (.imp p .bot)) .bot

private def andF {n} (p q : HF.Formula n) : HF.Formula n :=
  .imp (.imp p (.imp q .bot)) .bot

/-- The formulas with one free variable take the family as their argument. -/
private def nonemptyMembers : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (.mem 0 1)))

private def pairwiseDisjoint : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 2)
    (.all (.imp (.mem 0 2) (.imp (.mem 0 1) (.eq 2 1)))))))

private def hasTransversal : HF.Formula 1 :=
  ex (.all (.imp (.mem 0 2) (ex (andF (.mem 0 1) (andF (.mem 0 2)
    (.all (.imp (.mem 0 2) (.imp (.mem 0 3) (.eq 0 1)))))))))

def choiceFormula : HF.Formula 0 :=
  .all (.imp nonemptyMembers (.imp pairwiseDisjoint hasTransversal))

def choice : Sentence lang := pureSentence choiceFormula

variable {V : Type}

private theorem eval_ex (m : V → V → Prop) {n} (p : HF.Formula (n+1)) (ρ : Fin n → V) :
    Eval Eq m (fun _ => True) (ex p) ρ ↔ ∃ x, Eval Eq m (fun _ => True) p (Fin.cases x ρ) := by
  change (¬∀ x, True → ¬Eval Eq m (fun _ => True) p (Fin.cases x ρ)) ↔ _
  simp

private theorem eval_and (m : V → V → Prop) {n} (p q : HF.Formula n) (ρ : Fin n → V) :
    Eval Eq m (fun _ => True) (andF p q) ρ ↔
      Eval Eq m (fun _ => True) p ρ ∧ Eval Eq m (fun _ => True) q ρ := by
  change (¬(Eval Eq m (fun _ => True) p ρ → ¬Eval Eq m (fun _ => True) q ρ)) ↔ _
  tauto

theorem choice_spec (inh : Nonempty V) (m : V → V → Prop) (J : V → V) :
    choice.TrueIn (model inh m J) ↔ SatisfiesChoice m := by
  rw [choice, pureSentence_spec, choiceFormula]
  simp only [SatisfiesChoice, nonemptyMembers, pairwiseDisjoint, hasTransversal,
    eval_ex, eval_and, Eval, true_implies, Fin.cases_zero]
  rfl

/-- Extend the native Hilbert theory by a single pure sentence. -/
def ZFCWA0 : Theory lang := fun s => ZFWA0 s ∨ s = choice

theorem models_zfc_iff (M : Structure lang) :
    Theory.Models M ZFCWA0 ↔ Theory.Models M ZFWA0 ∧ choice.TrueIn M := by
  constructor
  · exact fun h => ⟨fun s a => h s (.inl a), h choice (.inr rfl)⟩
  · rintro ⟨h, ac⟩ s (a | rfl)
    · exact h s a
    · exact ac

end LaverWA0.WholenessProof
