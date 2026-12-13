import WA0Beeper.Choice.StageRecursion
import WA0Beeper.Choice.TermSupport
import WA0Beeper.Choice.TermCut

/-!
# Conditions with earlier terms as antecedents

A row (τ,i,y,a) promises the value y at index i of coordinate τ,
provided the earlier condition extends a. When testing p ≤ q at σ,
look at every coordinate τ < σ and every r below the restriction of p
to τ. The rows of p triggered by r must agree, and they must include
all values promised by q under that same trigger. Only the order up
to τ is used to make these tests.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Certificate
open Cumulative (ofModel)
open SetArithmetic (Holds rename holds_rename three)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) {n : ℕ}

/-- The antecedent a is tested against the earlier condition r. -/
def Fires (m : V → V → Prop) (R : V → V → V → Prop) (p τ r i y : V) :=
  ∃ a, Has m p τ i y a ∧ R τ r a

def Step (R : V → V → V → Prop) (σ p q : V) :=
  m p ((ofModel h).level σ) ∧ m q ((ofModel h).level σ) ∧ Raw (ofModel h) p ∧
    ∀ τ, m τ σ → Coordinate (ofModel h) τ → ∀ r, R τ r (cut h p τ) →
      ∀ i y, (Fires m R p τ r i y → ∀ z, Fires m R p τ r i z → y = z) ∧
        (Fires m R q τ r i y → Fires m R p τ r i y)

private def fireF (g p τ r i y : Fin n) : HF.Formula n :=
  ex (andF (hasF p.succ τ.succ i.succ y.succ 0) (tripleF g.succ τ.succ r.succ 0))

private theorem fire_spec (g p τ r i y : Fin n) (ξ : Fin n → V) :
    Holds m (fireF g p τ r i y) ξ ↔ Fires m (Triple m (ξ g)) (ξ p) (ξ τ) (ξ r) (ξ i) (ξ y) := by
  simp only [fireF,eval_ex,eval_and,eval_has,triple_spec,Fin.cases_succ,Fin.cases_zero]
  rfl

private def consistentF (g p q τ r : Fin n) : HF.Formula n :=
  let a := fireF g.succ.succ p.succ.succ τ.succ.succ r.succ.succ 1 0
  let b := fireF g.succ.succ q.succ.succ τ.succ.succ r.succ.succ 1 0
  let c := fireF g.succ.succ.succ p.succ.succ.succ τ.succ.succ.succ r.succ.succ.succ 2 0
  .all (.all (andF (.imp a (.all (.imp c (.eq 1 0)))) (.imp b a)))

private def stepF (g σ p q : Fin n) : HF.Formula n :=
  let H := ofModel h
  let old := ex (andF (cutF h p.succ.succ.succ (Fin.succ (Fin.succ 0)) 0) (tripleF g.succ.succ.succ (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0))
  andF (inLevelF H p σ) <| andF (inLevelF H q σ) <| andF (rename (fun _ => p) (rawF H))
    (.all (.imp (.mem 0 σ.succ) (.imp (coordinateF H 0) (.all
      (.imp old (consistentF g.succ.succ p.succ.succ q.succ.succ 1 0))))))

private theorem step_spec (g σ p q : Fin n) (ξ : Fin n → V) :
    Holds m (stepF h g σ p q) ξ ↔ Step h (Triple m (ξ g)) (ξ σ) (ξ p) (ξ q) := by
  have raw : Holds m (rename (fun _ => p) (rawF (ofModel h))) ξ ↔ Raw (ofModel h) (ξ p) :=
    (holds_rename ..).trans (raw_spec _ _)
  simp only [stepF,consistentF,eval_and,eval_inLevel,raw,eval_all,eval_imp,eval_mem,
    eval_coordinate,eval_ex,eval_cut,triple_spec,fire_spec,eval_eq,Fin.cases_succ,
    Fin.cases_zero,exists_eq_left]
  rfl

def test : StageTest (ofModel h) where
  step := Step h
  formula := stepF h
  spec := step_spec h
  small := fun _ _ _ _ e => ⟨e.1,e.2.1⟩
  congr := by
    intro R T σ prev p q
    unfold Step
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro τ
    apply forall_congr'
    intro lt
    simp only [Fires,prev τ lt]

abbrev Below := (test h).rel
abbrev Valid (σ p : V) := Below h σ p p
abbrev Active := Fires m (Below h)

theorem equation {σ : V} (reg : WA0Beeper.Choice.Regular (ofModel h) σ) (p q : V) :
    Below h σ p q ↔ Step h (Below h) σ p q :=
  (test h).equation h reg.ord p q

end WA0Beeper.Choice.SetForcing.Term
