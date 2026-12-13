import WA0Beeper.Choice.Projection
import WA0Beeper.Choice.Hierarchy
import WA0Beeper.Theory.Amenability

/-!
# Uniformly bounded predense families

Suppose j takes Q to a longer order Q' projecting to Q. For a small
family of dense sets the original conditions already give a predense
family in Q', bounded by the old stage κ. Elementarity lowers this single
bound below κ. Nothing in the argument chooses antichains or assumes
that the ground model satisfies Choice.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open Atomic (five mapFive)

variable {V : Type} {m : V → V → Prop} {j : V → V} {Q Q' : Order m}

namespace Order

def DenseFamily (Q : Order m) (X R : V) : Prop :=
  ∀ x, m x X → ∀ p, Q.Valid p → ∃ d, Q.Below d p ∧ Entry m R x d

def PredenseBelow (Q : Order m) (H : Hierarchy m) (κ X R : V) : Prop :=
  ∃ β, m β κ ∧ ∀ x, m x X → ∀ p, Q.Valid p →
    ∃ d, m d (H.level β) ∧ Q.Valid d ∧ Entry m R x d ∧
      ∃ r, Q.Below r p ∧ Q.Below r d

def BoundedPredense (Q : Order m) (H : Hierarchy m) (κ : V) : Prop :=
  ∀ X, m X (H.level κ) → ∀ R, Q.DenseFamily X R → Q.PredenseBelow H κ X R

-- The two family formulas use [R, X, κ, carrier, order].
private def denseF : HF.Formula 5 :=
  .all (.imp (.mem 0 2) (.all (.imp (.mem 0 5)
    (ex (andF (andF (.mem 0 6) (entry 7 0 1)) (entry 3 2 0))))))

private theorem dense_spec (Q : Order m) (κ X R : V) :
    Holds m denseF (five R X κ Q.carrier Q.relation) ↔ Q.DenseFamily X R := by
  simp only [denseF,eval_all,eval_imp,eval_mem,eval_ex,eval_and,eval_entry]
  rfl

private def predenseF (H : Hierarchy m) : HF.Formula 5 :=
  -- At the last existential the slots are [r,d,p,x,U,β,R,X,κ,carrier,order].
  let compatible : HF.Formula 10 := ex (andF
    (andF (.mem 0 9) (entry 10 0 2)) (andF (.mem 0 9) (entry 10 0 1)))
  let witness : HF.Formula 10 :=
    andF (.mem 0 3) (andF (.mem 0 8) (andF (entry 5 2 0) compatible))
  ex (andF (.mem 0 3) (ex (andF (rename (two 0 1) H.level_def.choose)
    (.all (.imp (.mem 0 4) (.all (.imp (.mem 0 7) (ex witness))))))))

private theorem predense_spec (Q : Order m) (H : Hierarchy m) (κ X R : V) :
    Holds m (predenseF H) (five R X κ Q.carrier Q.relation) ↔ Q.PredenseBelow H κ X R := by
  simp only [predenseF,eval_ex,eval_and,eval_all,eval_imp,eval_mem,eval_entry,holds_rename]
  apply exists_congr
  intro β
  apply and_congr Iff.rfl
  have e (U : V) : Fin.cases U (Fin.cases β (five R X κ Q.carrier Q.relation)) ∘
      two (0 : Fin 7) 1 = two U β := funext (Fin.cases rfl fun _ => rfl)
  simp only [e,H.level_def.choose_spec,exists_eq_left]
  rfl

/-- Pure formula for uniform bounded predensity in slots [κ, carrier, order]. -/
def boundedPredenseFormula (H : Hierarchy m) : HF.Formula 3 :=
  .all (.imp (ex (andF (rename (two 0 2) H.level_def.choose) (.mem 1 0)))
    (.all (.imp denseF (predenseF H))))

theorem boundedPredense_spec (Q : Order m) (H : Hierarchy m) (κ : V) :
    Holds m (boundedPredenseFormula H) (three κ Q.carrier Q.relation) ↔
      Q.BoundedPredense H κ := by
  rw [boundedPredenseFormula,eval_all]
  apply forall_congr'
  intro X
  rw [eval_imp,eval_ex,eval_all]
  apply imp_congr
  · have e (U : V) : five U X κ Q.carrier Q.relation ∘ two (0 : Fin 5) 2 = two U κ :=
      funext (Fin.cases rfl fun _ => rfl)
    change (∃ U, Holds m _ (five U X κ Q.carrier Q.relation)) ↔ _
    simp only [eval_and,holds_rename,eval_mem,e,H.level_def.choose_spec,exists_eq_left]
    rfl
  · apply forall_congr'
    intro R
    rw [eval_imp]
    exact imp_congr (dense_spec Q κ X R) (predense_spec Q H κ X R)

/-- The universal assertion transfers to successive stages, including
families that are not themselves in the pointwise image of j. -/
theorem BoundedPredense.transfer {H : Hierarchy m} {κ : V}
    (h : SatisfiesZFWA0 m j) (hc : j Q.carrier = Q'.carrier)
    (hr : j Q.relation = Q'.relation) (property : Q.BoundedPredense H κ) :
    Q'.BoundedPredense H (j κ) := by
  have e := (h.elementary _ _).mp ((boundedPredense_spec Q H κ).mpr property)
  have eq : j ∘ three κ Q.carrier Q.relation = three (j κ) Q'.carrier Q'.relation :=
    funext (Fin.cases rfl fun i => Fin.cases hc (fun _ => hr) i)
  rw [eq] at e
  exact (boundedPredense_spec Q' H _).mp e

end Order

namespace Projection
variable (π : Projection Q Q') (h : SatisfiesZFWA0 m j)
  (hc : j Q.carrier = Q'.carrier) (hr : j Q.relation = Q'.relation)
  (H : Hierarchy m) (κ : V) (move : m κ (j κ))
  (small : ∀ d, Q.Valid d → m d (H.level κ))

include π h hc hr move small

theorem boundedPredense (fixed : ∀ d, Q.Valid d → j d = d)
    (X : V) (hx : j X = X) (allfixed : ∀ x, m x X → j x = x)
    (R : V) (dense : Q.DenseFamily X R) : Q.PredenseBelow H κ X R := by
  apply (Q.predense_spec H κ X R).mp
  apply (h.elementary _ _).mpr
  rw [mapFive,hx,hc,hr]
  apply (Q'.predense_spec H _ _ _).mpr
  refine ⟨κ,move,?_⟩
  intro x xX p hp
  obtain ⟨d,le,e⟩ := dense x xX _ (π.valid hp)
  obtain ⟨r,rp,rd⟩ := π.lift hp le
  obtain ⟨vd,k⟩ := π.tag le.1 rp.1
  have e' := (h.map_entry R x d).mp e
  rw [allfixed x xX,fixed d le.1] at e'
  exact ⟨d,small d le.1,vd,e',r,rp,k.mpr rd⟩

theorem boundedPredense_all (fixesRank : ∀ d, m d (H.level κ) → j d = d) :
    Q.BoundedPredense H κ := by
  intro X low
  apply π.boundedPredense h hc hr H κ move small
    (fun d hd => fixesRank d (small d hd)) X (fixesRank X low)
  intro x hx
  exact fixesRank _ ((H.level_spec ..).mpr (H.trans (H.lower hx) ((H.level_spec ..).mp low)))

end Projection
end WA0Beeper.Choice.SetForcing
