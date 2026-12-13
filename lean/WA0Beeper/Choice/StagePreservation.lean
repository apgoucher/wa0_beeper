import WA0Beeper.Choice.Decisions
import WA0Beeper.Choice.RankChoice

/-!
# Obtaining the rank axioms from the orders

At κ every condition is fixed. Projection from the image order therefore
bounds predense families, and elementarity carries that bound along the
critical sequence. Decisions made by the head below a single condition
in the later generic now give subset closure. For Choice it suffices to
enumerate the checked ground levels strictly below κ.
-/

namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)

variable {V : Type} {m : V → V → Prop} {j : V → V} {G : Ground m j}
  {ρ κ : V} {D : G.StageSystem ρ κ}

theorem Ground.StageSystem.fixedLevel (D : G.StageSystem ρ κ) (x : V) :
    j x = x ↔ m x D.first.val.level := by
  let H := Cumulative.ofModel G.theory
  let f := Map.original G.theory H
  have le : D.first.val ≤ f.cr := by
    apply le_of_not_gt
    intro lt
    exact f.moves_cr (Ordinal.ext ((G.fixed _).mpr
      ((D.base _ (D.initial.1.descend lt)).mpr lt)))
  refine ⟨fun e => (D.first.val.low x).mpr ?_,fun hx => f.fixes x (Ordinal.mono le hx)⟩
  have o : Theory.IsOrdinal m (H.rank x) := Cumulative.ordinal G.theory
    (Theory.structuralRecursion G.theory (Cumulative.successorOp G.theory)) x
  apply (D.base _ o).mp
  apply (G.fixed _).mp
  rw [← Hierarchy.commute G.theory H.rank_def,e]

namespace SetForcing.GroundOrders

variable (B : GroundOrders D)

theorem predense (i : ℕ) :
    (B.P (D.next^[i] D.first)).BoundedPredense (Cumulative.ofModel G.theory)
      (D.next^[i] D.first).val.val := by
  induction i with
  | zero =>
    exact (B.proj D.moves).boundedPredense_all G.theory (B.carrier _) (B.relation _)
      (Cumulative.ofModel G.theory) κ D.moves
      (fun d hd => (D.fixedLevel d).mp ((G.fixed d).mpr (B.small _ hd)))
      (fun d => (D.fixedLevel d).mpr)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.transfer G.theory (B.carrier _) (B.relation _)

/-- The quotient decides a bounded collection of membership questions
simultaneously, allowing a different dense set of head conditions for
each question. Only critical iterates are used as heads here. -/
def Decisions : Prop :=
  ∀ (i : ℕ) {δ}, D.next^[i] D.first < δ → ∀ F : (B.P δ).Generic,
    RankNames.Decides B.P δ (D.next^[i] D.first) F

def Enumerations : Prop :=
  ∀ {δ}, D.first < δ → ∀ F : (B.P δ).Generic,
    ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < D.first.val →
      Extension.Enumerated G.theory F β.level

variable [Countable V]

theorem ranks (decisions : B.Decisions) : (RankNames.stageOrders B).represented.RankConditions := by
  constructor
  rintro δ F _ ⟨i,rfl⟩ lt
  exact RankNames.subsets_of_decisions B.P δ _ ((B.P δ).generic F) (B.predense i)
    (B.proj lt) (decisions i lt _)

/-- Construct the input for the overlapping lifts and finite tower. -/
noncomputable def data (decisions : B.Decisions) (enums : B.Enumerations) :
    ForcingData G.theory := by
  let A := (RankNames.stageOrders B).represented
  have laws : A.RankConditions := B.ranks decisions
  refine A.data (A.rankLaws laws) ?_
  intro δ lt F ref
  exact Extension.rankChoice B.P D.first ((B.P δ).generic F) (enums lt _)
    (A.reflected F laws ref)

end SetForcing.GroundOrders
end WA0Beeper.Choice
