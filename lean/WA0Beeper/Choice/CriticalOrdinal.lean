import WA0Beeper.Choice.GroundEmbeddings
import WA0Beeper.Choice.Cumulative
import WA0Beeper.Embeddings.Critical

/-! The critical ordinal of the cofinal ground model and its finite iterates. -/

namespace WA0Beeper.Choice.Ground
open LaverWA0 VonNeumannArithmetic Theory
open SetArithmetic (Holds two)
open WA0Beeper.DoughertyJech.Embeddings

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- Any ordinal in the fixed part is strictly below every moved ordinal. -/
theorem below_moved (G : Ground m j) {ρ κ : V} (ord : IsOrdinal m ρ)
    (low : m ρ G.base) (k : IsOrdinal m κ) (moved : j κ ≠ κ) : m ρ κ := by
  rcases IsOrdinal.compare G.theory ord k with lt|rfl|gt
  · exact lt
  · exact (moved ((G.fixed _).mpr low)).elim
  · exact (moved ((G.fixed _).mpr (G.transitive low gt))).elim

/-- The ordinals in the base are precisely those below κ. Transporting this
bound along the iterates gives cofinality among the ground ordinals. -/
theorem criticalOrdinal (G : Ground m j) :
    ∃ κ, IsOrdinal m κ ∧ m κ (j κ) ∧ (∀ x, m x κ → j x = x) ∧
      (∀ x, IsOrdinal m x → ∃ n : Nat, m x (j^[n] κ)) ∧
      (∀ x, IsOrdinal m x → (m x G.base ↔ m x κ)) := by
  let H := Cumulative.ofModel G.theory
  let a := Map.original G.theory H
  let κ := a.cr.val
  have fk : H.rank κ = κ := a.cr.fixed
  have ord : IsOrdinal m κ := by
    have k : IsOrdinal m (H.rank κ) := Cumulative.ordinal G.theory
      (structuralRecursion G.theory (Cumulative.successorOp G.theory)) κ
    exact fk ▸ k
  have moved : j κ ≠ κ := fun e => a.moves_cr (Ordinal.ext e)
  have high : m κ (j κ) := (a.inflationary a.cr).resolve_right (Ne.symm a.moves_cr)
  have fixed (x) (hx : m x κ) : j x = x := by
    have fx := H.ordinal (x := κ) (by rwa [fk])
    exact a.fixes x ((a.cr.low x).mpr (by rwa [fx]))
  have below (x) (hx : IsOrdinal m x) : m x G.base ↔ m x κ :=
    ⟨fun low => G.below_moved hx low ord moved, fun lt => (G.fixed _).mp (fixed x lt)⟩
  refine ⟨κ,ord,high,fixed,?_,below⟩
  let p : HF.Formula 2 := .all (.imp (ordinalFormula 0) (.imp (.mem 0 1) (.mem 0 2)))
  have spec (u v : V) : Holds m p (two u v) ↔ ∀ x, IsOrdinal m x → m x u → m x v := by
    simp only [p,eval_all,eval_imp,eval_ordinal,eval_mem]
    rfl
  intro x hx
  obtain ⟨n,inside⟩ := G.cover x
  have e := (G.iterate_elementary n p (two G.base κ)).mp
    ((spec _ _).mpr (fun t ht => (below t ht).mp))
  have eq : j^[n] ∘ two G.base κ = two (j^[n] G.base) (j^[n] κ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at e
  exact ⟨n,(spec _ _).mp e x hx inside⟩

/-- The graph on each rank is supplied by amenability for the fixed
standard iterate n. -/
theorem iterateMap (G : Ground m j) (n : Nat) (moved : ∃ x, j^[n] x ≠ x) :
    ∃ a : Map G.theory (Cumulative.ofModel G.theory), a.fn = j^[n] := by
  refine ⟨⟨j^[n],G.iterate_elementary n,?_,moved⟩,rfl⟩
  intro α
  obtain ⟨g,lookup,clean⟩ := G.theory.amenable α.level n
  exact ⟨g,fun x y => (lookup x y).trans (and_congr Iff.rfl eq_comm),clean⟩

end WA0Beeper.Choice.Ground
