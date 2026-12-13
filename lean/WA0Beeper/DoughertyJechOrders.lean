import WA0Beeper.DoughertyJechCollapse

/-!
# Defining the order type of a local graph

The order type of the ordinals represented by a graph is uniquely
characterised by a first-order property. This lets us compare order
types inside the model, even when its ordinals are externally ill-founded.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.RankEmbeddings

open LaverWA0 HereditaryModel
open SetArithmetic (Holds)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {E O : Type*} [LinearOrder O] {R : RankEmbeddings E O V} {γ : O}

namespace Collapse

variable {s : Set O} {pair : V → V → V} (A B : R.Collapse s)

/-- The first ordinal assigned a smaller rank in one presentation would
already have a predecessor with the same property. -/
private theorem length_le (mins : R.HasMinima pair) : A.length ≤ B.length := by
  apply le_of_not_gt
  intro lt
  obtain ⟨α,hα,e⟩ := A.onto _ lt
  let v : Nat → V := fun i => if i = 0 then B.code else A.code
  let o : Nat → O := fun _ => α
  let p : RankFormula := .exO 1 <| .exO 2 <|
    .conj (.ordPair 0 0 1) <| .conj (.ordPair 1 0 2) (.less 1 2)
  have spec (x : O) : R.holds pair p v (Function.update o 0 x) ↔
      x ∈ s ∧ B.rank x < A.rank x := by
    simp [p, holds, v, Function.update, A.graph, B.graph]
    constructor
    · rintro ⟨_,⟨hx,rfl⟩,_,⟨_,rfl⟩,h⟩
      exact ⟨hx,h⟩
    · rintro ⟨hx,h⟩
      exact ⟨_,⟨hx,rfl⟩,_,⟨hx,rfl⟩,h⟩
  have bad : B.rank α < A.rank α := e.symm ▸ B.bounded _ hα
  obtain ⟨x,hx,min⟩ := mins p v o ⟨α,(spec _).mpr ⟨hα,bad⟩⟩
  obtain ⟨mem,smaller⟩ := (spec x).mp hx
  obtain ⟨y,mem',rank⟩ := A.onto _ (lt_trans smaller (A.bounded _ mem))
  have prev := (A.order y mem' x mem).mp (by rwa [rank])
  have low := (B.order y mem' x mem).mpr prev
  exact min y ((spec y).mpr ⟨mem',by rwa [rank]⟩) prev

theorem length_unique (mins : R.HasMinima pair) : A.length = B.length :=
  le_antisymm (A.length_le B mins) (B.length_le A mins)

end Collapse

namespace Realization

private def Presentation (R : RankEmbeddings E O V) (s : Set O) (θ : O) (c : V) : Prop :=
  (∀ α ξ, R.applies c (R.name α) (R.name ξ) → α ∈ s ∧ ξ < θ) ∧
  (∀ α ∈ s, ∃ ξ, R.applies c (R.name α) (R.name ξ)) ∧
  (∀ ξ < θ, ∃ α, R.applies c (R.name α) (R.name ξ)) ∧
  ∀ α ξ β η, R.applies c (R.name α) (R.name ξ) →
    R.applies c (R.name β) (R.name η) → α < β → ξ < η

private theorem presentation_iff (L : R.InternalLevel γ) {s : Set O}
    (A : R.Collapse s) (θ : O) :
    (∃ c, Presentation R s θ c) ↔ θ = A.length := by
  classical
  constructor
  · rintro ⟨c,bound,total,onto,ord⟩
    have existsRank (α : O) : ∃ ξ, α ∈ s → R.applies c (R.name α) (R.name ξ) := by
      by_cases mem : α ∈ s
      · obtain ⟨ξ,hξ⟩ := total α mem
        exact ⟨ξ,fun _ => hξ⟩
      · exact ⟨θ,fun h => (mem h).elim⟩
    let r (α) := Classical.choose (existsRank α)
    have app (α : O) (mem : α ∈ s) : R.applies c (R.name α) (R.name (r α)) :=
      Classical.choose_spec (existsRank α) mem
    have read (α ξ : O) : R.applies c (R.name α) (R.name ξ) ↔ α ∈ s ∧ r α = ξ := by
      constructor
      · intro e
        have mem := (bound _ _ e).1
        exact ⟨mem,R.injective (L.functional _ _ _ _ (app _ mem) e)⟩
      · rintro ⟨mem,rfl⟩
        exact app α mem
    have order (α : O) (hα : α ∈ s) (β : O) (hβ : β ∈ s) : r α < r β ↔ α < β := by
      refine ⟨?_,ord _ _ _ _ (app _ hα) (app _ hβ)⟩
      intro lt
      rcases lt_trichotomy α β with ab|eq|ba
      · exact ab
      · exact (lt.ne (congrArg r eq)).elim
      · exact (not_lt_of_ge (ord _ _ _ _ (app _ hβ) (app _ hα) ba).le lt).elim
    have surj (ξ : O) (lt : ξ < θ) : ∃ α ∈ s, r α = ξ := by
      obtain ⟨α,e⟩ := onto _ lt
      exact ⟨α,(read ..).mp e⟩
    let B : R.Collapse s := ⟨θ,r,c,read,fun _ mem => (bound _ _ (app _ mem)).2,surj,order⟩
    exact B.length_unique A L.minima
  · rintro rfl
    refine ⟨A.code,?_,?_,?_,?_⟩
    · intro α ξ e
      obtain ⟨mem,rfl⟩ := (A.graph ..).mp e
      exact ⟨mem,A.bounded α mem⟩
    · exact fun _ mem => ⟨_,(A.graph ..).mpr ⟨mem,rfl⟩⟩
    · intro ξ lt
      obtain ⟨α,mem,e⟩ := A.onto ξ lt
      exact ⟨_,(A.graph ..).mpr ⟨mem,e⟩⟩
    · intro α ξ β η e e'
      obtain ⟨ha,rfl⟩ := (A.graph ..).mp e
      obtain ⟨hb,rfl⟩ := (A.graph ..).mp e'
      exact (A.order _ ha _ hb).mpr

private def seen (α : Nat) : RankFormula :=
  .exV 2 <| .exV 3 <| .conj (.low 2 1) <| .conj (.low 3 1) (.observe 2 3 α)

/-- Object 0 is the restriction and ordinal 0 its proposed order type.
Ordinal 1 names the level. Object 1 is bound to the comparison graph. -/
private def orderFormula : RankFormula :=
  .exV 1 <|
  .conj (.allO 2 <| .allO 3 <| .imp (.ordPair 1 2 3) (.conj (seen 2) (.less 3 0))) <|
  .conj (.allO 2 <| .imp (seen 2) (.exO 3 (.ordPair 1 2 3))) <|
  .conj (.allO 3 <| .imp (.less 3 0) (.exO 2 (.ordPair 1 2 3))) <|
  .allO 2 <| .allO 3 <| .allO 4 <| .allO 5 <|
    .imp (.ordPair 1 2 3) <| .imp (.ordPair 1 4 5) <| .imp (.less 2 4) (.less 3 5)

private theorem orderFormula_spec (L : R.InternalLevel γ) (pair : V → V → V) (g : V)
    (A : R.Collapse (R.values γ g)) (θ : O) :
    R.holds pair orderFormula (Function.update (fun _ => R.name γ) 0 g)
      (Function.update (fun _ => γ) 0 θ) ↔ θ = A.length := by
  rw [← presentation_iff L A θ]
  simp [orderFormula,seen,RankFormula.observe,holds,Function.update,Presentation,values,Observe]

variable {H : Choice.Hierarchy m} (D : R.Realization m H) (h : SatisfiesZFWA0 m j)

include D h

/-- A pure formula assigning its ordinal length to each local graph.
This works on arbitrary sets, including graphs that have no extension
to a global elementary embedding. -/
theorem localOrders (L : R.InternalLevel γ) :
    ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ g y,
      Holds m q (Fin.cases y (Fin.cases g ρ)) ↔ y = R.name (D.localCollapse h γ g).length := by
  obtain ⟨n,q,ρ,spec⟩ := (D.atoms h).binaryPredicate orderFormula (fun _ => R.name γ) (fun _ => γ)
  refine ⟨n,q,ρ,fun g y => ?_⟩
  rw [spec]
  simp only [orderFormula_spec L _ _ (D.localCollapse h γ g), exists_eq_right]

end Realization
end WA0Beeper.DoughertyJech.RankEmbeddings
