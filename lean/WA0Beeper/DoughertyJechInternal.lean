import WA0Beeper.DoughertyJechSteel
import Mathlib.Tactic.Tauto

/-!
# The descent argument with coded well-orders

A model's ordinal order may be ill-founded externally. In this version of
the Steel argument, we use a minimum principle only for first-order
formulas with parameters. All functions used to compare order types have
graphs in the object sort. We also allow the sequence of embeddings to
be indexed by a nonstandard number sort.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.RankEmbeddings

variable {E O V : Type*} [LinearOrder O] (F : RankEmbeddings E O V)

/-- A graph in the model presenting the order type of a set of ordinals.
The function rank is just a way of reading the graph on its domain. -/
structure Collapse (s : Set O) where
  length : O
  rank : O → O
  code : V
  graph : ∀ α ξ, F.applies code (F.name α) (F.name ξ) ↔ α ∈ s ∧ rank α = ξ
  bounded : ∀ α ∈ s, rank α < length
  onto : ∀ ξ < length, ∃ α ∈ s, rank α = ξ
  order : ∀ α ∈ s, ∀ β ∈ s, rank α < rank β ↔ α < β

/-- Observations from a single graph restricted to inputs in a rank.
This makes sense without extending the graph to a global embedding. -/
def values (γ : O) (g : V) : Set O :=
  {α | ∃ f x, F.inLevel γ f ∧ F.inLevel γ x ∧ F.Observe g f x α}

theorem values_graph (a : E) (γ : O) :
    F.values γ (F.graph a γ) = F.represented γ a := by
  ext α
  simp [values, represented, F.observe_graph]
  tauto

/-- Change the description of the domain, preserving the actual length
and the graph of the order isomorphism. -/
def Collapse.reindex {F : RankEmbeddings E O V} {s t : Set O} (A : F.Collapse t)
    (e : s = t) : F.Collapse s where
  length := A.length
  rank := A.rank
  code := A.code
  graph := by rw [e]; exact A.graph
  bounded := by rw [e]; exact A.bounded
  onto := by rw [e]; exact A.onto
  order := by rw [e]; exact A.order

/-- Separation and Foundation for definable nonempty classes of ordinals.
Only variable 0 of the ordinal sort is varied. -/
def HasMinima (pair : V → V → V) : Prop :=
  ∀ φ v o, (∃ α, F.holds pair φ v (Function.update o 0 α)) →
    ∃ α, F.holds pair φ v (Function.update o 0 α) ∧
      ∀ β, F.holds pair φ v (Function.update o 0 β) → ¬ β < α

/-- The inputs for ordinal computations inside the model. Smallness is
expressed by the absence of a *coded* surjection from a lower level
onto γ. Composition takes the graph of (f,x) ↦ r(g(f)(x)), restricted
to ordinal values and to pairs from the given level. -/
structure InternalLevel (γ : O) extends F.LevelStructure γ where
  minima : F.HasMinima pair
  collapse : ∀ (a : E) (δ : O), F.Collapse (F.represented δ a)
  small : ∀ δ < γ, ∀ g, ¬ ∀ ξ < γ, ∃ f x, F.inLevel δ f ∧ F.inLevel δ x ∧
    F.applies g (pair f x) (F.name ξ)
  compose : ∀ δ < γ, ∀ g r : V, ∃ c,
    (∀ f x ξ, F.applies c (pair f x) (F.name ξ) ↔
      F.inLevel δ f ∧ F.inLevel δ x ∧
        ∃ α, F.Observe g f x α ∧ F.applies r (F.name α) (F.name ξ)) ∧
    ∀ β < γ, (∀ f x ξ, F.applies c (pair f x) (F.name ξ) → ξ < β) → F.inLevel γ c

namespace InternalLevel

variable {F} {γ : O} (C : F.InternalLevel γ)

/-- The composed collapse is bounded below γ. Otherwise its restriction
to ordinals below γ would contradict smallness. -/
theorem chart (a : E) (δ : O) (lt : δ < γ) :
    ∃ β < γ, ∃ c, F.inLevel γ c ∧ F.Chart C.pair (F.graph a δ) δ β c := by
  let H := C.collapse a δ
  obtain ⟨c,spec,low⟩ := C.compose δ lt (F.graph a δ) H.code
  have bounded (f x : V) (ξ : O) (h : F.applies c (C.pair f x) (F.name ξ)) :
      ξ < H.length := by
    obtain ⟨_,_,α,_,app⟩ := (spec ..).mp h
    obtain ⟨mem,rfl⟩ := (H.graph ..).mp app
    exact H.bounded _ mem
  have small : H.length < γ := by
    apply lt_of_not_ge
    intro ge
    apply C.small δ lt c
    intro ξ hξ
    obtain ⟨α,mem,e⟩ := H.onto ξ (lt_of_lt_of_le hξ ge)
    obtain ⟨f,x,hf,hx,app⟩ := mem
    exact ⟨f,x,hf,hx,(spec ..).mpr ⟨hf,hx,α,(F.observe_graph ..).mpr ⟨hf,app⟩,
      (H.graph ..).mpr ⟨⟨f,x,hf,hx,app⟩,e⟩⟩⟩
  refine ⟨H.length,small,c,low _ small bounded,?_⟩
  intro f x α hf hx obs
  have mem : α ∈ F.represented δ a := ⟨f,x,hf,hx,((F.observe_graph ..).mp obs).2⟩
  have code := (H.graph α _).mpr ⟨mem,rfl⟩
  refine ⟨H.rank α,H.bounded _ mem,(spec ..).mpr ⟨hf,hx,α,obs,code⟩,?_⟩
  intro g y α' ξ' hg hy obs' label lt'
  have mem' : α' ∈ F.represented δ a := ⟨g,y,hg,hy,((F.observe_graph ..).mp obs').2⟩
  have other := (spec g y _).mpr ⟨hg,hy,α',obs',(H.graph α' _).mpr ⟨mem',rfl⟩⟩
  have eq := F.injective (C.functional _ _ _ _ label other)
  rw [eq]
  exact (H.order _ mem _ mem').mpr lt'

/-- The ordinal ρ is the old rank of an observation whose image has
a smaller new rank. All data in this predicate are graph parameters. -/
private def Failure (g c old new : V) (ρ : O) : Prop :=
  ∃ f x α ξ η, F.inLevel γ f ∧ F.inLevel γ x ∧ F.Observe g f x α ∧
    F.applies c (C.pair f x) (F.name ξ) ∧
    F.applies old (F.name α) (F.name ρ) ∧
    F.applies new (F.name ξ) (F.name η) ∧ η < ρ

private def failureFormula : RankFormula :=
  .exV 1 <| .exV 2 <| .exO 2 <| .exO 3 <| .exO 4 <|
    .conj (.low 1 1) <| .conj (.low 2 1) <| .conj (.observe 1 2 2) <|
      .conj (.appPair 3 1 2 3) <| .conj (.ordPair 4 2 0) <|
        .conj (.ordPair 5 3 4) (.less 4 0)

private theorem least_failure (g c old new : V)
    (h : ∃ ρ, C.Failure g c old new ρ) :
    ∃ ρ, C.Failure g c old new ρ ∧ ∀ η, C.Failure g c old new η → ¬ η < ρ := by
  let v : Nat → V := fun i => if i = 0 then g else if i = 3 then c else if i = 4 then old else new
  let o : Nat → O := fun _ => γ
  have spec (ρ : O) : F.holds C.pair failureFormula v (Function.update o 0 ρ) ↔
      C.Failure g c old new ρ := by
    simp [failureFormula, RankFormula.observe, holds, Function.update, Failure, Observe, v, o]
  obtain ⟨ρ,hρ,min⟩ := C.minima failureFormula v o ((exists_congr spec).mpr h)
  exact ⟨ρ,(spec ρ).mp hρ,fun η hη => min η ((spec η).mpr hη)⟩

/-- The order type drops when the old graph sends a chart on a lower
level to a chart for the new graph. No global embeddings with these
graphs are required. -/
theorem localDrop (b : E) {δ : O} (lt : δ < γ) {g g' : V}
    (new : F.Collapse (F.values γ g)) (old : F.Collapse (F.values γ g'))
    (transfer : ∀ β < γ, ∀ c, F.inLevel γ c → F.Chart C.pair (F.graph b δ) δ β c →
      ∃ β' : O, β' ∈ F.values γ g ∧ ∃ d, F.applies g c d ∧ F.Chart C.pair g' γ β' d) :
    old.length < new.length := by
  obtain ⟨β,hβ,c,low,hc⟩ := C.chart b δ lt
  obtain ⟨β',top,d,appD,image⟩ := transfer β hβ c low hc
  have labels (f x : V) (α : O) (hf : F.inLevel γ f) (hx : F.inLevel γ x)
      (obs : F.Observe g' f x α) :
      ∃ ξ, ξ ∈ F.values γ g ∧ ξ < β' ∧ F.applies d (C.pair f x) (F.name ξ) ∧
        ∀ f' x' α' ξ', F.inLevel γ f' → F.inLevel γ x' → F.Observe g' f' x' α' →
          F.applies d (C.pair f' x') (F.name ξ') → α < α' → ξ < ξ' := by
    obtain ⟨ξ,below,app,ord⟩ := image f x α hf hx obs
    exact ⟨ξ,⟨c,C.pair f x,low,C.paired f x hf hx,d,appD,app⟩,below,app,ord⟩
  apply lt_of_not_ge
  intro ge
  -- If the new order were no shorter, the rank of the omitted bound
  -- would occur in the old order, giving a first counterexample.
  have bad : ∃ ρ, C.Failure g' d old.code new.code ρ := by
    obtain ⟨α,mem,eq⟩ := old.onto _ (lt_of_lt_of_le (new.bounded _ top) ge)
    obtain ⟨f,x,hf,hx,app⟩ := mem
    have obs := app
    obtain ⟨ξ,inNew,below,code,_⟩ := labels f x α hf hx obs
    exact ⟨_,f,x,α,ξ,_,hf,hx,obs,code,(old.graph ..).mpr ⟨⟨f,x,hf,hx,app⟩,eq⟩,
      (new.graph ..).mpr ⟨inNew,rfl⟩,(new.order _ inNew _ top).mpr below⟩
  obtain ⟨ρ,⟨f,x,α,ξ,η,hf,hx,obs,code,hOld,hNew,smaller⟩,minimal⟩ :=
    C.least_failure _ _ _ _ bad
  obtain ⟨mem,rank⟩ := (old.graph ..).mp hOld
  obtain ⟨inNew,rank'⟩ := (new.graph ..).mp hNew
  have below : η < old.length := lt_of_lt_of_le smaller
    (le_trans rank.ge (old.bounded _ mem).le)
  obtain ⟨α',mem',eq⟩ := old.onto η below
  have prev : α' < α := (old.order _ mem' _ mem).mp (by rwa [eq,rank])
  obtain ⟨f',x',hf',hx',app'⟩ := mem'
  have obs' := app'
  obtain ⟨ξ',inNew',_,code',order⟩ := labels f' x' α' hf' hx' obs'
  have less := (new.order _ inNew' _ inNew).mpr (order _ _ _ _ hf hx obs code prev)
  rw [rank'] at less
  exact minimal η ⟨f',x',α',ξ',_,hf',hx',obs',code',
    (old.graph ..).mpr ⟨⟨f',x',hf',hx',app'⟩,eq⟩,(new.graph ..).mpr ⟨inNew',rfl⟩,less⟩ smaller

end InternalLevel

end WA0Beeper.DoughertyJech.RankEmbeddings
