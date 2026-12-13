import Mathlib.Order.Monotone.Basic

/-!
# Application via elementary images of partial graphs

A restriction is a graph on a rank level. Its image under a is the
restriction of a·b to the image level. The graph laws give the commuting
square and the formula for the critical point of a·b.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech

/-- A family of embeddings with coded restrictions. E indexes the
embeddings, V contains the objects including the restricted graphs, and O
indexes the ordinals and their rank levels. The family can omit the
identity embedding as every member has a critical point. -/
structure RankEmbeddings (E O V : Type*) [LinearOrder O] where
  inLevel : O → V → Prop
  covers : ∀ x, ∃ δ, ∀ ε, δ ≤ ε → inLevel ε x
  name : O → V
  injective : Function.Injective name
  name_mem : ∀ δ ε, inLevel ε (name δ) ↔ δ < ε
  applies : V → V → V → Prop
  map : E → V → V
  ext : ∀ a b, (∀ x, map a x = map b x) → a = b
  act : E → O → O
  ordinal : ∀ a δ, map a (name δ) = name (act a δ)
  inflationary : ∀ a δ, δ ≤ act a δ
  strict : ∀ a, StrictMono (act a)
  cr : E → O
  fixes : ∀ a x, inLevel (cr a) x → map a x = x
  moves : ∀ a, act a (cr a) ≠ cr a
  map_application : ∀ a g x y, applies g x y → applies (map a g) (map a x) (map a y)
  map_identity : ∀ a g, (∀ x y, applies g x y → x = y) →
    ∀ x y, applies (map a g) x y → x = y
  graph : E → O → V
  restriction : ∀ a δ x y, applies (graph a δ) x y ↔ inLevel δ x ∧ map a x = y
  op : E → E → E
  image : ∀ a b δ, map a (graph b δ) = graph (op a b) (act a δ)

namespace RankEmbeddings

variable {E O V : Type*} [LinearOrder O] (F : RankEmbeddings E O V)

/-- The graph of a·b contains (a(x),a(b(x))). -/
theorem commute (a b : E) (x : V) :
    F.map (F.op a b) (F.map a x) = F.map a (F.map b x) := by
  obtain ⟨δ,hδ⟩ := F.covers x
  have app := (F.restriction b δ x _).mpr ⟨hδ δ (le_refl _),rfl⟩
  have moved := F.map_application a _ _ _ app
  rw [F.image] at moved
  exact ((F.restriction _ _ _ _).mp moved).2

theorem commute_ord (a b : E) (δ : O) :
    F.act (F.op a b) (F.act a δ) = F.act a (F.act b δ) := by
  apply F.injective
  rw [← F.ordinal, ← F.ordinal, F.commute, F.ordinal, F.ordinal]

theorem fixed (a : E) (δ : O) (h : δ < F.cr a) : F.act a δ = δ := by
  apply F.injective
  rw [← F.ordinal]
  exact F.fixes _ _ ((F.name_mem _ _).mpr h)

/-- The image of the restriction of b below its critical point is still
an identity graph. The next ordinal a(cr b) moves by commutation. -/
theorem cr_op (a b : E) : F.cr (F.op a b) = F.act a (F.cr b) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro smaller
    have eq := F.fixed (F.op a b) _ smaller
    rw [F.commute_ord] at eq
    exact F.moves b ((F.strict a).injective eq)
  · apply le_of_not_gt
    intro smaller
    have idGraph := F.map_identity a (F.graph b (F.cr b)) (by
      intro x y xy
      obtain ⟨mem,eq⟩ := (F.restriction _ _ _ _).mp xy
      exact (F.fixes b x mem).symm.trans eq)
    rw [F.image] at idGraph
    have mem := (F.name_mem _ _).mpr smaller
    have app := (F.restriction (F.op a b) _ _ _).mpr ⟨mem,rfl⟩
    have eq := idGraph _ _ app
    rw [F.ordinal] at eq
    exact F.moves _ (F.injective eq.symm)

end RankEmbeddings

end WA0Beeper.DoughertyJech
