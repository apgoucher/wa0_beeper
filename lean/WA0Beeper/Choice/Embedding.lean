import WA0Beeper.Choice.Lift
import WA0Beeper.Theory.SetTheory
import Mathlib.Data.Nat.Basic

/-!
# The lifted partial elementary embedding

We use names for elements of the rank at a stage, so the forcing relation
in this file is for formulas relativized to that rank. `RankForcing`
specifies the truth lemma, preservation of the forcing relation by the
ground embedding, and compatibility with passing to a later stage.
The proof first transfers truth on names, then uses the equality formula
to descend to their values. The choice of representatives is external.
The graph itself is internal because it is the image of a set of names.
-/

namespace WA0Beeper.Choice
open LaverWA0 CutoffReflection

/-- Ranks in the last extension (at δ). The intended interpretation of
`level s` is the set V_s for s < δ. -/
structure Ranks (S : Type) where
  V : Type
  mem : V → V → Prop
  level : S → V

namespace Ranks
variable {S : Type} (R : Ranks S)

def rank (s : S) (x : R.V) := R.mem x (R.level s)
abbrev At (s : S) := {x // R.rank s x}

end Ranks

variable {S : Type} [Preorder S] {I : Iteration S}

/-- The additional inputs to the lifting criterion. `Name a` is a set
of names forced to lie in V_a, covering the whole rank. The truth lemma
is stated using the preserved rank in the later extension. Small names
are names supported below κ, which suffice to name all elements of V_κ.
Their trivial extensions to larger stages commute with j.

The last property supplies bounded Separation for an action on values
of names. In the generic quotient this follows from the ground graph
on the set of names and ordinary Separation. -/
structure RankForcing (I : Iteration S) where
  world : ∀ {δ}, (I.Q δ).Generic → Ranks S
  Name : S → Type
  act : ∀ {a}, Name a → Name (I.j a)
  val : ∀ {a δ} (_ : a < δ) (G : (I.Q δ).Generic), Name a → (world G).At a
  cover : ∀ {a δ} (h : a < δ) (G : (I.Q δ).Generic), Function.Surjective (val h G)
  forces : ∀ {a r}, (I.Q a).Cond → HF.Formula r → (Fin r → Name a) → Prop
  truth : ∀ {a δ} (h : a < δ) (G : (I.Q δ).Generic) {r} (p : HF.Formula r) (τ : Fin r → Name a),
    Eval Eq (world G).mem ((world G).rank a) p (Subtype.val ∘ val h G ∘ τ) ↔
      ∃ q, (I.restrict h G).holds q ∧ forces q p τ
  transfer : ∀ {a r} (q : (I.Q a).Cond) (p : HF.Formula r) (τ : Fin r → Name a),
    forces q p τ → forces (I.act q) p (act ∘ τ)
  levelName : ∀ {s a : S}, s < a → Name a
  level_act : ∀ {s a : S} (h : s < a), act (levelName h) = levelName (I.strict h)
  level_val : ∀ {s a δ : S} (h : s < a) (k : a < δ) (G : (I.Q δ).Generic),
    (val k G (levelName h)).val = (world G).level s
  SmallName : Type
  extend : ∀ {a}, I.κ < a → SmallName → Name a
  small_cover : ∀ {a δ} (h : I.κ < a) (k : a < δ) (G : (I.Q δ).Generic)
    (x : (world G).V), (world G).rank I.κ x → ∃ σ, (val k G (extend h σ)).val = x
  small_act : ∀ {a} (h : I.κ < a) σ, act (extend h σ) = extend (lt_trans I.moves (I.strict h)) σ
  small_val : ∀ {a b δ} (h : I.κ < a) (k : I.κ < b) (l : a < δ) (m : b < δ)
    (G : (I.Q δ).Generic) σ, (val l G (extend h σ)).val = (val m G (extend k σ)).val
  separates_lift : ∀ {a δ} (u : a < δ) (v : I.j a < δ) (G : (I.Q δ).Generic)
    (f : (world G).V → (world G).V), (∀ x, ¬(world G).rank a x → f x = x) →
    (∀ τ, f (val u G τ).val = (val v G (act τ)).val) →
    Restriction.BoundedSeparation (world G).mem f

/-- The identity outside the source makes a partial embedding a unary
operation on the ambient structure. Its elementary behavior is required
only on V_a, with target V_{j(a)}. -/
structure RankEmbedding (I : Iteration S) (R : Ranks S) (a : S) where
  map : R.V → R.V
  outside : ∀ x, ¬R.rank a x → map x = x
  into : ∀ x, R.rank a x → R.rank (I.j a) (map x)
  bounded : Restriction.BoundedSeparation R.mem map
  elementary : ∀ {r} (p : HF.Formula r) (ρ : Fin r → R.V), (∀ i, R.rank a (ρ i)) →
    (Eval Eq R.mem (R.rank a) p ρ ↔ Eval Eq R.mem (R.rank (I.j a)) p (map ∘ ρ))
  level : ∀ {s}, s < a → map (R.level s) = R.level (I.j s)
  fixed : ∀ x, R.rank I.κ x → map x = x

namespace RankForcing
variable (F : RankForcing I) {a δ : S}
  (h : a < I.j a) (k : I.j a < δ) (G : (I.Q δ).Generic)
  (carry : I.Carries h (I.restrict k G))

include carry in
private theorem forward {r} (p : HF.Formula r) (τ : Fin r → F.Name a)
    (source : Eval Eq (F.world G).mem ((F.world G).rank a) p
      (Subtype.val ∘ F.val (lt_trans h k) G ∘ τ)) :
    Eval Eq (F.world G).mem ((F.world G).rank (I.j a)) p
      (Subtype.val ∘ F.val k G ∘ F.act ∘ τ) := by
  obtain ⟨q, hq, hp⟩ := (F.truth _ G p τ).mp source
  rw [← I.restrict_comp h k G] at hq
  exact (F.truth k G p (F.act ∘ τ)).mpr ⟨I.act q, carry q hq, F.transfer q p τ hp⟩

include carry in
theorem transfer_truth {r} (p : HF.Formula r) (τ : Fin r → F.Name a) :
    Eval Eq (F.world G).mem ((F.world G).rank a) p (Subtype.val ∘ F.val (lt_trans h k) G ∘ τ) ↔
    Eval Eq (F.world G).mem ((F.world G).rank (I.j a)) p
      (Subtype.val ∘ F.val k G ∘ F.act ∘ τ) :=
  ⟨F.forward h k G carry p τ, fun hp => Classical.byContradiction fun hn =>
    F.forward h k G carry (.imp p .bot) τ hn hp⟩

include carry in
theorem lift (lo : I.κ < a) :
    Nonempty (RankEmbedding I (F.world G) a) := by
  classical
  let R := F.world G
  let hk := lt_trans h k
  let src := F.val hk G
  let dst := F.val k G ∘ F.act (a := a)
  let rep (x : R.At a) := Classical.choose (F.cover hk G x)
  have sectionVal (x : R.At a) : src (rep x) = x := Classical.choose_spec (F.cover hk G x)
  let e := dst ∘ rep
  have desc : e ∘ src = dst := by
    funext σ
    let pair (i : Fin 2) := if i = 0 then rep (src σ) else σ
    apply Subtype.ext
    exact F.forward h k G carry (.eq 0 1) pair (by
      exact congrArg Subtype.val (sectionVal (src σ)))
  let J (x : R.V) := if hx : R.rank a x then (e ⟨x, hx⟩).val else x
  have applyMap (x : R.At a) : J x.val = (e x).val := dif_pos x.property
  have onName (σ : F.Name a) : J (src σ).val = (dst σ).val :=
    (applyMap (src σ)).trans (congrArg Subtype.val (congrFun desc σ))
  have into (x : R.V) (hx : R.rank a x) : R.rank (I.j a) (J x) := by
    rw [show J x = _ from applyMap ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have outside (x : R.V) (hx : ¬ R.rank a x) : J x = x := dif_neg hx
  refine ⟨⟨J, outside, into, F.separates_lift hk k G J outside onName, ?_, ?_, ?_⟩⟩
  · intro r p ρ inside
    let τ (i : Fin r) := rep ⟨ρ i, inside i⟩
    have source : Subtype.val ∘ src ∘ τ = ρ :=
      funext fun i => congrArg Subtype.val (sectionVal ⟨ρ i, inside i⟩)
    have target : Subtype.val ∘ dst ∘ τ = J ∘ ρ := by
      funext i
      exact (onName (τ i)).symm.trans (congrArg J (congrFun source i))
    rw [← target, ← source]
    exact F.transfer_truth h k G carry p τ
  · intro s hs
    have eq := onName (F.levelName hs)
    change J (F.val hk G (F.levelName hs)).val = (F.val k G (F.act (F.levelName hs))).val at eq
    rwa [F.level_act, F.level_val, F.level_val] at eq
  · intro x hx
    obtain ⟨σ, hσ⟩ := F.small_cover lo hk G x hx
    have eq := onName (F.extend lo σ)
    change J (F.val hk G (F.extend lo σ)).val = (F.val k G (F.act (F.extend lo σ))).val at eq
    rwa [F.small_act, ← F.small_val lo _ hk k G, hσ] at eq

end RankForcing

namespace Iteration
variable (I : Iteration S)

theorem critical_mono : StrictMono (fun n : ℕ => I.j^[n] I.κ) := by
  have step (n : ℕ) : I.j^[n] I.κ < I.j^[n+1] I.κ := by
    rw [Function.iterate_succ_apply]
    exact I.strict.iterate n I.moves
  intro i k h
  induction h with
  | refl => exact step i
  | @step n _ ih => exact lt_trans ih (step n)

theorem partialEmbedding (F : RankForcing I) (n : ℕ) :
    ∃ L : I.LiftedStage n,
      Nonempty (RankEmbedding I (F.world L.generic) L.a) := by
  obtain ⟨L⟩ := I.arbitrarilyHigh n
  have lo : I.κ < L.a := lt_of_le_of_lt (I.critical_mono.monotone (Nat.zero_le n)) L.high
  exact ⟨L, F.lift L.moves L.later L.generic L.carries lo⟩

end Iteration
end WA0Beeper.Choice
