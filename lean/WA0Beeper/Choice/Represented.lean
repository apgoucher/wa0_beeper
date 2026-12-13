import WA0Beeper.Choice.Forcing
import WA0Beeper.Choice.Listing
import WA0Beeper.Choice.GraphSeparation

/-!
# From set-coded stages to the lifting theorem

The remaining data consist of the iteration, its realization by ground
preorders with projections, and increasing ground sets of names. The
rank at s is defined by evaluating the s-names. We prove the truth lemma
for these ranks inside every later extension and the bounded Separation
scheme for lifts. No closure principle for arbitrary external maps, or
isomorphism to an unspecified generic extension, is needed.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel CutoffReflection Extension WholenessProof

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {S : Type} [Preorder S]

/-- The condition codes identify the abstract iteration with set
preorders in the ground. Restriction of a generic is intersection
with the earlier forcing. In the name sets, only early condition tags
are allowed. At the critical stage the individual names are fixed by j. -/
structure Represented (h : SatisfiesZFWA0 m j) (I : Iteration S) where
  P : S → Order m
  projection : ∀ {a b}, a < b → Projection (P a) (P b)
  code : ∀ {a}, (I.Q a).Cond ≃ {p // (P a).Valid p}
  filter : ∀ {a}, (I.Q a).Generic → (P a).Generic
  realizes : ∀ {a} (G : (I.Q a).Generic) p, G.holds p ↔ (filter G).holds (code p).val
  restriction : ∀ {a b} (u : a < b) (G : (I.Q b).Generic) p,
    (I.restrict u G).holds p ↔ (filter G).holds (code p).val
  act : ∀ {a} (p : (I.Q a).Cond), (code (I.act p)).val = j (code p).val
  carrier : ∀ a, j (P a).carrier = (P (I.j a)).carrier
  relation : ∀ a, j (P a).relation = (P (I.j a)).relation
  names : S → V
  early : ∀ {a b}, a < b → Early (P a) (P b) (names a)
  increasing : ∀ {a b}, a < b → ∀ {x}, m x (names a) → m x (names b)
  level : ∀ {a b}, a < b → m (Listing.name h (names a)) (names b)
  shift : ∀ a, j (names a) = names (I.j a)
  fixed : ∀ x, m x (names I.κ) → j x = x

namespace Represented
variable {h : SatisfiesZFWA0 m j} {I : Iteration S} (B : Represented h I)

def world {δ} (G : (I.Q δ).Generic) : Ranks S where
  V := Obj h (B.filter G)
  mem := mem h (B.filter G)
  level a := val h (B.filter G) (Listing.name h (B.names a))

abbrev Name (a : S) := {x // m x (B.names a)}

def applyName {a} (x : B.Name a) : B.Name (I.j a) := by
  refine ⟨j x.val,?_⟩
  rw [← B.shift]
  have step := h.elementary (n := 2) (.mem 0 1) (SetArithmetic.two x.val (B.names a))
  exact step.mp x.property

def interpret {a δ} (_ : a < δ) (G : (I.Q δ).Generic) (x : B.Name a) :
    (B.world G).At a :=
  ⟨val h (B.filter G) x.val,
    (Listing.value h (B.filter G) (B.names a) _).mpr ⟨x.val,x.property,rfl⟩⟩

theorem truth {a δ} (u : a < δ) (G : (I.Q δ).Generic) {r} (φ : HF.Formula r)
    (τ : Fin r → B.Name a) :
    Eval Eq (B.world G).mem ((B.world G).rank a) φ (Subtype.val ∘ B.interpret u G ∘ τ) ↔
      ∃ p, (I.restrict u G).holds p ∧ atomic.Within (B.P a) (Listing.name h (B.names a)) φ
        (Subtype.val ∘ τ) (B.code p).val := by
  obtain ⟨_,early,ht,inc⟩ := Listing.adjoin h (B.early u)
  have k := (B.projection u).within_truth h (B.filter G) early ht φ (Subtype.val ∘ τ)
    (fun i => inc _ (τ i).property)
  apply k.trans
  constructor
  · rintro ⟨p,hp,f⟩
    have v := ((B.projection u).project h (B.filter G)).valid hp
    obtain ⟨q,hq⟩ := (B.code (a := a)).surjective ⟨p,v⟩
    have e : (B.code q).val = p := congrArg Subtype.val hq
    refine ⟨q,(B.restriction u G q).mpr ?_,?_⟩
    · rw [e]
      exact ((B.projection u).project_iff h (B.filter G) v).mp hp
    · rwa [e]
  · rintro ⟨p,hp,f⟩
    exact ⟨_,((B.projection u).project_iff h (B.filter G) (B.code p).property).mpr
      ((B.restriction u G p).mp hp),f⟩

theorem transfer {a r} (q : (I.Q a).Cond) (p : HF.Formula r) (τ : Fin r → B.Name a) :
    atomic.Within (B.P a) (Listing.name h (B.names a)) p (Subtype.val ∘ τ) (B.code q).val ↔
    atomic.Within (B.P (I.j a)) (Listing.name h (B.names (I.j a))) p
      (Subtype.val ∘ B.applyName ∘ τ) (B.code (I.act q)).val := by
  have e := atomic.within_transfer (B.P a) (B.P (I.j a)) h (B.carrier _) (B.relation _)
    (Listing.name h (B.names a)) p (Subtype.val ∘ τ) (B.code q).val
  rw [Listing.shift h (B.names a),B.shift a,← B.act q] at e
  exact e

theorem cover {a δ} (u : a < δ) (G : (I.Q δ).Generic) :
    Function.Surjective (B.interpret u G) := by
  intro x
  obtain ⟨y,hy,e⟩ := (Listing.value h (B.filter G) (B.names a) x.val).mp x.property
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩

def levelName {s a} (u : s < a) : B.Name a := ⟨_,B.level u⟩

theorem level_act {s a} (u : s < a) : B.applyName (B.levelName u) = B.levelName (I.strict u) :=
  Subtype.ext ((Listing.shift h (B.names s)).trans (congrArg (Listing.name h) (B.shift s)))

theorem level_val {s a δ} (u : s < a) (v : a < δ) (G : (I.Q δ).Generic) :
    (B.interpret v G (B.levelName u)).val = (B.world G).level s := rfl

def extend {a} (u : I.κ < a) (σ : B.Name I.κ) : B.Name a := ⟨_,B.increasing u σ.property⟩

theorem small_cover {a δ} (u : I.κ < a) (k : a < δ) (G : (I.Q δ).Generic)
    (x : (B.world G).V) (hx : (B.world G).rank I.κ x) :
    ∃ σ, (B.interpret k G (B.extend u σ)).val = x := by
  obtain ⟨y,hy,e⟩ := (Listing.value h (B.filter G) (B.names I.κ) x).mp hx
  exact ⟨⟨y,hy⟩,e⟩

theorem small_act {a} (u : I.κ < a) σ :
    B.applyName (B.extend u σ) = B.extend (lt_trans I.moves (I.strict u)) σ :=
  Subtype.ext (B.fixed _ σ.property)

theorem small_val {a b δ} (u : I.κ < a) (v : I.κ < b) (l : a < δ) (k : b < δ)
    (G : (I.Q δ).Generic) σ :
    (B.interpret l G (B.extend u σ)).val = (B.interpret k G (B.extend v σ)).val := rfl

theorem separates_lift {a δ} (u : a < δ) (v : I.j a < δ) (G : (I.Q δ).Generic)
    (f : (B.world G).V → (B.world G).V) (outside : ∀ x, ¬(B.world G).rank a x → f x = x)
    (action : ∀ τ, f (B.interpret u G τ).val = (B.interpret v G (B.applyName τ)).val) :
    Restriction.BoundedSeparation (B.world G).mem f :=
  bounded_of_names h (B.filter G) (B.names a) ((B.world G).level a) f
    (fun x => (Listing.value h (B.filter G) (B.names a) x).mp)
    outside (fun x hx => action ⟨x,hx⟩)

/-- The relation on names need only be functional after evaluation.
The graph in the extension is obtained without an internal section of
the evaluation map. -/
def forcing : RankForcing I where
  world := B.world
  Name := B.Name
  act := B.applyName
  val := B.interpret
  cover := B.cover
  forces := fun {a _} q p τ => atomic.Within (B.P a) (Listing.name h (B.names a)) p
    (Subtype.val ∘ τ) (B.code q).val
  truth := B.truth
  transfer := fun q p τ => (B.transfer q p τ).mp
  levelName := B.levelName
  level_act := B.level_act
  level_val := B.level_val
  SmallName := B.Name I.κ
  extend := B.extend
  small_cover := B.small_cover
  small_act := B.small_act
  small_val := B.small_val
  separates_lift := B.separates_lift

def data (laws : RankAxioms B.forcing)
    (ac : ∀ {δ}, I.κ < δ → ∀ G : (I.Q δ).Generic,
      (B.world G).Reflects I I.κ δ → SatisfiesChoice ((B.world G).inner I.κ)) :
    ForcingData h where
  S := S
  order := inferInstance
  iteration := I
  forcing := B.forcing
  laws := laws
  ac := ac
  extension := fun {δ} _ G => ⟨B.P δ,B.filter G,Equiv.refl _,fun _ _ => Iff.rfl⟩

end Represented
end WA0Beeper.Choice.SetForcing
