import WA0Beeper.DoughertyJechPower
import Mathlib.Data.Set.Basic

/-!
# Coding comparisons for the Steel descent argument

We follow Dougherty's proof of the Steel theorem, as presented by
Dehornoy in *Braids and Self-Distributivity*, §I.1.5. An ordinal α is
represented by (f,x) below γ when j(f)(x) = α. A chart assigns labels
to these pairs respecting the order of the represented ordinals.
The formula for a chart lets a partial embedding transfer it to a new
graph in the descent argument.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.RankEmbeddings

variable {E O V : Type*} [LinearOrder O] (F : RankEmbeddings E O V)

/-- A value obtained from a restricted graph r by reading r(f)(x). -/
def Observe (r f x : V) (α : O) : Prop :=
  ∃ y, F.applies r f y ∧ F.applies y x (F.name α)

/-- The ordinals γ-representable by an embedding a. -/
def represented (γ : O) (a : E) : Set O :=
  {α | ∃ f x, F.inLevel γ f ∧ F.inLevel γ x ∧ F.applies (F.map a f) x (F.name α)}

theorem observe_graph (a : E) (δ : O) (f x : V) (α : O) :
    F.Observe (F.graph a δ) f x α ↔
      F.inLevel δ f ∧ F.applies (F.map a f) x (F.name α) := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨low,rfl⟩ := (F.restriction ..).mp hy
    exact ⟨low,h⟩
  · rintro ⟨low,h⟩
    exact ⟨_,(F.restriction ..).mpr ⟨low,rfl⟩,h⟩

/-- A code for a comparison of ordinals read from a graph r. For each
pair (f,x) at level δ the code assigns an ordinal below β, and a strict
inequality between two observations implies one between their labels. -/
def Chart (pair : V → V → V) (r : V) (δ β : O) (c : V) : Prop :=
  ∀ f x α, F.inLevel δ f → F.inLevel δ x → F.Observe r f x α →
    ∃ ξ, ξ < β ∧ F.applies c (pair f x) (F.name ξ) ∧
      ∀ g y α' ξ', F.inLevel δ g → F.inLevel δ y → F.Observe r g y α' →
        F.applies c (pair g y) (F.name ξ') → α < α' → ξ < ξ'

/-- Two-sorted first-order fragment for the elementarity calculation.
The number arguments are variable names. The atomic relations ask about
membership in a rank level, ordinal comparison and graph application. -/
inductive RankFormula where
  | low (x δ : Nat)
  | less (α β : Nat)
  | app (g x y : Nat)
  | appOrd (g x α : Nat)
  | ordPair (g α β : Nat)
  | appPair (g x y α : Nat)
  | conj (p q : RankFormula)
  | imp (p q : RankFormula)
  | allV (x : Nat) (p : RankFormula)
  | allO (α : Nat) (p : RankFormula)
  | exV (x : Nat) (p : RankFormula)
  | exO (α : Nat) (p : RankFormula)

def holds (pair : V → V → V) : RankFormula → (Nat → V) → (Nat → O) → Prop
  | .low x δ, v, o => F.inLevel (o δ) (v x)
  | .less α β, _, o => o α < o β
  | .app g x y, v, _ => F.applies (v g) (v x) (v y)
  | .appOrd g x α, v, o => F.applies (v g) (v x) (F.name (o α))
  | .ordPair g α β, v, o => F.applies (v g) (F.name (o α)) (F.name (o β))
  | .appPair g x y α, v, o => F.applies (v g) (pair (v x) (v y)) (F.name (o α))
  | .conj p q, v, o => holds pair p v o ∧ holds pair q v o
  | .imp p q, v, o => holds pair p v o → holds pair q v o
  | .allV x p, v, o => ∀ z, holds pair p (Function.update v x z) o
  | .allO α p, v, o => ∀ δ, holds pair p v (Function.update o α δ)
  | .exV x p, v, o => ∃ z, holds pair p (Function.update v x z) o
  | .exO α p, v, o => ∃ δ, holds pair p v (Function.update o α δ)

def Elementary (pair : V → V → V) : Prop :=
  ∀ a φ v o, F.holds pair φ v o → F.holds pair φ (F.map a ∘ v) (F.act a ∘ o)

namespace RankFormula

def observe (f x α : Nat) : RankFormula :=
  .exV 6 (.conj (.app 0 f 6) (.appOrd 6 x α))

/-- The free object variables are the restricted graph (0) and its
comparison code (3). The two free ordinal variables are δ (0) and β (1). -/
def chart : RankFormula :=
  .allV 1 <| .allV 2 <| .allO 2 <|
    .imp (.low 1 0) <| .imp (.low 2 0) <| .imp (observe 1 2 2) <|
      .exO 3 <| .conj (.less 3 1) <| .conj (.appPair 3 1 2 3) <|
        .allV 4 <| .allV 5 <| .allO 4 <| .allO 5 <|
          .imp (.low 4 0) <| .imp (.low 5 0) <| .imp (observe 4 5 4) <|
            .imp (.appPair 3 4 5 5) <| .imp (.less 2 4) (.less 3 5)

theorem chart_spec (pair : V → V → V) (v : Nat → V) (o : Nat → O) :
    F.holds pair chart v o ↔ F.Chart pair (v 0) (o 0) (o 1) (v 3) := by
  simp [chart, observe, holds, Chart, Observe, Function.update]

end RankFormula

/-- At level γ we use closure under pairing and singleton functions,
together with a distinguished fixed point of all the embeddings. -/
structure LevelStructure (γ : O) where
  pair : V → V → V
  elementary : F.Elementary pair
  functional : ∀ f x y z, F.applies f x y → F.applies f x z → y = z
  levels : ∀ {δ ε x}, δ ≤ ε → F.inLevel δ x → F.inLevel ε x
  paired : ∀ f x, F.inLevel γ f → F.inLevel γ x → F.inLevel γ (pair f x)
  point : V
  low : F.inLevel γ point
  fixed : ∀ a, F.map a point = point
  singleton : ∀ β < γ, ∃ f, F.inLevel γ f ∧ F.applies f point (F.name β)

end WA0Beeper.DoughertyJech.RankEmbeddings
