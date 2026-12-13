import WA0Beeper.Choice.LimitStage
import WA0Beeper.Choice.TermRows

/-!
# Restricting term conditions to a rank

The restriction of a condition p at σ is p ∩ Vσ. Define it in the pure
language and form its graph on any ground set. Restriction commutes both
with the embedding and with taking unions of two conditions.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds two three)
variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
open Cumulative (ofModel)

def cut (p σ : V) : V :=
  (h.separation (n := 1) (.mem 0 1) (fun _ => (ofModel h).level σ) p).choose

theorem cut_spec (p σ w : V) : m w (cut h p σ) ↔ m w p ∧ m w ((ofModel h).level σ) :=
  (h.separation (n := 1) (.mem 0 1) (fun _ => (ofModel h).level σ) p).choose_spec w

def cutF {n} (p σ d : Fin n) : HF.Formula n :=
  let a : HF.Formula (n+2) := .mem 0 d.succ.succ
  let b := andF (.mem 0 p.succ.succ) (.mem 0 1)
  ex (andF (Cumulative.Syntax.graph (structuralRecursion h (Cumulative.powerOp h)) σ.succ 0)
    (.all (andF (.imp a b) (.imp b a))))

include h in
private theorem ext {a b : V} (e : ∀ w, m w a ↔ m w b) : a = b :=
  (PureZFCore.sentence_spec ..).mp (h.core .extensionality)
    a trivial b trivial fun w _ => e w

theorem eval_cut {n} (p σ d : Fin n) (ξ : Fin n → V) :
    Holds m (cutF h p σ d) ξ ↔ ξ d = cut h (ξ p) (ξ σ) := by
  simp only [cutF,eval_ex,eval_and,Cumulative.Syntax.graph_spec,eval_all,eval_imp,
    eval_mem,Fin.cases_zero,Fin.cases_succ,exists_eq_left]
  constructor
  · intro spec
    apply ext h
    intro w
    exact Iff.trans ⟨(spec w).1,(spec w).2⟩ (cut_spec ..).symm
  · intro eq w
    rw [eq]
    exact ⟨(cut_spec ..).mp,(cut_spec ..).mpr⟩

theorem cut_shift (p σ : V) : j (cut h p σ) = cut h (j p) (j σ) :=
  (eval_cut h 0 1 2 (j ∘ three p σ (cut h p σ))).mp
    ((h.elementary _ _).mp ((eval_cut h 0 1 2 (three p σ (cut h p σ))).mpr rfl))

theorem cut_low {p σ : V} (_reg : WA0Beeper.Choice.Regular (ofModel h) σ) (hp : m p ((ofModel h).level σ)) : cut h p σ = p := by
  apply ext h
  intro w
  exact (cut_spec ..).trans ⟨And.left,fun hw =>
    ⟨hw,(ofModel h).down hp hw⟩⟩

theorem cut_cut {σ τ : V} (_reg : WA0Beeper.Choice.Regular (ofModel h) σ) (_reg' : WA0Beeper.Choice.Regular (ofModel h) τ) (lt : m σ τ) (p : V) :
    cut h (cut h p τ) σ = cut h p σ := by
  apply ext h
  intro w
  rw [cut_spec h,cut_spec h,cut_spec h]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e =>
    ⟨⟨e.1,(ofModel h).level_mono lt e.2⟩,e.2⟩⟩

def UnionOf (m : V → V → Prop) (p q u : V) : Prop := ∀ w, m w u ↔ m w p ∨ m w q

def unionF {n} (p q u : Fin n) : HF.Formula n :=
  let a : HF.Formula (n+1) := .mem 0 u.succ
  let b := orF (.mem 0 p.succ) (.mem 0 q.succ)
  .all (andF (.imp a b) (.imp b a))

theorem eval_union (m : V → V → Prop) {n} (p q u : Fin n) (ξ : Fin n → V) :
    Holds m (unionF p q u) ξ ↔ UnionOf m (ξ p) (ξ q) (ξ u) := by
  simp only [unionF,eval_all,eval_and,eval_imp,eval_or,eval_mem,Fin.cases_zero,Fin.cases_succ]
  exact ⟨fun e w => ⟨(e w).1,(e w).2⟩,fun e w => ⟨(e w).mp,(e w).mpr⟩⟩

include h in
private theorem join_exists (p q : V) : ∃ u, UnionOf m p q u := by
  obtain ⟨b,hb⟩ := Omega.doubleton h p q
  obtain ⟨u,_,hu⟩ := (PureZFCore.sentence_spec ..).mp (h.core .union) b trivial
  refine ⟨u,fun w => (hu w trivial).trans ?_⟩
  constructor
  · rintro ⟨x,_,hx,hw⟩
    rcases (hb x).mp hx with rfl|rfl
    · exact Or.inl hw
    · exact Or.inr hw
  · rintro (hw|hw)
    · exact ⟨p,trivial,(hb p).mpr (.inl rfl),hw⟩
    · exact ⟨q,trivial,(hb q).mpr (.inr rfl),hw⟩

def joinSet (p q : V) : V := (join_exists h p q).choose

theorem join_spec (p q : V) : UnionOf m p q (joinSet h p q) := (join_exists h p q).choose_spec

theorem cut_join (p q σ : V) :
    cut h (joinSet h p q) σ = joinSet h (cut h p σ) (cut h q σ) := by
  apply ext h
  intro w
  rw [cut_spec h,join_spec h p q w,join_spec h _ _ w,cut_spec h,cut_spec h]
  exact or_and_right

/-- Restriction on any set of conditions has a graph in the ground model. -/
theorem cut_graph (σ X : V) : ∃ g, ∀ p, m p X → ∀ d, Entry m g p d ↔ d = cut h p σ := by
  let φ : HF.Formula 3 := ex (andF (cutF h 2 3 0) (ordered 2 0 1))
  have spec (w p) : Holds m φ (three w p σ) ↔ Ordered m p (cut h p σ) w := by
    simp only [φ,eval_ex,eval_and,eval_cut,eval_ordered]
    change (∃ d, d = cut h p σ ∧ Ordered m p d w) ↔ _
    rw [exists_eq_left]
  obtain ⟨b,hb⟩ := h.collection φ X (fun _ => σ) (by
    intro p _
    obtain ⟨w,o⟩ := Theory.Sets.orderedPair h p (cut h p σ)
    exact ⟨w,(spec w p).mpr o⟩)
  let ψ : HF.Formula 3 := ex (ex (andF (.mem 1 3) (andF (ordered 1 0 2) (cutF h 1 4 0))))
  obtain ⟨g,hg⟩ := h.separation ψ (two X σ) b
  have mem (w) : m w g ↔ m w b ∧
      ∃ p d, m p X ∧ Ordered m p d w ∧ d = cut h p σ := by
    apply (hg w).trans
    apply and_congr Iff.rfl
    simp only [ψ,eval_ex,eval_and,eval_mem,eval_ordered,eval_cut]
    rfl
  refine ⟨g,?_⟩
  intro p hp d
  constructor
  · rintro ⟨w,o,hw⟩
    obtain ⟨_,a,c,_,o',e⟩ := (mem w).mp hw
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact e
  · rintro rfl
    obtain ⟨w,hw,e⟩ := hb p hp
    have o := (spec w p).mp e
    exact ⟨w,o,(mem _).mpr ⟨hw,p,_,hp,o,rfl⟩⟩

end WA0Beeper.Choice.SetForcing.Term
