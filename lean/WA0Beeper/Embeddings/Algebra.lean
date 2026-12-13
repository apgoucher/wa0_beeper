import WA0Beeper.Embeddings.Graph
import WA0Beeper.Embeddings.Tuples
import WA0Beeper.DoughertyJechRealization

/-!
# The embedding algebra of a WA₀ model

Application is defined by taking the coherent union of image graphs.
To prove elementarity, choose a rank containing the whole finite tuple
and transfer preservation of the formula by the graph on that rank.
-/

noncomputable section
namespace WA0Beeper.DoughertyJech.Embeddings
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open WA0Beeper.Theory (omegaOfZF)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m}

namespace Map
variable (a b : Map h H)

private theorem bound {n} (ρ : Fin n → V) : ∃ α : Ordinal h H, ∀ i, m (ρ i) α.level := by
  induction n with
  | zero =>
    obtain ⟨α,_⟩ := Ordinal.above h H h.moves.choose
    exact ⟨α,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨α,hα⟩ := Ordinal.above h H (ρ 0)
    obtain ⟨β,hβ⟩ := ih (ρ ∘ Fin.succ)
    exact ⟨max α β,fun i => Fin.cases (Ordinal.mono (le_max_left ..) hα)
      (fun k => Ordinal.mono (le_max_right ..) (hβ k)) i⟩

theorem product_elem {n} (φ : HF.Formula n) (ρ : Fin n → V) :
    Holds m φ ρ ↔ Holds m φ (a.product b ∘ ρ) := by
  obtain ⟨α,bound⟩ := bound (h := h) (H := H) ρ
  refine a.transfer_entries (b.graph α) φ ?_ ρ (a.product b ∘ ρ)
    (fun i => (a.lookup b α ..).mpr ⟨Ordinal.mono (a.inflationary _) (bound i),rfl⟩)
  intro σ τ e
  have eq : b.fn ∘ σ = τ := funext fun i => (((b.spec α).lookup ..).mp (e i)).2
  rw [← eq]
  exact b.elem φ σ

theorem product_restrict (α : Ordinal h H) :
    ∃ g, Graph m (a.product b) α.level g := by
  let q : HF.Formula 2 := ex (ex (andF (.mem 1 3) (ordered 1 0 2)))
  obtain ⟨g,hg⟩ := h.separation q (fun _ => α.level) (a.fn (b.graph α))
  have spec (w : V) : m w g ↔ m w (a.fn (b.graph α)) ∧ ∃ x y, m x α.level ∧ Ordered m x y w := by
    apply (hg w).trans
    apply and_congr Iff.rfl
    change Holds m q (two w α.level) ↔ _
    simp only [q,eval_ex,eval_and,eval_mem,eval_ordered]
    rfl
  refine ⟨g,fun x y => ?_,fun w hw => ?_⟩
  · constructor
    · rintro ⟨w,p,hw⟩
      obtain ⟨inside,u,v,low,t⟩ := (spec _).mp hw
      obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective p t
      exact ⟨low,((a.lookup b α ..).mp ⟨w,p,inside⟩).2⟩
    · rintro ⟨low,rfl⟩
      obtain ⟨w,p,hw⟩ := (a.lookup b α ..).mpr ⟨Ordinal.mono (a.inflationary _) low,rfl⟩
      exact ⟨w,p,(spec w).mpr ⟨hw,_,_,low,p⟩⟩
  · obtain ⟨inside,x,y,low,p⟩ := (spec _).mp hw
    obtain ⟨_,rfl⟩ := (a.lookup b α ..).mp ⟨w,p,inside⟩
    exact ⟨x,low,p⟩

theorem injective : Function.Injective a.fn := by
  intro x y
  simpa [CutoffReflection.Eval] using
    (a.elem (.eq 0 1) (fun k : Fin 2 => if k = 0 then x else y)).mpr

def op : Map h H where
  fn := a.product b
  elem := a.product_elem b
  restrict := a.product_restrict b
  moves := by
    obtain ⟨x,hx⟩ := b.moves
    exact ⟨a.fn x,by rw [a.commutes]; exact fun e => hx (a.injective e)⟩

theorem image (α : Ordinal h H) :
    a.fn (b.graph α) = (a.op b).graph (a.act α) :=
  Graph.unique h (a.image_graph b α) ((a.op b).spec _)

theorem preserves (g : V) : Functional m g → Functional m (a.fn g) := by
  let p : HF.Formula 1 := functional 0
  have e := (a.elem p (fun _ => g)).mp
  simp only [p,eval_functional] at e
  exact e

theorem identity (g : V)
    (id : ∀ x y, Functional m g ∧ Entry m g x y → x = y) :
    ∀ x y, Functional m (a.fn g) ∧ Entry m (a.fn g) x y → x = y := by
  let p : HF.Formula 1 := .all (.all
    (.imp (andF (functional 2) (VonNeumannArithmetic.entry 2 1 0)) (.eq 1 0)))
  have e := (a.elem p (fun _ => g)).mp
  simp only [p,eval_all,eval_imp,eval_and,eval_functional,eval_entry,eval_eq] at e
  exact e id

end Map

def algebra (h : SatisfiesZFWA0 m j) (H : Hierarchy m) :
    RankEmbeddings (Map h H) (Ordinal h H) V where
  inLevel δ x := m x δ.level
  covers x := by
    obtain ⟨δ,hx⟩ := Ordinal.above h H x
    exact ⟨δ,fun _ le => Ordinal.mono le hx⟩
  name := Ordinal.val
  injective := fun _ _ e => Ordinal.ext e
  name_mem := Ordinal.name
  applies g x y := Functional m g ∧ Entry m g x y
  map := Map.fn
  ext := fun _ _ => Map.ext
  act := Map.act
  ordinal := fun _ _ => rfl
  inflationary := Map.inflationary
  strict := Map.strict
  cr := Map.cr
  fixes := Map.fixes
  moves := Map.moves_cr
  map_application := fun a g x y e => ⟨a.preserves g e.1,a.map_entry g x y e.2⟩
  map_identity := Map.identity
  graph := Map.graph
  restriction := fun a δ x y =>
    (and_iff_right (a.functional_graph δ)).trans ((a.spec δ).lookup x y)
  op := Map.op
  image := Map.image

theorem realization (h : SatisfiesZFWA0 m j) (H : Hierarchy m) :
    (algebra h H).Realization m H where
  names x := ⟨fun e => ⟨⟨x,e⟩,rfl⟩,fun ⟨α,eq⟩ => eq.symm ▸ α.fixed⟩
  level := fun _ _ => Iff.rfl
  application := fun _ _ _ => Iff.rfl
  functional := Map.functional_graph
  elementary := fun a _ p ρ => (a.elem p ρ).mp

end WA0Beeper.DoughertyJech.Embeddings
