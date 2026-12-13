import WA0Beeper.Embeddings.Critical

/-!
# Transport of restricted graphs

For each ordinal α, applying a to the graph of b on V_α yields a
function on V_{a(α)}. These functions agree on overlaps, so their
union is a map on the whole model.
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

private def Full (m : V → V → Prop) (g d : V) :=
  Functional m g ∧ (∀ x, m x d ↔ ∃ y, Entry m g x y) ∧
    ∀ w, m w g → ∃ x y, Ordered m x y w

private def fullF : HF.Formula 2 :=
  let p : HF.Formula 3 := ex (VonNeumannArithmetic.entry 2 1 0)
  andF (functional 0) (andF
    (.all (andF (.imp (.mem 0 2) p) (.imp p (.mem 0 2))))
    (.all (.imp (.mem 0 1) (ex (ex (ordered 1 0 2))))))

private theorem full_spec (g d : V) : Holds m fullF (two g d) ↔ Full m g d := by
  simp only [fullF,eval_and,eval_all,eval_imp,eval_mem,eval_ex,eval_entry,eval_functional,eval_ordered]
  exact ⟨fun e => ⟨e.1,fun x => ⟨(e.2.1 x).1,(e.2.1 x).2⟩,e.2.2⟩,
    fun e => ⟨e.1,fun x => ⟨(e.2.1 x).mp,(e.2.1 x).mpr⟩,e.2.2⟩⟩

theorem functional_graph (α : Ordinal h H) : Functional m (a.graph α) := by
  intro x y z u v
  exact (((a.spec α).lookup ..).mp u).2.symm.trans (((a.spec α).lookup ..).mp v).2

private theorem full (α : Ordinal h H) : Full m (a.fn (b.graph α)) (a.act α).level := by
  have base : Full m (b.graph α) α.level := by
    refine ⟨b.functional_graph _,fun x => ?_,fun w hw => ?_⟩
    · exact ⟨fun hx => ⟨_,((b.spec α).lookup ..).mpr ⟨hx,rfl⟩⟩,
        fun ⟨_,e⟩ => (((b.spec α).lookup ..).mp e).1⟩
    · obtain ⟨x,_,p⟩ := (b.spec α).clean w hw
      exact ⟨x,_,p⟩
  have e := (a.elem fullF _).mp ((full_spec ..).mpr base)
  rw [a.level]
  have eq : a.fn ∘ two (b.graph α) α.level =
      two (a.fn (b.graph α)) (a.fn α.level) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [eq] at e
  exact (full_spec ..).mp e

private theorem coherent {α β : Ordinal h H} (le : α ≤ β) (x y : V)
    (e : Entry m (a.fn (b.graph α)) x y) : Entry m (a.fn (b.graph β)) x y := by
  let p : HF.Formula 2 := .all (.all (.imp (VonNeumannArithmetic.entry 2 1 0)
    (VonNeumannArithmetic.entry 3 1 0)))
  have spec (g k : V) : Holds m p (two g k) ↔ ∀ x y, Entry m g x y → Entry m k x y := by
    simp only [p,eval_all,eval_imp,eval_entry]
    rfl
  have inc : ∀ x y, Entry m (b.graph α) x y → Entry m (b.graph β) x y := by
    intro u v gu
    obtain ⟨low,rfl⟩ := ((b.spec α).lookup ..).mp gu
    exact ((b.spec β).lookup ..).mpr ⟨Ordinal.mono le low,rfl⟩
  have moved := (a.elem p _).mp ((spec _ _).mpr inc)
  have eq : a.fn ∘ two (b.graph α) (b.graph β) =
      two (a.fn (b.graph α)) (a.fn (b.graph β)) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [eq] at moved
  exact (spec ..).mp moved x y e

theorem covers (x : V) : ∃ α : Ordinal h H, m x (a.act α).level := by
  obtain ⟨α,hx⟩ := Ordinal.above h H x
  exact ⟨α,Ordinal.mono (a.inflationary α) hx⟩

private theorem total (x : V) : ∃ y, ∃ α, Entry m (a.fn (b.graph α)) x y := by
  obtain ⟨α,hx⟩ := a.covers x
  obtain ⟨y,hy⟩ := ((a.full b α).2.1 x).mp hx
  exact ⟨y,α,hy⟩

def product (x : V) : V := (a.total b x).choose

theorem lookup (α : Ordinal h H) (x y : V) :
    Entry m (a.fn (b.graph α)) x y ↔ m x (a.act α).level ∧ a.product b x = y := by
  have unique (z : V) (e : Entry m (a.fn (b.graph α)) x z) : a.product b x = z := by
    obtain ⟨β,hβ⟩ := (a.total b x).choose_spec
    exact (a.full b (max α β)).1 _ _ _ (a.coherent b (le_max_right ..) _ _ hβ)
      (a.coherent b (le_max_left ..) _ _ e)
  constructor
  · exact fun e => ⟨((a.full b α).2.1 x).mpr ⟨y,e⟩,unique _ e⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨z,e⟩ := ((a.full b α).2.1 x).mp hx
    rwa [unique _ e]

theorem image_graph (α : Ordinal h H) :
    Graph m (a.product b) (a.act α).level (a.fn (b.graph α)) := by
  refine ⟨a.lookup b α,fun w hw => ?_⟩
  obtain ⟨x,y,ord⟩ := (a.full b α).2.2 w hw
  obtain ⟨low,rfl⟩ := (a.lookup b α x y).mp ⟨w,ord,hw⟩
  exact ⟨x,low,ord⟩

theorem map_entry (g x y : V) : Entry m g x y → Entry m (a.fn g) (a.fn x) (a.fn y) := by
  let p : HF.Formula 3 := VonNeumannArithmetic.entry 0 1 2
  have e := (a.elem p (three g x y)).mp
  rw [show a.fn ∘ three g x y = three (a.fn g) (a.fn x) (a.fn y) from
    funext fun i => Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) i] at e
  simp only [p,eval_entry] at e
  exact e

theorem commutes (x : V) : a.product b (a.fn x) = a.fn (b.fn x) := by
  obtain ⟨α,hx⟩ := Ordinal.above h H x
  exact ((a.lookup b α ..).mp (a.map_entry _ _ _ (((b.spec α).lookup ..).mpr ⟨hx,rfl⟩))).2

end Map
end WA0Beeper.DoughertyJech.Embeddings
