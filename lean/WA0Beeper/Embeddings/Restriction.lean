import WA0Beeper.Embeddings.Certificate

/-!
# Recognizing a restricted graph in the pure set language

Only ordered pairs with first coordinate in the requested domain are
retained. The original graph need not be a function, and may include
objects that are not ordered pairs.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three)
open WA0Beeper.Choice (Hierarchy)
open WA0Beeper.Theory (Omega)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {g d r U : V} {fn : V → V}

def Restricts (m : V → V → Prop) (g d r : V) : Prop :=
  (∀ x y, Entry m r x y ↔ m x d ∧ Entry m g x y) ∧
    ∀ w, m w r → ∃ x y, Ordered m x y w

def restrictF : HF.Formula 3 :=
  let rel : HF.Formula 5 := VonNeumannArithmetic.entry 4 1 0
  let test : HF.Formula 5 := andF (.mem 1 3) (VonNeumannArithmetic.entry 2 1 0)
  andF (.all (.all (andF (.imp rel test) (.imp test rel))))
    (.all (.imp (.mem 0 3) (ex (ex (ordered 1 0 2)))))

theorem restrict_spec (g d r : V) :
    Holds m restrictF (three g d r) ↔ Restricts m g d r := by
  simp only [restrictF,eval_and,eval_all,eval_imp,eval_mem,eval_ex,eval_ordered,eval_entry]
  exact ⟨fun h => ⟨fun x y => ⟨(h.1 x y).1,(h.1 x y).2⟩,h.2⟩,
    fun h => ⟨fun x y => ⟨(h.1 x y).mp,(h.1 x y).mpr⟩,h.2⟩⟩

theorem restrict_of_graph (gr : Graph m fn d r)
    (lookup : ∀ x, m x d → ∀ y, Entry m g x y ↔ fn x = y) :
    Restricts m g d r := by
  refine ⟨fun x y => (gr.lookup x y).trans ?_,fun w hw => ?_⟩
  · exact and_congr_right fun hx => (lookup x hx y).symm
  · obtain ⟨x,_,p⟩ := gr.clean w hw
    exact ⟨x,_,p⟩

theorem graph_of_restrict (res : Restricts m g d r)
    (lookup : ∀ x, m x d → ∀ y, Entry m g x y ↔ fn x = y) :
    Graph m fn d r := by
  refine ⟨fun x y => (res.1 x y).trans ?_,fun w hw => ?_⟩
  · exact and_congr_right fun hx => lookup x hx y
  · obtain ⟨x,y,p⟩ := res.2 w hw
    obtain ⟨hx,e⟩ := (res.1 x y).mp ⟨w,p,hw⟩
    exact ⟨x,hx,by rwa [(lookup x hx y).mp e]⟩

/-- Separation removes both extra inputs and objects that are not
ordered pairs. No assumption on the contents of g is needed. -/
theorem exists_restriction (h : SatisfiesZFWA0 m j) (g d : V) :
    ∃ r, Restricts m g d r ∧ ∀ w, m w r → m w g := by
  let p : HF.Formula 2 := ex (ex (andF (.mem 1 3) (ordered 1 0 2)))
  obtain ⟨r,hr⟩ := h.separation p (fun _ => d) g
  have mem (w : V) : m w r ↔ m w g ∧ ∃ x y, m x d ∧ Ordered m x y w := by
    apply (hr w).trans
    apply and_congr Iff.rfl
    change Holds m p (two w d) ↔ _
    simp only [p,eval_ex,eval_and,eval_mem,eval_ordered]
    rfl
  refine ⟨r,⟨fun x y => ?_,fun w hw => ?_⟩,fun w hw => ((mem w).mp hw).1⟩
  · constructor
    · rintro ⟨w,p,hw⟩
      obtain ⟨inside,u,v,hu,q⟩ := (mem _).mp hw
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective p q
      exact ⟨hu,w,p,inside⟩
    · rintro ⟨hx,w,p,hw⟩
      exact ⟨w,p,(mem _).mpr ⟨hw,x,y,hx,p⟩⟩
  · obtain ⟨_,x,y,_,p⟩ := (mem w).mp hw
    exact ⟨x,y,p⟩

/-- A restriction specified by its entries is a subset of the original
graph because each ordered pair has a unique Kuratowski code. -/
theorem intersection_mem (h : SatisfiesZFWA0 m j)
    (closed : ∀ {x y}, m y U → (∀ w, m w x → m w y) → m x U)
    (hg : m g U) (res : Restricts m g d r) : m r U := by
  have same {x y a b} (l : Doubleton m x y a) (r : Doubleton m x y b) : a = b :=
    ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
      a trivial b trivial (fun z _ => (l z).trans (r z).symm)
  apply closed hg
  intro w hw
  obtain ⟨x,y,p⟩ := res.2 w hw
  obtain ⟨_,v,q,hv⟩ := (res.1 x y).mp ⟨w,p,hw⟩
  obtain ⟨s,t,hs,ht,hp⟩ := p
  obtain ⟨s',t',hs',ht',hq⟩ := q
  have e := same hs hs'
  have f := same ht ht'
  subst s' t'
  rwa [same hp hq]

/-- Take a level containing U. By rank monotonicity it contains every
subset of U, so the restriction of the elementary map to this level
already contains all entries required by the certificate. -/
theorem certGraph (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (a : Map h H) (U : V)
    (tr : ∀ {x y}, m y U → m x y → m x U) :
    ∃ g, Holds m Relations.certificateFormula (three U (a.fn U) g) ∧
      ∀ x, Relations.Sub m U x → ∀ y, Entry m g x y ↔ a.fn x = y := by
  obtain ⟨α,inside⟩ := Ordinal.above h H U
  suffices ∀ x, Relations.Sub m U x → ∀ y, Entry m (a.graph α) x y ↔ a.fn x = y from
    ⟨_,Relations.formula_of_certificate (a.certificate U) tr _ this,this⟩
  intro x hx y
  have low : m x α.level :=
    (H.level_spec ..).mpr (H.subset hx ((H.level_spec ..).mp inside))
  exact ((a.spec α).lookup x y).trans (and_iff_right low)

end WA0Beeper.DoughertyJech.Embeddings
