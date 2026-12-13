import WA0Beeper.Theory.Induction
import WA0Beeper.Theory.RangeOperation
import WA0Beeper.Theory.Recursion

/-!
# Definable structural recursion in a set model

Each partial computation is a set of ordered pairs. For a pair (x,v)
in the computation, two local conditions must hold.

* Every element of v is justified by some value at some member of x.
* Each member of x has a value whose whole contribution belongs to v.

Both conditions survive passing to larger graphs. Thus arbitrary unions
of partial computations are partial computations. Membership induction
proves that any two computations agree wherever both give a value.
A second induction proves existence, collecting computations for all
members and adjoining one more pair at the root.
-/

namespace WA0Beeper.Theory
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace StructuralRecursion

/-- Apply a two-variable formula in any larger context. -/
private def test {n} (φ : HF.Formula 2) (x y : Fin n) := rename (two x y) φ

private theorem eval_test {n} (φ : HF.Formula 2) (x y : Fin n) (ρ : Fin n → V) :
    Holds m (test φ x y) ρ ↔ Holds m φ (two (ρ x) (ρ y)) := by
  rw [test, holds_rename]
  have e : ρ ∘ two x y = two (ρ x) (ρ y) := funext (Fin.cases rfl fun _ => rfl)
  rw [e]

/-- Filter an instance of Collection to remove any extraneous witnesses.
The resulting set need not contain every possible witness. -/
private theorem collect (h : SatisfiesZFWA0 m j) (x : V)
    (φ : HF.Formula 2) (P : V → V → Prop)
    (spec : ∀ y z, Holds m φ (two y z) ↔ P y z)
    (total : ∀ y, m y x → ∃ z, P y z) :
    ∃ b, (∀ y, m y x → ∃ z, m z b ∧ P y z) ∧ (∀ z, m z b → ∃ y, m y x ∧ P y z) := by
  let ψ : HF.Formula 2 := test φ 1 0
  have e (z y : V) :
      Holds m ψ (Fin.cases z (Fin.cases y Fin.elim0)) ↔ P y z :=
    (eval_test _ _ _ _).trans (spec y z)
  obtain ⟨a,ha⟩ := h.collection (n := 0) ψ x Fin.elim0 (fun y hy =>
    (total y hy).imp fun z hz => (e z y).mpr hz)
  let q : HF.Formula 2 := ex (andF (.mem 0 2) (test φ 0 1))
  obtain ⟨b,hb⟩ := h.separation (n := 1) q (fun _ => x) a
  have mem (z : V) : m z b ↔ m z a ∧ ∃ y, m y x ∧ P y z := by
    apply (hb z).trans
    apply and_congr Iff.rfl
    change Holds m q _ ↔ _
    simp only [q, eval_ex, eval_and, eval_mem, eval_test, spec]
    rfl
  refine ⟨b,?_,fun z hz => ((mem z).mp hz).2⟩
  intro y hy
  obtain ⟨z,hz,hp⟩ := ha y hy
  have p := (e z y).mp hp
  exact ⟨z,(mem z).mpr ⟨hz,y,hy,p⟩,p⟩

variable (G : RangeOperation m)

private def Node (g x v : V) : Prop :=
  (∀ u, m u v → ∃ y, m y x ∧ ∃ w, Entry m g y w ∧ G.rel u w) ∧
  (∀ y, m y x → ∃ w, Entry m g y w ∧ ∀ u, G.rel u w → m u v)

private def Good (g : V) : Prop := ∀ x v, Entry m g x v → Node G g x v

private def Value (x v : V) : Prop := ∃ g, Good G g ∧ Entry m g x v

private theorem larger {g f x v : V} (node : Node G g x v)
    (sub : ∀ a b, Entry m g a b → Entry m f a b) : Node G f x v := by
  constructor
  · intro u hu
    obtain ⟨y,hy,w,hw,r⟩ := node.1 u hu
    exact ⟨y,hy,w,sub _ _ hw,r⟩
  · intro y hy
    obtain ⟨w,hw,r⟩ := node.2 y hy
    exact ⟨w,sub _ _ hw,r⟩

private def good {n} (g : Fin n) : HF.Formula n :=
  let first : HF.Formula (n+2) := .all (.imp (.mem 0 1)
    (ex (andF (.mem 0 3) (ex (andF (entry g.succ.succ.succ.succ.succ 1 0)
      (test G.formula 2 0))))))
  let second : HF.Formula (n+2) := .all (.imp (.mem 0 2)
    (ex (andF (entry g.succ.succ.succ.succ 1 0)
      (.all (.imp (test G.formula 0 1) (.mem 0 3))))))
  .all (.all (.imp (entry g.succ.succ 1 0) (andF first second)))

private theorem eval_good {n} (g : Fin n) (ρ : Fin n → V) :
    Holds m (good G g) ρ ↔ Good G (ρ g) := by
  simp only [good, eval_all, eval_imp, eval_entry, eval_and, eval_ex, eval_mem,
    eval_test, G.spec, Fin.cases_succ]
  rfl

private def value {n} (x v : Fin n) : HF.Formula n :=
  ex (andF (good G 0) (entry 0 x.succ v.succ))

private theorem eval_value {n} (x v : Fin n) (ρ : Fin n → V) :
    Holds m (value G x v) ρ ↔ Value G (ρ x) (ρ v) := by
  simp only [value, eval_ex, eval_and, eval_good, eval_entry, Fin.cases_succ]
  rfl

private def Unique (x : V) : Prop := ∀ a b, Value G x a → Value G x b → a = b

/-- At x, justification in one graph and coverage in the other agree
because their two values at y ∈ x already coincide. -/
private theorem subset {x a b : V} (ih : ∀ y, m y x → Unique G y)
    (ha : Value G x a) (hb : Value G x b) (u : V) (hu : m u a) : m u b := by
  obtain ⟨f,hf,ea⟩ := ha
  obtain ⟨g,hg,eb⟩ := hb
  obtain ⟨y,hy,v,hv,rel⟩ := (hf x a ea).1 u hu
  obtain ⟨w,hw,all⟩ := (hg x b eb).2 y hy
  have eq := ih y hy v w ⟨f,hf,hv⟩ ⟨g,hg,hw⟩
  exact all u (eq ▸ rel)

private theorem unique (h : SatisfiesZFWA0 m j) : ∀ x, Unique G x := by
  let φ : HF.Formula 1 :=
    .all (.all (.imp (value G 2 1) (.imp (value G 2 0) (.eq 1 0))))
  apply epsilonInduction h φ Fin.elim0 (Unique G)
  · intro x
    simp only [φ, eval_all, eval_imp, eval_value, eval_eq]
    rfl
  · intro x ih a b ha hb
    have ext := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
    exact ext a trivial b trivial fun u _ =>
      ⟨subset G ih ha hb u,subset G ih hb ha u⟩

/-- Collect one graph for each member of x, then take their union. -/
private theorem gather (h : SatisfiesZFWA0 m j) (x : V)
    (ih : ∀ y, m y x → ∃ w, Value G y w) :
    ∃ g, Good G g ∧ ∀ y, m y x → ∃ w, Entry m g y w := by
  let φ : HF.Formula 2 := andF (good G 1) (ex (entry 2 1 0))
  let P (y g : V) := Good G g ∧ ∃ w, Entry m g y w
  have spec (y g : V) : Holds m φ (two y g) ↔ P y g := by
    simp only [φ, eval_and, eval_good, eval_ex, eval_entry]
    rfl
  have total (y : V) (hy : m y x) : ∃ g, P y g := by
    obtain ⟨w,g,hg,ew⟩ := ih y hy
    exact ⟨g,hg,w,ew⟩
  obtain ⟨b,all,only⟩ := collect h x φ P spec total
  obtain ⟨g,hg⟩ := Sets.unionSet h b
  have sub (f : V) (hf : m f b) (y w : V) : Entry m f y w → Entry m g y w := by
    rintro ⟨t,pair,ht⟩
    exact ⟨t,pair,(hg t).mpr ⟨f,hf,ht⟩⟩
  refine ⟨g,?_,?_⟩
  · rintro y w ⟨t,pair,ht⟩
    obtain ⟨f,hf,htf⟩ := (hg t).mp ht
    obtain ⟨_,_,goodf,_⟩ := only f hf
    exact larger G (goodf y w ⟨t,pair,htf⟩) (sub f hf)
  · intro y hy
    obtain ⟨f,hf,_,w,hw⟩ := all y hy
    exact ⟨w,sub f hf y w hw⟩

/-- The contribution of y is the set of all u related to its value. -/
private def Contribution (y a : V) : Prop :=
  ∃ w, Value G y w ∧ ∀ u, m u a ↔ G.rel u w

private def contributionFormula : HF.Formula 2 :=
  let mem : HF.Formula 4 := .mem 0 3
  let rel : HF.Formula 4 := test G.formula 0 1
  ex (andF (value G 1 0) (.all (andF (.imp mem rel) (.imp rel mem))))

private theorem contribution_spec (y a : V) :
    Holds m (contributionFormula G) (two y a) ↔ Contribution G y a := by
  simp only [contributionFormula, eval_ex, eval_and, eval_value, eval_all,
    eval_imp, eval_mem, eval_test, G.spec]
  apply exists_congr
  intro w
  apply and_congr Iff.rfl
  apply forall_congr'
  intro u
  exact ⟨fun p => ⟨p.1,p.2⟩, fun p => ⟨p.mp,p.mpr⟩⟩

/-- The union of the contributions supplies the value at x. -/
private theorem new_node (h : SatisfiesZFWA0 m j) (x g : V) (hg : Good G g)
    (covered : ∀ y, m y x → ∃ w, Entry m g y w) :
    ∃ v, Node G g x v := by
  have total (y : V) (hy : m y x) : ∃ a, Contribution G y a := by
    obtain ⟨w,hw⟩ := covered y hy
    obtain ⟨a,ha⟩ := G.total w
    exact ⟨a,w,⟨g,hg,hw⟩,ha⟩
  obtain ⟨b,all,only⟩ := collect h x (contributionFormula G) (Contribution G)
    (contribution_spec G) total
  obtain ⟨v,hv⟩ := Sets.unionSet h b
  refine ⟨v,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,ua⟩ := (hv u).mp hu
    obtain ⟨y,hy,w,hw,hrel⟩ := only a ha
    obtain ⟨t,ht⟩ := covered y hy
    have eq := unique G h y w t hw ⟨g,hg,ht⟩
    exact ⟨y,hy,t,ht,eq ▸ (hrel u).mp ua⟩
  · intro y hy
    obtain ⟨a,ha,w,hw,hrel⟩ := all y hy
    obtain ⟨t,ht⟩ := covered y hy
    have eq := unique G h y w t hw ⟨g,hg,ht⟩
    exact ⟨t,ht,fun u r => (hv u).mpr ⟨a,ha,(hrel u).mpr (eq.symm ▸ r)⟩⟩

private theorem total (h : SatisfiesZFWA0 m j) : ∀ x, ∃ v, Value G x v := by
  let φ : HF.Formula 1 := ex (value G 1 0)
  apply epsilonInduction h φ Fin.elim0 (fun x => ∃ v, Value G x v)
  · intro x
    simp only [φ, eval_ex, eval_value]
    rfl
  · intro x ih
    obtain ⟨g,hg,covered⟩ := gather G h x ih
    obtain ⟨v,node⟩ := new_node G h x g hg covered
    obtain ⟨f,hf⟩ := Sets.extendGraph h g x v
    have sub (y w : V) (e : Entry m g y w) := (hf y w).mpr (Or.inl e)
    refine ⟨v,f,?_,(hf x v).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    intro y w e
    rcases (hf y w).mp e with eg | ⟨rfl,rfl⟩
    · exact larger G (hg y w eg) sub
    · exact larger G node sub

private theorem exists_recursive (h : SatisfiesZFWA0 m j) : Nonempty (RecursiveValue G) := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (total G h)
  refine ⟨⟨f,value G 0 1,?_,?_⟩⟩
  · intro x v
    apply (eval_value G _ _ _).trans
    change Value G x v ↔ v = f x
    exact ⟨fun e => unique G h x v _ e (hf x),fun eq => eq.symm ▸ hf x⟩
  · intro x u
    obtain ⟨g,hg,entry⟩ := hf x
    obtain ⟨first,second⟩ := hg x _ entry
    constructor
    · intro hu
      obtain ⟨y,hy,w,hw,r⟩ := first u hu
      have eq := unique G h y w _ ⟨g,hg,hw⟩ (hf y)
      exact ⟨y,hy,eq ▸ r⟩
    · rintro ⟨y,hy,r⟩
      obtain ⟨w,hw,all⟩ := second y hy
      have eq := unique G h y w _ ⟨g,hg,hw⟩ (hf y)
      exact all u (eq.symm ▸ r)

end StructuralRecursion

/-- The resulting class function is defined by a pure formula, including
in models whose membership relation is externally ill-founded. -/
noncomputable def structuralRecursion (h : SatisfiesZFWA0 m j) (G : RangeOperation m) :
    RecursiveValue G :=
  Classical.choice (StructuralRecursion.exists_recursive G h)

end WA0Beeper.Theory
