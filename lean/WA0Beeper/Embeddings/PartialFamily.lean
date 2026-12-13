import WA0Beeper.Embeddings.Partial
import WA0Beeper.Embeddings.Family

/-!
# From local application of partial maps to a numerical witness

The same local application construction is used three times. At the
cutoff it computes the product trace. Above the cutoff it supplies the
commuting square proving left distributivity. Below the cutoff its
restriction transfers charts and hence forces a drop of the order type.
-/

noncomputable section
set_option autoImplicit false
namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Choice (Hierarchy)
open WA0Beeper.Arithmetic (HasInternalWitness)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m} {k : Nat} {a b c : V}

/-- A partial map extending one particular graph on the cutoff rank. -/
structure Extension (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) (g : V) where
  height : Ordinal h H
  high : cutoff h H k < height
  map : PartialMap h H height
  graph : Graph m map.fn (cutoff h H k).level g

namespace Extension

theorem low (A : Extension h H k a) {x : V} (hx : Below m x (cut h H k).t) :
    m x A.height.level := by
  have ht : m (cutoff h H k).level A.height.level :=
    ((realization h H).level_mem ..).mpr A.high
  exact (H.level_spec ..).mpr (H.subset hx ((H.level_spec ..).mp ht))

/-- The graph on a smaller rank is already determined by the graph
on the cutoff, regardless of the choice of extension above it. -/
theorem restrict (j' : Map h H) (A : Extension h H k (j'.graph (cutoff h H k)))
    {δ : Ordinal h H} (le : δ ≤ cutoff h H k) :
    Graph m A.map.fn δ.level (j'.graph δ) := by
  have eq (x : V) (hx : m x δ.level) : A.map.fn x = j'.fn x :=
    ((A.graph.lookup x _).mp (((j'.spec _).lookup ..).mpr ⟨Ordinal.mono le hx,rfl⟩)).2
  refine ⟨fun x y => ?_,fun w hw => ?_⟩
  · rw [(j'.spec δ).lookup]
    exact and_congr_right fun hx => by rw [eq x hx]
  · obtain ⟨x,hx,ord⟩ := (j'.spec δ).clean w hw
    exact ⟨x,hx,by rw [eq x hx]; exact ord⟩

end Extension

/-- The local application law for C = A·B. For computations above the
cutoff we only need commutation on subsets of the cutoff rank. -/
structure LocalProduct (A : Extension h H k a) (B : Extension h H k b)
    (C : Extension h H k c) : Prop where
  image : ∀ δ ≤ cutoff h H k, ∀ r, Graph m B.map.fn δ.level r →
    m r A.height.level ∧ Functional m (A.map.fn r) ∧
      (cutoff h H k ≤ A.map.act δ → ∀ x y, m x (cutoff h H k).level →
        (Entry m c x y ↔ Entry m (A.map.fn r) x y))
  commutes : ∀ X, Below m X (cut h H k).t →
    m (B.map.fn X) A.height.level ∧ m (A.map.fn X) C.height.level ∧
    C.map.fn (A.map.fn X) = A.map.fn (B.map.fn X)

namespace LocalProduct

variable {A : Extension h H k a} {B : Extension h H k b} {C : Extension h H k c}
  (P : LocalProduct A B C) {x y z : V}

include P

theorem traces (left : Traces h H k a x) (right : Traces h H k b y) :
    Traces h H k c (operation h x y) := by
  obtain ⟨low,_,agree⟩ := P.image _ le_rfl _ B.graph
  exact A.map.traces A.high A.graph left low right (agree (A.map.inflationary _ A.high))

theorem diagram (left : Traces h H k a x) (right : Traces h H k b y)
    (low : Below m z (cut h H k).t) :
    Diagram h (cut h H k).t x y z := by
  obtain ⟨hb,ha,e⟩ := P.commutes z low
  exact ⟨A.map.fn,B.map.fn,C.map.fn,A.map.product A.high.le A.graph left (A.low low),
    B.map.product B.high.le B.graph right (B.low low),A.map.product A.high.le A.graph left hb,
    C.map.product C.high.le C.graph (P.traces left right) ha,e⟩

end LocalProduct

namespace LocalProduct

variable {A : Extension h H k a}
  {B : Extension h H k ((Map.original h H).graph (cutoff h H k))}
  {C : Extension h H k c} (P : LocalProduct A B C)

include P

theorem transfers {x : V} (tr : Traces h H k a x)
    (nontrivial : x ≠ identity h H k) (jump : Jump h H k a) :
    Transfers h H k a c := by
  obtain ⟨δ,lt,ge⟩ := A.map.jump A.high.le A.graph tr nontrivial jump
  let j' := Map.original h H
  obtain ⟨low,single,agree⟩ := P.image _ lt.le _ (B.restrict j' lt.le)
  exact A.map.transfers A.high.le A.graph δ lt ge low single
    (fun x y hx => (agree ge x y hx).mp)

theorem jump : Jump h H k c := by
  let j' := Map.original h H
  let γ := cutoff h H k
  obtain ⟨low,_,agree⟩ := P.image _ le_rfl _ B.graph
  apply A.map.product_jump A.high C.graph low
  · intro x hx
    have le : cutoff h H 0 ≤ γ := (cutoff_mono h H).monotone (Nat.zero_le k)
    exact ((j'.spec γ).lookup ..).mpr ⟨Ordinal.mono le hx,j'.fixes x hx⟩
  · exact fun x y hx e => ((C.graph.lookup ..).mp
      ((agree (A.map.inflationary _ A.high) x y hx).mpr e)).2
  · intro i lt
    let δ := cutoff h H i
    have inside : m δ.val γ.level := (δ.name γ).mpr (cutoff_mono h H lt)
    have sub : Below m δ.val (cut h H k).t :=
      fun _ hu => (cut h H k).transitive inside hu
    have eq : B.map.fn δ.val = (cutoff h H (i+1)).val :=
      ((B.graph.lookup ..).mp (((j'.spec γ).lookup ..).mpr
        ⟨inside,congrArg Ordinal.val (cutoff_step h H i)⟩)).2
    exact (P.commutes _ sub).2.2.trans (congrArg A.map.fn eq)

end LocalProduct

/-- Given a requested stage α and the second graph, choose how far
the first graph must extend. There is no demand for a common height
or a definable choice function. -/
structure PartialFamily (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) where
  T : Ordinal h H → V → Prop
  definable : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
    Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g
  original : ∀ α, T α ((Map.original h H).graph (cutoff h H k))
  down : ∀ α δ g, α ≤ δ → T δ g → T α g
  application : ∀ α b, T α b → ∃ B : Extension h H k b, ∃ τ,
    ∀ a, T τ a → ∃ A : Extension h H k a, ∃ c, T α c ∧
      ∃ C : Extension h H k c, LocalProduct A B C

namespace PartialFamily

variable (D : PartialFamily h H k)

def family : Family h H k where
  T := D.T
  definable := D.definable
  original := D.original
  closed := by
    intro x y hx hy α
    obtain ⟨b,hb,trB⟩ := hy α
    obtain ⟨B,τ,apply⟩ := D.application α b hb
    obtain ⟨a,ha,trA⟩ := hx τ
    obtain ⟨A,c,hc,C,prod⟩ := apply a ha
    exact ⟨c,hc,prod.traces trA trB⟩
  pair := by
    intro x y z hx hy low
    obtain ⟨b,hb,trB⟩ := hy (cutoff h H k)
    obtain ⟨B,τ,apply⟩ := D.application _ _ hb
    obtain ⟨a,ha,trA⟩ := hx τ
    obtain ⟨A,c,hc,C,prod⟩ := apply a ha
    exact prod.diagram trA trB low
  fixes := by
    intro x hx
    obtain ⟨b,hb,trB⟩ := hx (cutoff h H k)
    obtain ⟨B,_⟩ := D.application _ _ hb
    exact B.map.fixes_identity B.high B.graph trB

/-- The two alternatives defining Jump form a single pure formula in
the local graph, the cutoff ordinal and the cutoff rank. -/
private def jumpF (H : Hierarchy m) : HF.Formula 3 :=
  let moves : HF.Formula 5 := andF (.mem 1 3)
    (andF (rename (two 0 0) H.rank_def.choose)
      (andF (orF (.mem 3 0) (.eq 3 0)) (VonNeumannArithmetic.entry 2 1 0)))
  orF (rename (two 2 0) fixesF) (ex (ex moves))

private theorem jump_spec (g : V) :
    Holds m (jumpF H) (three g (cutoff h H k).val (cutoff h H k).level) ↔ Jump h H k g := by
  let γ := cutoff h H k
  let η := three g γ.val γ.level
  have fst : η ∘ two 2 0 = two γ.level g := funext (Fin.cases rfl fun _ => rfl)
  have snd (x y : V) : (Fin.cases y (Fin.cases x η) : Fin 5 → V) ∘ two 0 0 = two y y :=
    funext (Fin.cases rfl fun _ => rfl)
  change Holds m (jumpF H) η ↔ _
  rw [jumpF,eval_or,holds_rename,fst,fixesF_spec]
  apply or_congr Iff.rfl
  simp only [eval_ex,eval_and,eval_mem,holds_rename,snd,H.rank_def.choose_spec,eval_or,
    eval_eq,eval_entry]
  change (∃ x y, m x γ.val ∧ y = H.rank y ∧
      (m γ.val y ∨ γ.val = y) ∧ Entry m g x y) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,ge,e⟩
    let δ : Ordinal h H := ⟨x,H.ordinal (x := γ.val) (by rwa [γ.fixed])⟩
    let ε : Ordinal h H := ⟨y,hy.symm⟩
    exact ⟨δ,hx,ε,ge.imp_right Ordinal.ext,e⟩
  · rintro ⟨δ,lt,ε,ge,e⟩
    exact ⟨δ.val,ε.val,lt,ε.fixed.symm,ge.imp_right (congrArg Ordinal.val),e⟩

def Tjump (α : Ordinal h H) (a : V) := D.T α a ∧ Jump h H k a

theorem jump_definable :
    ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α : Ordinal h H, ∀ g,
      Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ D.Tjump α g := by
  obtain ⟨n,p,ρ,spec⟩ := D.definable
  let γ := cutoff h H k
  let vars : Fin (n+2) → V := Fin.cases γ.val (Fin.cases γ.level ρ)
  let s : Fin (n+2) → Fin (n+4) := Fin.cases 0 (Fin.cases 1
    (fun i => i.succ.succ.succ.succ))
  refine ⟨n+2,andF (rename s p) (rename (three 0 2 3) (jumpF H)),vars,fun α g => ?_⟩
  let η : Fin (n+4) → V := Fin.cases g (Fin.cases α.val vars)
  have fst : η ∘ s = Fin.cases g (Fin.cases α.val ρ) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  have snd : η ∘ three 0 2 3 = three g γ.val γ.level :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  rw [eval_and,holds_rename,holds_rename,fst,snd]
  exact and_congr (spec α g) (jump_spec g)

/-- Apply the local product at the original graph. The height needed
for this one step depends only on the requested output height. -/
private theorem step_exists (α : Ordinal h H) :
    ∃ τ, ∀ a x, D.Tjump τ a → Traces h H k a x → x ≠ identity h H k →
      ∃ c, D.Tjump α c ∧ Traces h H k c (operation h x (generator h H k)) ∧
        Transfers h H k a c := by
  obtain ⟨B,τ,apply⟩ := D.application α _ (D.original α)
  refine ⟨τ,?_⟩
  rintro a x ⟨ha,jump⟩ tr ne
  obtain ⟨A,c,hc,C,prod⟩ := apply a ha
  exact ⟨c,⟨hc,prod.jump⟩,prod.traces tr ((cut h H k).mem h (Map.original h H)),
    prod.transfers tr ne jump⟩

def system : LocalSystem D.family.algebra where
  T := D.Tjump
  definable := D.jump_definable
  start := cutoff h H k
  original := fun α _ => ⟨D.original α,Jump.original h H k⟩
  down α δ g _ le ht := ⟨D.down α δ g le ht.1,ht.2⟩
  step α := max α (D.step_exists α).choose
  high := fun _ ge => le_trans ge (le_max_left ..)
  transfer := by
    intro α a x _ ht _ tr ne
    exact (D.step_exists α).choose_spec a x
      ⟨D.down _ _ a (le_max_right ..) ht.1,ht.2⟩ tr ne

theorem witness {K : Nat} (D : PartialFamily h H (K+1)) (pos : 0 < K) :
    HasInternalWitness m K := D.system.witness pos

end PartialFamily
end WA0Beeper.DoughertyJech.Embeddings
