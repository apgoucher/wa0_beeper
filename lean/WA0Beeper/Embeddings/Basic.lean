import Mathlib.Order.Monotone.Basic
import WA0Beeper.Choice.Cumulative
import WA0Beeper.Theory.Amenability
import WA0Beeper.Theory.Recursion

/-!
# Ordinals and elementary maps in a model of WA₀

We use the actual internal ranks of the model. The only induction used
for ordinal inflation and critical points is minimization of a set in
the model. Graphs contain no extraneous objects, so they are unique as sets.
-/
noncomputable section
namespace WA0Beeper.DoughertyJech.Embeddings
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open WA0Beeper.Theory (omegaOfZF)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m}

structure Ordinal (_h : SatisfiesZFWA0 m j) (H : Hierarchy m) where
  val : V
  fixed : H.rank val = val

namespace Ordinal
@[ext] theorem ext {x y : Ordinal h H} (e : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : LT (Ordinal h H) := ⟨fun x y => m x.val y.val⟩
instance : LE (Ordinal h H) := ⟨fun x y => x < y ∨ x = y⟩

theorem trans {x y z : Ordinal h H} (l : x < y) (r : y < z) : x < z := by
  change m x.val y.val at l
  change m y.val z.val at r
  change m x.val z.val
  rw [← x.fixed,← y.fixed] at l
  rw [← y.fixed,← z.fixed] at r
  rw [← x.fixed,← z.fixed]
  exact H.trans l r

theorem asymm {x y : Ordinal h H} (l : x < y) : ¬ y < x :=
  (omegaOfZF h).asymmetric _ _ l

instance : LinearOrder (Ordinal h H) where
  le_refl _ := Or.inr rfl
  le_trans := by
    rintro x y z (xy|rfl) (yz|rfl)
    · exact Or.inl (trans xy yz)
    · exact Or.inl xy
    · exact Or.inl yz
    · exact Or.inr rfl
  le_antisymm := by
    rintro x y (xy|rfl) (yx|eq)
    · exact (asymm xy yx).elim
    all_goals first | rfl | exact eq.symm
  lt_iff_le_not_ge := by
    intro x y
    exact ⟨fun lt => ⟨Or.inl lt,fun
      | Or.inl gt => asymm lt gt
      | Or.inr e => asymm lt (e ▸ lt)⟩,
      fun ⟨le,ng⟩ => le.resolve_right fun e => ng (Or.inr e.symm)⟩
  le_total x y := by
    have t := H.compare x.val y.val
    rw [x.fixed,y.fixed] at t
    exact t.elim (fun l => .inl (.inl l))
      (fun e => e.elim (fun u => .inl (.inr (ext u))) (fun l => .inr (.inl l)))
  toDecidableLE := Classical.decRel _

def level (α : Ordinal h H) := H.level α.val

theorem above (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (x : V) :
    ∃ α : Ordinal h H, m x α.level := by
  obtain ⟨b,hb⟩ := Theory.Omega.doubleton h x x
  obtain ⟨c,hc⟩ := Theory.Omega.doubleton h b b
  have fixed := H.ordinal (H.lower ((hc b).mpr (.inl rfl)))
  exact ⟨⟨H.rank b,fixed⟩,(H.level_spec ..).mpr (by
    change m (H.rank x) (H.rank (H.rank b))
    rw [fixed]; exact H.lower ((hb x).mpr (.inl rfl)))⟩

theorem low (α : Ordinal h H) (x : V) : m x α.level ↔ m (H.rank x) α.val := by
  rw [level,H.level_spec,α.fixed]

theorem name (α β : Ordinal h H) : m α.val β.level ↔ α < β := by
  rw [β.low α.val,α.fixed]; rfl

theorem mono {α β : Ordinal h H} (le : α ≤ β) {x : V} (hx : m x α.level) :
    m x β.level := by
  rcases le with lt|rfl
  · apply (H.level_spec ..).mpr
    exact H.trans ((H.level_spec ..).mp hx) (by rw [α.fixed,β.fixed]; exact lt)
  · exact hx
end Ordinal

structure Graph (m : V → V → Prop) (a : V → V) (d g : V) : Prop where
  lookup : ∀ x y, Entry m g x y ↔ m x d ∧ a x = y
  clean : ∀ w, m w g → ∃ x, m x d ∧ Ordered m x (a x) w

theorem Graph.unique {a : V → V} {d g k : V} (h : SatisfiesZFWA0 m j)
    (p : Graph m a d g) (q : Graph m a d k) : g = k := by
  have incl {g k} (p : Graph m a d g) (q : Graph m a d k) (w) (hw : m w g) : m w k := by
    obtain ⟨x,hx,ord⟩ := p.clean w hw
    obtain ⟨t,ot,ht⟩ := (q.lookup x _).mpr ⟨hx,rfl⟩
    have same {x y u v} (a : Doubleton m x y u) (b : Doubleton m x y v) : u = v :=
      ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
        u trivial v trivial (fun z _ => (a z).trans (b z).symm)
    obtain ⟨s,r,hs,hr,hp⟩ := ord
    obtain ⟨s',r',hs',hr',hq⟩ := ot
    have := same hs hs'
    have := same hr hr'
    subst s' r'
    rwa [same hp hq]
  exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    g trivial k trivial fun z _ => ⟨incl p q z,incl q p z⟩

structure Map (h : SatisfiesZFWA0 m j) (H : Hierarchy m) where
  fn : V → V
  elem : ∀ {n} (p : HF.Formula n) ρ, Holds m p ρ ↔ Holds m p (fn ∘ ρ)
  restrict : ∀ α : Ordinal h H, ∃ g, Graph m fn α.level g
  moves : ∃ x, fn x ≠ x

namespace Map

def original (h : SatisfiesZFWA0 m j) (H : Hierarchy m) : Map h H where
  fn := j
  elem := h.elementary
  restrict α := by
    obtain ⟨g,hg,clean⟩ := h.amenable α.level 1
    exact ⟨g,fun x y => (hg x y).trans (and_congr Iff.rfl eq_comm),clean⟩
  moves := h.moves

@[ext] theorem ext {a b : Map h H} (e : ∀ x, a.fn x = b.fn x) : a = b := by
  cases a; cases b; congr; exact funext e

variable (a : Map h H)

def graph (α : Ordinal h H) := (a.restrict α).choose

theorem spec (α : Ordinal h H) : Graph m a.fn α.level (a.graph α) := (a.restrict α).choose_spec

theorem commute {f : V → V} (d : Choice.Definable m f) (x : V) : f (a.fn x) = a.fn (f x) := by
  obtain ⟨p,hp⟩ := d
  have t := (a.elem p (two (f x) x)).mp ((hp x _).mpr rfl)
  have e : a.fn ∘ two (f x) x = two (a.fn (f x)) (a.fn x) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [e] at t
  exact ((hp _ _).mp t).symm

def act (α : Ordinal h H) : Ordinal h H :=
  ⟨a.fn α.val,(a.commute H.rank_def _).trans (congrArg _ α.fixed)⟩

theorem level (α : Ordinal h H) : (a.act α).level = a.fn α.level := a.commute H.level_def _

theorem member (x y : V) : m x y ↔ m (a.fn x) (a.fn y) := by
  simpa [CutoffReflection.Eval] using a.elem (.mem 0 1) (fun k : Fin 2 => if k = 0 then x else y)

theorem strict : StrictMono a.act := fun _ _ lt => (a.member ..).mp lt

end Map
end WA0Beeper.DoughertyJech.Embeddings
