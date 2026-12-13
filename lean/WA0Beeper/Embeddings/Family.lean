import WA0Beeper.Embeddings.Local
import WA0Beeper.Embeddings.TraceSet

/-!
# The algebra of extendible traces

If b realizes Y, then Y*Z is b(Z) intersected with the cutoff rank.
Extra elements above the rank are invisible to every further left factor.
Consequently the local diagram c(a(Z)) = a(b(Z)) proves LD, where c
is an image of b under a. Only these three applications need to make
sense at the chosen heights.
-/
noncomputable section
namespace WA0Beeper.DoughertyJech.Embeddings
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open WA0Beeper.Choice (Hierarchy Numbers)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open WA0Beeper.Arithmetic Arithmetic.Model
open RankEmbeddings

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m} {k : Nat} {I : Structure.{0,0,0,0} sig}

def Below (m : V → V → Prop) (x t : V) := ∀ w, m w x → m w t

def CutOf (m : V → V → Prop) (t x y : V) := ∀ w, m w x ↔ m w t ∧ m w y

def ImageAt (h : SatisfiesZFWA0 m j) (t X : V) (a : V → V) (z : V) :=
  CutOf m t (operation h X z) (a z)

def Realized (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    (T : Ordinal h H → V → Prop) (x : V) :=
  ∀ α, ∃ g, T α g ∧ Traces h H k g x

namespace CutOf
variable {t x y z : V}

theorem unique (h : SatisfiesZFWA0 m j) (a : CutOf m t x z) (b : CutOf m t y z) :
    x = y :=
  ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial (fun w _ => (a w).trans (b w).symm)

/-- Multiplication tests only subsets of the right argument lying in t. -/
theorem invisible (h : SatisfiesZFWA0 m j) (tr : ∀ {x y}, m y t → m x y → m x t)
    (low : Below m z t) (cut : CutOf m t x y) :
    operation h z x = operation h z y := by
  apply ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial
  intro w _
  rw [operation_mem h z x w,operation_mem h z y w]
  apply exists_congr
  intro u
  apply and_congr_right
  rintro ⟨p,⟨s,r,hs,_,hp⟩,hpt⟩
  have hu := tr (tr (low _ hpt) ((hp _).mpr (.inl rfl))) ((hs u).mpr (.inl rfl))
  exact ⟨fun e a ha => ((cut a).mp (e a ha)).2,
    fun e a ha => (cut a).mpr ⟨tr hu ha,e a ha⟩⟩

theorem distribute (h : SatisfiesZFWA0 m j) (tr : ∀ {x y}, m y t → m x y → m x t)
    (hx : Below m x t) {a b c : V → V}
    (az : ImageAt h t x a z) (bz : ImageAt h t y b z)
    (ab : ImageAt h t x a (b z)) (ca : ImageAt h t (operation h x y) c (a z))
    (eq : c (a z) = a (b z)) :
    operation h (operation h x y) (operation h x z) = operation h x (operation h y z) := by
  rw [invisible h tr (operation_sub h t tr x y hx) az,invisible h tr hx bz]
  unfold ImageAt at ca
  rw [eq] at ca
  exact unique h ca ab

end CutOf

theorem identity_entry (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) (x y : V) :
    Entry m (identity h H k) x y ↔ m x (cut h H k).t ∧ m y x := by
  let C := cut h H k
  let a := comb h H k
  rw [identity,RankCut.entry_iff]
  apply and_congr_right
  intro hx
  have low : m x a.cr.level := by
    change (algebra h H).inLevel ((algebra h H).cr (comb h H k)) x
    rw [comb_cr]
    exact (C.low x).mp hx
  change m y C.t ∧ m y (a.fn x) ↔ m y x
  rw [a.fixes _ low]
  exact ⟨And.right,fun mem => ⟨C.transitive hx mem,mem⟩⟩

theorem identity_left (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    {x : V} (low : Below m x (cut h H k).t) : operation h (identity h H k) x = x := by
  let C := cut h H k
  apply ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial
  intro w _
  rw [operation_mem h _ _ w]
  constructor
  · rintro ⟨u,e,sub⟩
    exact sub _ ((identity_entry ..).mp e).2
  · intro hw
    let a := comb h H k
    obtain ⟨u,hu,hw'⟩ := C.cover a w (low _ hw)
    have small : m u a.cr.level := by
      change (algebra h H).inLevel ((algebra h H).cr (comb h H k)) u
      rw [comb_cr]
      exact (C.low _).mp hu
    change m w (a.fn u) at hw'
    rw [a.fixes _ small] at hw'
    obtain ⟨d,hd⟩ := h.separation (n := 1) (.mem 0 1) (fun _ => x) u
    have spec (y) : m y d ↔ m y u ∧ m y x := hd y
    exact ⟨d,(identity_entry ..).mpr ⟨C.subsets hu (fun y hy => ((spec _).mp hy).1),
      (spec w).mpr ⟨hw',hw⟩⟩,fun y hy => ((spec _).mp hy).2⟩

/-- Realizations need only commute at one prescribed argument z.
All four images are computed before intersecting with the rank. -/
def Diagram (h : SatisfiesZFWA0 m j) (t x y z : V) :=
  ∃ a b c, ImageAt h t x a z ∧ ImageAt h t y b z ∧ ImageAt h t x a (b z) ∧
    ImageAt h t (operation h x y) c (a z) ∧ c (a z) = a (b z)

/-- A family used for LD. The family of graphs used for descent can be
smaller, since only products with j on the right enter the descent. -/
structure Family (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) where
  T : Ordinal h H → V → Prop
  definable : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
    Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g
  original : ∀ α, T α ((Map.original h H).graph (cutoff h H k))
  closed : ∀ x y, Realized h H k T x → Realized h H k T y →
    Realized h H k T (operation h x y)
  pair : ∀ x y z, Realized h H k T x → Realized h H k T y →
    Below m z (cut h H k).t → Diagram h (cut h H k).t x y z
  fixes : ∀ x, Realized h H k T x →
    operation h x (identity h H k) = identity h H k

namespace Family
variable (D : Family h H k)

def carrier := (traceSet h H D.T (cut h H k).t D.definable).choose

theorem realizes (x : V) : m x D.carrier ↔ Realized h H k D.T x :=
  (traceSet h H D.T (cut h H k).t D.definable).choose_spec x

theorem below {x : V} (hx : m x D.carrier) : Below m x (cut h H k).t := by
  obtain ⟨g,_,tr⟩ := (D.realizes x).mp hx (cutoff h H k)
  exact fun w hw => ((tr w).mp hw).1

theorem gen : m (generator h H k) D.carrier :=
  (D.realizes _).mpr fun α => ⟨_,D.original α,(cut h H k).mem h (Map.original h H)⟩

theorem closed_mem {x y : V} (hx : m x D.carrier) (hy : m y D.carrier) :
    m (operation h x y) D.carrier :=
  (D.realizes _).mpr (D.closed x y ((D.realizes x).mp hx) ((D.realizes y).mp hy))

theorem comb_mem (n : Nat) : m ((cut h H k).trace h (comb h H n)) D.carrier := by
  induction n with
  | zero => exact D.gen
  | succ n ih =>
    let C := cut h H k
    let a := Map.original h H
    let b := comb h H n
    have eq := (operation_iff h _ _ _).mp
      ((C.operation_spec h a b (C.trace h ((algebra h H).op a b))).mpr rfl)
    exact eq ▸ D.closed_mem D.gen ih

def algebra : TraceAlgebra h H k where
  carrier := D.carrier
  gen := D.gen
  unit := D.comb_mem k
  op := operation h
  closed := D.closed_mem
  spec x y z _ _ _ := operation_iff h x y z
  ld := by
    intro x y z hx hy hz
    obtain ⟨a,b,c,az,bz,ab,ca,eq⟩ := D.pair x y z ((D.realizes x).mp hx)
      ((D.realizes y).mp hy) (D.below hz)
    exact CutOf.distribute h (cut h H k).transitive (D.below hx) az bz ab ca eq
  left := fun hx => identity_left h H k (D.below hx)
  right := fun hx => D.fixes _ ((D.realizes _).mp hx)

end Family
end WA0Beeper.DoughertyJech.Embeddings
