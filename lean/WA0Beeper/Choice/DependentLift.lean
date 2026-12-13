import WA0Beeper.Choice.Reading
import WA0Beeper.Choice.WholeLift
import WA0Beeper.Choice.StagePreservation
import WA0Beeper.Choice.PathReflection

/-!
# Dependent choice by lifting past the name of a rule

Assume a first failure at a length η below κ in the first generic
extension. Take an iterate of κ high enough to enumerate the names
of the possible moves. In the later extension the lifted image of
the old moves is an enumerated set. For each d < η, dependent choice
of length d was available in the first extension. If this suffices to
preserve d-sequences, every history of length d in the image is old.
The path reflection lemma now contradicts failure at η.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds)
open Ground.StageSystem (Index)
open Extension CheckName

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} {h : SatisfiesZFWA0 m j}
  {A : P.Generic} {F : Q.Generic} {n : ℕ}

abbrev Extension.checkedSet (h : SatisfiesZFWA0 m j) (A : P.Generic) (x : V) :=
  val h A (check h x)

/-- A history through the pointwise image is the image of an old
history. The hypothesis on DC is local to the length of that history. -/
def WholeLift.Preserves (L : WholeLift h A F n) (d : V) : Prop :=
  DC (mem h A) (checkedSet h A d) →
    ∀ (X : Obj h A) (Y : Obj h F),
      (∀ z, mem h F z Y ↔ ∃ y, mem h A y X ∧ z = L.map y) →
      ∀ s, Seq (mem h F) s (checkedSet h F d) Y → ∃ u, L.map u = s

namespace GroundOrders

variable {G : Ground m j} {ρ κ : V} {D : G.StageSystem ρ κ} (B : GroundOrders D)

theorem stage_val (D : G.StageSystem ρ κ) (n : ℕ) :
    (D.next^[n] D.first).val.val = j^[n] κ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg j ih

theorem high (D : G.StageSystem ρ κ) (x : V) :
    ∃ n : ℕ, D.first < D.next^[n] D.first ∧ m x (D.next^[n] D.first).val.level := by
  let H := Cumulative.ofModel G.theory
  have eq : G.base = D.first.val.level :=
    (PureZFCore.sentence_spec ..).mp (G.theory.core .extensionality)
      _ trivial _ trivial fun z _ => (G.fixed z).symm.trans (D.fixedLevel z)
  obtain ⟨i,hi⟩ := G.cover x
  rw [eq] at hi
  have e (n : ℕ) : j^[n] D.first.val.level = (D.next^[n] D.first).val.level := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact (Hierarchy.commute G.theory H.level_def _).symm
  rw [e] at hi
  have strict : StrictMono (fun n : ℕ => D.next^[n] D.first) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [Function.iterate_succ_apply]
    exact D.strict.iterate i D.moves
  exact ⟨i+1,strict (Nat.zero_lt_succ _),
    DoughertyJech.Embeddings.Ordinal.mono (show (D.next^[i] D.first).val ≤
      (D.next^[i+1] D.first).val from (strict (Nat.lt_succ_self _)).le) hi⟩

theorem lift_first (n : ℕ)
    (A : (B.P D.first).Generic) (F : (B.P (D.next^[n] D.first)).Generic)
    (agree : ∀ p, (B.P D.first).Valid p → (F.holds p ↔ A.holds p)) :
    WholeLift G.theory A F n := by
  have image (f : Index G ρ → V) (eq : ∀ a, j (f a) = f (D.next a)) (k : ℕ) :
      j^[k] (f D.first) = f (D.next^[k] D.first) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,eq]
  refine ⟨image _ B.carrier n,image _ B.relation n,?_⟩
  intro p hp
  rw [Function.iterate_fixed ((G.fixed _).mpr (B.small p (A.valid hp))) n]
  exact (agree p (A.valid hp)).mpr hp

/-- Enumerations bounded by an ordinal strictly below the stage.
No uniform assignment of enumerations is used. -/
def Lists : Prop :=
  ∀ (s : Index G ρ) (F : (B.P s).Generic) (β : V), (∃ σ, m β σ ∧ m σ s.val.val ∧ WA0Beeper.Choice.Regular (Cumulative.ofModel G.theory) σ) →
    ∃ i f, m i s.val.val ∧ Functional (mem G.theory F) f ∧
      ∀ x, m x ((Cumulative.ofModel G.theory).level β) →
        ∃ d, mem G.theory F d (checkedSet G.theory F i) ∧
          Entry (mem G.theory F) f d (checkedSet G.theory F x)

def ShortSequences : Prop :=
  ∀ n, D.first < D.next^[n] D.first →
    ∀ (A : (B.P D.first).Generic) (F : (B.P (D.next^[n] D.first)).Generic),
    (∀ p, (B.P D.first).Valid p → (F.holds p ↔ A.holds p)) →
    ∀ (L : WholeLift G.theory A F n) (d : V), m d κ → L.Preserves d

variable [Countable V]

omit [Countable V] in
theorem enumerations (lists : B.Lists) : B.Enumerations := by
  intro δ lt F β lo
  obtain ⟨σ,hσ,hβ,reg⟩ := D.cofinal_regular β.val lo
  obtain ⟨i,f,hi,hf,cover⟩ := lists δ F β.val
    ⟨σ,hβ,δ.property.2.ord.1 _ lt _ hσ,reg⟩
  exact ⟨_,f,Projection.checked_ordinal G.theory F (δ.property.2.ord.descend hi),hf,cover⟩

theorem dependentChoice (lists : B.Lists) (short : B.ShortSequences)
    (A : (B.P D.first).Generic) (k : V) (lt : m k κ) :
    DC (mem G.theory A) (checkedSet G.theory A k) := by
  let h := G.theory
  let H := Cumulative.ofModel h
  let C := (atomic_equations h (B.P D.first)).checkMap h A
  by_contra bad
  let φ : HF.Formula 1 := .imp dcFormula .bot
  obtain ⟨w,hw⟩ := separation h A φ Fin.elim0 (C.send κ)
  have spec (x : Obj h A) : mem h A x w ↔ mem h A x (C.send κ) ∧ ¬DC (mem h A) x := by
    apply (hw x).trans
    have eq : Fin.cases x (Fin.elim0 : Fin 0 → Obj h A) = (fun _ : Fin 1 => x) :=
      funext (Fin.cases rfl fun i => i.elim0)
    rw [eq]
    exact and_congr Iff.rfl (not_congr (eval_dc _ _))
  obtain ⟨z,hz,least⟩ := foundation h A w
    ⟨C.send k,(spec _).mpr ⟨C.forward trivial lt,bad⟩⟩
  obtain ⟨lo,fail⟩ := (spec z).mp hz
  obtain ⟨η,hη,rfl⟩ := (C.members (x := κ) trivial z).mp lo
  have ok := D.initial.1.descend hη
  have dc (d : V) (hd : m d η) : DC (mem h A) (C.send d) :=
    Classical.byContradiction fun nd =>
      least _ ((spec _).mpr ⟨C.forward trivial (D.initial.1.1 _ hη _ hd),nd⟩)
        (C.forward trivial hd)
  apply fail
  intro X r _ step
  obtain ⟨x,rfl⟩ := rep h A X
  obtain ⟨n,up,low⟩ := high D x
  let s := D.next^[n] D.first
  have bound : m (H.rank x) s.val.val := (s.val.low x).mp low
  obtain ⟨p,hp⟩ := A.nonempty
  have vp := A.valid hp
  obtain ⟨F,agree,_⟩ := (B.proj up).generic_over h A
    (((B.proj up).tag vp (B.P s).nonempty.choose_spec).1)
    (by rwa [B.retract up _ vp])
  have L := B.lift_first n A F agree
  have fixed (d : V) (hd : m d κ) : j^[n] d = d :=
    Function.iterate_fixed ((G.fixed _).mpr ((D.base _ (D.initial.1.descend hd)).mpr hd)) n
  have idx (a) (ha : mem h F a (L.map (C.send η))) :
      ∃ d, mem h A d (C.send η) ∧ L.map d = a := by
    change mem h F a (L.map (checkedSet h A η)) at ha
    rw [L.fixed_check η (fixed _ hη)] at ha
    let E := (atomic_equations h (B.P s)).checkMap h F
    obtain ⟨d,hd,rfl⟩ := (E.members (x := η) trivial a).mp ha
    exact ⟨C.send d,C.forward trivial hd,L.fixed_check _ (fixed _ (D.initial.1.1 _ hη _ hd))⟩
  have cover (y c : V) (e : Entry m x y c) : m y (H.level (H.rank x)) := by
    obtain ⟨t,⟨a,b,ha,_,ht⟩,tx⟩ := e
    apply (H.level_spec ..).mpr
    rw [H.ordinal (a := H.rank x) (x := s.val.val) (by rw [s.val.fixed]; exact bound)]
    exact H.trans (H.lower ((ha _).mpr (.inl rfl)))
      (H.trans (H.lower ((ht _).mpr (.inl rfl))) (H.lower tx))
  obtain ⟨Y,img,en⟩ := L.image_of_agree _ x _ rfl cover (fun p v => (agree p v).symm)
  obtain ⟨σ,hσ,hβ,_,reg⟩ := D.cofinal_regular_stages n _ (stage_val D n ▸ bound)
  obtain ⟨i,f,hi,hf,list⟩ := lists s F (H.rank x) ⟨σ,hβ,by rwa [show s.val.val = _ from
    stage_val D n],reg⟩
  obtain ⟨u,g,ou,fg,covers⟩ := en ⟨_,f,Projection.checked_ordinal h F (s.property.2.ord.descend hi),hf,list⟩
  refine reflectPath (modelsZF h F) L.map L.elementary
    (Projection.checked_ordinal h A ok) idx img ou fg covers ?_ step
  intro d hd t ht
  obtain ⟨a,ha,rfl⟩ := (C.members (x := η) trivial d).mp hd
  have small := D.initial.1.1 _ hη _ ha
  change Seq (mem h F) t (L.map (checkedSet h A a)) Y at ht
  rw [L.fixed_check a (fixed a small)] at ht
  exact short n up A F agree L a small (dc a ha) _ _ img t ht

end GroundOrders
end WA0Beeper.Choice.SetForcing
