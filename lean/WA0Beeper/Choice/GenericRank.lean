import WA0Beeper.Choice.GenericZF
import WA0Beeper.Choice.Ranks

/-!
# Arithmetic in a preserved rank of the generic extension

The inclusion of a transitive rank takes an inductive set to an inductive
set, hence the ambient ω is a subset of a set in the rank. Subset closure
puts ω itself in the rank. Twice applying Power Set in the rank gives a
bound for every ordered pair of numbers. We intersect the original
operation graphs with this bound, since they may have irrelevant entries
of arbitrarily high rank.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic CutoffReflection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

variable {A : Type} {r : A → A → Prop} {I : Structure sig}

/-- Extend the checked frame by the same operation graphs, now as sets
in the extension. -/
private def transport {B : Type} {b : B → B → Prop} {F : Numbers r I}
    (C : Checked F b) (H : BasicSets b) : Numbers b I where
  toFrame := C.frame H
  az := F.az
  asuc := F.asuc
  mz := F.mz
  msuc := F.msuc
  add i := C.send (F.add i)
  mul i := C.send (F.mul i)
  addSpec i := ⟨C.functional (C.add i) (F.addSpec i).1,
    fun k => C.entry_map (C.add i) ((F.addSpec i).2 k)⟩
  mulSpec i := ⟨C.functional (C.mul i) (F.mulSpec i).1,
    fun k => C.entry_map (C.mul i) ((F.mulSpec i).2 k)⟩

namespace Restrict

variable {S : Type} [Preorder S] {J : Iteration S} (R : Ranks S) (iso : A ≃ R.V)
  (eiso : ∀ x y, r x y ↔ R.mem (iso x) (iso y))
  {s δ : S} (L : RankLaws R J δ) (lt : R.Reflects J s δ)

include L lt eiso

private theorem down {x y} (hx : R.rank s (iso x)) (hy : r y x) : R.rank s (iso y) :=
  L.transitive (lt_trans lt.choose_spec.1 lt.choose_spec.2.1) hx ((eiso _ _).mp hy)

private theorem subset {x y} (hx : R.rank s (iso x)) (hy : ∀ z, r z y → r z x) :
    R.rank s (iso y) := by
  apply L.subsets lt hx
  intro w hw
  obtain ⟨z,rfl⟩ := iso.surjective w
  exact (eiso z x).mp (hy z ((eiso z y).mpr hw))

private def includeRank (eiso : ∀ x y, r x y ↔ R.mem (iso x) (iso y))
    (L : RankLaws R J δ) (lt : R.Reflects J s δ) : Check (R.inner s) r where
  small _ := True
  down := fun _ _ => trivial
  send x := iso.symm x.val
  inj := fun _ _ e => Subtype.ext (iso.symm.injective e)
  members := by
    intro x _ b
    rw [eiso,Equiv.apply_symm_apply]
    constructor
    · intro hb
      exact ⟨⟨iso b,L.transitive (lt_trans lt.choose_spec.1 lt.choose_spec.2.1) x.property hb⟩,hb,iso.symm_apply_apply b⟩
    · rintro ⟨a,ha,rfl⟩
      rwa [Equiv.apply_symm_apply]

private def project (eiso : ∀ x y, r x y ↔ R.mem (iso x) (iso y))
    (L : RankLaws R J δ) (lt : R.Reflects J s δ) : Check r (R.inner s) := by
  classical
  let defaultPoint : R.At s := ⟨_,(L.inhabited lt).choose_spec⟩
  let send (x : A) : R.At s := if hx : R.rank s (iso x) then ⟨iso x,hx⟩ else defaultPoint
  have val (x : A) (hx : R.rank s (iso x)) : (send x).val = iso x := by simp [send,hx]
  refine ⟨fun x => R.rank s (iso x), down R iso eiso L lt, send, ?_, ?_⟩
  · intro x y hx hy e
    exact iso.injective ((val x hx).symm.trans ((congrArg Subtype.val e).trans (val y hy)))
  · intro x hx b
    change R.mem b.val (send x).val ↔ _
    rw [val x hx]
    constructor
    · intro h
      obtain ⟨a,e⟩ := iso.surjective b.val
      have ha := (eiso a x).mpr (by rwa [e])
      exact ⟨a,ha,Subtype.ext ((val a (down R iso eiso L lt hx ha)).trans e)⟩
    · rintro ⟨a,ha,rfl⟩
      rw [val a (down R iso eiso L lt hx ha)]
      exact (eiso a x).mp ha

private theorem omega (F : Numbers r I) : R.rank s (iso F.omegaSet) := by
  let C := includeRank R iso eiso L lt
  obtain ⟨a,_,⟨z,_,hz,empty⟩,succ⟩ := (R.basicSets s L lt).core .infinity
  have ind : InductiveSet r (C.send a) := by
    refine ⟨⟨C.send z,C.empty trivial (fun x => empty x trivial),C.forward trivial hz⟩,?_⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (C.members trivial _).mp hx
    obtain ⟨y,_,hy,hs⟩ := succ t trivial ht
    exact ⟨C.send y,C.succ trivial trivial (fun u => hs u trivial),C.forward trivial hy⟩
  have inside : R.rank s (iso (C.send a)) := by
    change R.rank s (iso (iso.symm a.val))
    rw [Equiv.apply_symm_apply]
    exact a.property
  apply subset R iso eiso L lt inside
  intro x hx
  exact (NumberCalibration.domain_spec F.toFrame x).mpr ((F.omegaMembers x).mp hx) _ ind

private theorem upper {x} (hx : R.rank s (iso x)) :
    ∃ y, R.rank s (iso y) ∧ ∀ z, (∀ u, r u z → r u x) → r z y := by
  let a : R.At s := ⟨iso x,hx⟩
  obtain ⟨b,_,hb⟩ := (R.basicSets s L lt).core .powerSet a trivial
  refine ⟨iso.symm b.val,by rw [Equiv.apply_symm_apply]; exact b.property,?_⟩
  intro z sub
  let c : R.At s := ⟨iso z,subset R iso eiso L lt hx sub⟩
  rw [eiso,Equiv.apply_symm_apply]
  apply (hb c trivial).mpr
  intro w _ hw
  obtain ⟨u,hu⟩ := iso.surjective w.val
  have uz : r u z := (eiso _ _).mpr (by rw [hu]; exact hw)
  change R.mem w.val (iso x)
  rw [← hu]
  exact (eiso u x).mp (sub u uz)

private theorem trim (H : BasicSets r) (F : Numbers r I)
    (f : I.Carrier N → I.Carrier N) (g : A)
    (spec : Functional r g ∧ ∀ i, Entry r g (F.name i) (F.name (f i))) :
    ∃ b, R.rank s (iso b) ∧ Functional r b ∧ ∀ i, Entry r b (F.name i) (F.name (f i)) := by
  obtain ⟨p,hp,U⟩ := upper R iso eiso L lt (omega R iso eiso L lt F)
  obtain ⟨q,hq,W⟩ := upper R iso eiso L lt hp
  obtain ⟨b,hb⟩ := H.sep (n := 1) (.mem 0 1) (fun _ => g) q
  have inter (x) : r x b ↔ r x q ∧ r x g := hb x
  have preserve {x y} : Entry r b x y → Entry r g x y :=
    fun ⟨t,ht,h⟩ => ⟨t,ht,((inter t).mp h).2⟩
  refine ⟨b,subset R iso eiso L lt hq (fun x h => ((inter x).mp h).1),
    fun x y z h k => spec.1 x y z (preserve h) (preserve k),?_⟩
  intro i
  obtain ⟨t,ht,hg⟩ := spec.2 i
  refine ⟨t,ht,(inter t).mpr ⟨W t ?_,hg⟩⟩
  obtain ⟨u,v,hu,hv,ht⟩ := ht
  intro w hw
  apply U w
  intro z hz
  apply (F.omegaMembers z).mpr
  rcases (ht _).mp hw with rfl | rfl
  · exact ⟨i, ((hu _).mp hz).elim id id⟩
  · exact ((hv _).mp hz).elim (fun e => ⟨i,e⟩) (fun e => ⟨f i,e⟩)

theorem checked (H : BasicSets r) (F : Numbers r I) :
    ∃ B : Numbers r I, Nonempty (Checked B (R.inner s)) := by
  have a i := trim R iso eiso L lt H F (plus I i) (F.add i) (F.addSpec i)
  have b i := trim R iso eiso L lt H F (times I i) (F.mul i) (F.mulSpec i)
  let B : Numbers r I := {
    F with
    add := fun i => (a i).choose
    mul := fun i => (b i).choose
    addSpec := fun i => (a i).choose_spec.2
    mulSpec := fun i => (b i).choose_spec.2
  }
  exact ⟨B,⟨⟨project R iso eiso L lt,omega R iso eiso L lt F,
    fun i => (a i).choose_spec.1,fun i => (b i).choose_spec.1⟩⟩⟩

end Restrict

variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}

/-- Any transitive, subset-closed rank satisfying the displayed rank laws
in the generic extension retains the arithmetic of the ground model. -/
theorem rank_arithmetic (h : SatisfiesZFWA0 m j) (G : P.Generic) {S : Type} [Preorder S] {J : Iteration S}
    (R : Ranks S) (iso : Obj h G ≃ R.V)
    (eiso : ∀ x y, mem h G x y ↔ R.mem (iso x) (iso y))
    {s δ : S} (laws : RankLaws R J δ) (lt : R.Reflects J s δ)
    (e : Sentence sig) (ok : Arithmetic e) :
    SetArithmetic.Holds m (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 ↔
      Eval Eq R.mem (R.rank s) (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 := by
  obtain ⟨I,⟨F⟩⟩ := (WA0Beeper.Theory.omegaOfZF h).numbers h
  let H := (modelsZF h G).toBasicSets
  obtain ⟨B,⟨C⟩⟩ := Restrict.checked R iso eiso laws lt H (transport (checked h G F) H)
  exact (arithmetic h G e ok).trans
    ((C.arithmetic (R.basicSets s laws lt) e ok).trans (R.sentence s _))

end WA0Beeper.Choice.SetForcing.Extension
