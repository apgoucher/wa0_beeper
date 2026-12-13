import WA0Beeper.Choice.Ground
import WA0Beeper.Choice.Check

/-!
# Arithmetic in the cofinal ground cut

The chosen operation graphs in the ambient model might have extra
entries outside ω. Intersecting them with P(P(ω)) retains every required
Kuratowski pair and ensures the resulting graphs belong to W. This allows
the two arithmetic interpretations to use exactly the same number domain.
-/

noncomputable section
namespace WA0Beeper.Choice.CriticalRank
open YesMetaZFC.Logic FirstOrder
open LaverWA0 VonNeumannArithmetic
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

variable {V : Type} {m : V → V → Prop} {j : V → V} (C : CriticalRank m j)
  {I : Structure sig} (F : Numbers m I)

theorem omega_live : C.live F.omegaSet := by
  obtain ⟨a,ha,⟨z,hz,empty⟩,succ⟩ := C.infinity
  have inductiveSet : InductiveSet m a := by
    refine ⟨⟨z,empty,hz⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,hs⟩ := succ x hx
    exact ⟨y,hs,hy⟩
  apply C.subset_live (x := a) ⟨0,ha⟩
  intro x hx
  exact (NumberCalibration.domain_spec F.toFrame x).mpr ((F.omegaMembers _).mp hx) a inductiveSet

private theorem power {x} (hx : C.live x) :
    ∃ p, C.live p ∧ ∀ y, m y p ↔ ∀ z, m z y → m z x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨p,_,hp⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (C.ambient.core .powerSet) x trivial
  refine ⟨p, ⟨i+1,C.subsets_cut _ (C.higher_stage i) ?_⟩, ?_⟩
  · intro y hy
    exact C.subsets_cut i hi (fun z => (hp y trivial).mp hy z trivial)
  · intro y
    exact (hp y trivial).trans ⟨fun h z => h z trivial,fun h z _ => h z⟩

private theorem trim (f : I.Carrier N → I.Carrier N) (g : V)
    (spec : Functional m g ∧ ∀ i, Entry m g (F.name i) (F.name (f i))) :
    ∃ b, C.live b ∧ Functional m b ∧ ∀ i, Entry m b (F.name i) (F.name (f i)) := by
  obtain ⟨p,hp,P⟩ := C.power (C.omega_live F)
  obtain ⟨q,hq,Q⟩ := C.power hp
  obtain ⟨b,hb⟩ := C.ambient.separation (n := 1) (.mem 0 1) (fun _ => g) q
  have inter (x : V) : m x b ↔ m x q ∧ m x g := hb x
  have sub {x y} : Entry m b x y → Entry m g x y :=
    fun ⟨t,ht,h⟩ => ⟨t,ht,((inter t).mp h).2⟩
  refine ⟨b,C.subset_live hq (fun x h => ((inter x).mp h).1),
    fun x y z h k => spec.1 x y z (sub h) (sub k),?_⟩
  intro i
  obtain ⟨t,ht,hg⟩ := spec.2 i
  refine ⟨t,ht,(inter t).mpr ⟨(Q t).mpr ?_,hg⟩⟩
  obtain ⟨u,v,hu,hv,ht⟩ := ht
  intro w hw
  apply (P w).mpr
  intro z hz
  apply (F.omegaMembers z).mpr
  rcases (ht _).mp hw with rfl | rfl
  · exact ⟨i, ((hu _).mp hz).elim id id⟩
  · exact ((hv _).mp hz).elim (fun e => ⟨i,e⟩) (fun e => ⟨f i,e⟩)

/-- Inclusion into the subtype, totalized arbitrarily outside W. -/
private def inclusion : Check m C.mem := by
  classical
  let send (x : V) : C.W := if h : C.live x then ⟨x,h⟩ else ⟨C.level,1,C.higher⟩
  have val (x : V) (h : C.live x) : (send x).val = x := by simp [send,h]
  refine ⟨C.live,C.below_live,send,?_,?_⟩
  · intro x y hx hy e
    exact (val x hx).symm.trans ((congrArg Subtype.val e).trans (val y hy))
  · intro x hx b
    change m b.val (send x).val ↔ _
    rw [val x hx]
    constructor
    · intro h
      exact ⟨b.val,h,Subtype.ext (val b.val b.property)⟩
    · rintro ⟨a,h,rfl⟩
      rwa [val a (C.below_live hx h)]

include F in
private theorem checked : ∃ G : Numbers m I, Nonempty (Checked G C.mem) := by
  have a (i : I.Carrier N) := C.trim F (plus I i) (F.add i) (F.addSpec i)
  have b (i : I.Carrier N) := C.trim F (times I i) (F.mul i) (F.mulSpec i)
  let G : Numbers m I := {
    F with
    add := fun i => (a i).choose
    mul := fun i => (b i).choose
    addSpec := fun i => (a i).choose_spec.2
    mulSpec := fun i => (b i).choose_spec.2
  }
  exact ⟨G, ⟨⟨C.inclusion,C.omega_live F,fun i => (a i).choose_spec.1,
    fun i => (b i).choose_spec.1⟩⟩⟩

private theorem basics : BasicSets C.mem where
  core p := (PureZFCore.sentence_spec _ _ _ _ _).mp (C.core p)
  sep := C.separation

/-- A presentation of exactly the same numerical structure inside W. -/
def numbers : Numbers C.mem I := by
  let G := (C.checked F).choose
  let D : Checked G C.mem := Classical.choice (C.checked F).choose_spec
  exact {
    D.frame C.basics with
    az := G.az
    asuc := G.asuc
    mz := G.mz
    msuc := G.msuc
    add := fun i => D.send (G.add i)
    mul := fun i => D.send (G.mul i)
    addSpec := fun i => ⟨D.functional (D.add i) (G.addSpec i).1,
      fun k => D.entry_map (D.add i) ((G.addSpec i).2 k)⟩
    mulSpec := fun i => ⟨D.functional (D.mul i) (G.mulSpec i).1,
      fun k => D.entry_map (D.mul i) ((G.mulSpec i).2 k)⟩
  }

include F in
theorem arithmetic (e : Sentence sig) (arith : Arithmetic e) :
    SetArithmetic.Holds m (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 ↔
    SetArithmetic.Holds C.mem (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 :=
  (SetArithmetic.sentence_spec F.presentation e arith).trans
    (SetArithmetic.sentence_spec (C.numbers F).presentation e arith).symm

end WA0Beeper.Choice.CriticalRank
