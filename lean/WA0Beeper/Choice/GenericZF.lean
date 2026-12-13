import WA0Beeper.Choice.QuotientSchemas
import WA0Beeper.Theory.Presentation

/-!
# The generic quotient satisfies ZF and preserves arithmetic

The only remaining axiom requiring an induction is Foundation. If some
condition forces that a set has no minimal member, no stronger condition
can force any name into the set. The proof is an internal induction on
names, so it also works for externally ill-founded ground models.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two three rename holds_rename)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The pure ZF fragment in the same Collection presentation as WA₀. -/
structure ModelsZF (m : V → V → Prop) : Prop extends BasicSets m where
  collection : ∀ {r} (φ : HF.Formula (r+2)) (x : V) (ρ : Fin r → V),
    (∀ y, m y x → ∃ z, Holds m φ (Fin.cases z (Fin.cases y ρ))) →
    ∃ a, ∀ y, m y x → ∃ z, m z a ∧ Holds m φ (Fin.cases z (Fin.cases y ρ))

namespace Extension
variable {P : Order m} (h : SatisfiesZFWA0 m j) (G : P.Generic)

private def noMinimum : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (.imp (.all (.imp (.mem 0 1) (.imp (.mem 0 2) .bot))) .bot))

include h in
private theorem no_member (P : Order m) :
    ∀ u a p, P.Valid p → atomic.Forces P noMinimum (fun _ => a) p → ¬atomic.Member P p u a := by
  -- In the innermost formula the slots are [p,a,u,carrier,relation].
  let φ : HF.Formula 3 := .all (.all (.imp (.mem 0 3)
    (.imp (atomic.translate noMinimum 0 3 4 (fun _ => 1))
      (.imp (rename (Atomic.five 0 2 1 3 4) atomic.member) .bot))))
  apply Atomic.nameInduction h φ P.carrier P.relation
  · intro u
    rw [eval_all]
    apply forall_congr'
    intro a
    rw [eval_all]
    apply forall_congr'
    intro p
    rw [eval_imp,eval_mem,eval_imp,atomic.translate_spec P _ _ _ _ _ _ rfl rfl,eval_imp,
      holds_rename,Atomic.mapFive]
    rfl
  intro u ih a p hp bad ua
  have eq := atomic_equations h P
  have L := laws h P
  -- No name can be forced to belong both to u and to a. Otherwise a
  -- stronger condition identifies it with a direct child of u.
  apply bad u p (P.self hp) ua p (P.self hp)
  intro v q qp vu r rq va
  have vu' := L.mem_mono _ _ qp.1 rq vu
  obtain ⟨s,sr,w,⟨d,wd,_⟩,vw⟩ := (eq.member rq.1 _ _).mp vu' r (P.self rq.1)
  have wa : atomic.Member P s w a := (L.congr s sr.1 vw ((L.equivalence s sr.1).refl a)).mp
    (L.mem_mono _ _ rq.1 sr va)
  have sp := P.lower hp (P.lower qp.1 sr rq) qp
  exact ih w d wd a s sr.1 (L.descend noMinimum _ hp sp bad) wa

theorem foundation (x : Obj h G) (nonempty : ∃ y, mem h G y x) :
    ∃ y, mem h G y x ∧ ∀ z, mem h G z x → ¬mem h G z y := by
  obtain ⟨a,rfl⟩ := rep h G x
  obtain ⟨y,hy⟩ := nonempty
  obtain ⟨u,rfl⟩ := rep h G y
  by_contra fail
  have bad : Holds (mem h G) noMinimum (val h G ∘ (fun _ => a)) :=
    fun t _ ht disjoint => fail ⟨t,ht,fun z hz zt => disjoint z trivial zt hz⟩
  obtain ⟨p,hp,hp'⟩ := ((laws h P).truth G h _ _).mp bad
  obtain ⟨q,hq,hq'⟩ := ((laws h P).obj_mem G _ _).mp hy
  obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
  exact no_member h P u a r (G.valid hr)
    ((laws h P).descend noMinimum _ (G.valid hp) rp hp')
    ((laws h P).mem_mono _ _ (G.valid hq) rq hq')

/-- The check of the original ω is inductive. -/
theorem infinity : ∃ a, InductiveSet (mem h G) a := by
  let C := (atomic_equations h P).checkMap h G
  let O := omegaOfZF h
  refine ⟨C.send O.omegaSet,⟨C.send O.zero,C.empty trivial O.empty,C.forward trivial O.zero_mem⟩,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (C.members trivial _).mp hx
  exact ⟨C.send (O.succ u), C.succ trivial trivial (O.successor u),C.forward trivial (O.succ_mem u hu)⟩

theorem core (a : PureZFCore.Axiom) : PureZFCore.Law Eq (mem h G) (fun _ => True) a := by
  cases a with
  | extensionality =>
    intro x _ y _ e
    exact extensional h G (fun z => e z trivial)
  | pairing =>
    intro x _ y _
    obtain ⟨p,hp⟩ := pairing h G x y
    exact ⟨p,trivial,fun z _ => hp z⟩
  | union =>
    intro x _
    obtain ⟨a,ha⟩ := union h G x
    exact ⟨a,trivial,fun z _ => (ha z).trans
      ⟨fun ⟨v,hv,hz⟩ => ⟨v,trivial,hv,hz⟩,fun ⟨v,_,hv,hz⟩ => ⟨v,hv,hz⟩⟩⟩
  | powerSet =>
    intro x _
    obtain ⟨a,ha⟩ := powerSet h G x
    exact ⟨a,trivial,fun y _ => (ha y).trans
      ⟨fun e z _ => e z,fun e z => e z trivial⟩⟩
  | infinity =>
    obtain ⟨a,⟨z,empty,hz⟩,succ⟩ := infinity h G
    refine ⟨a,trivial,⟨z,trivial,hz,fun v _ => empty v⟩,?_⟩
    intro x _ hx
    obtain ⟨y,k,hy⟩ := succ x hx
    exact ⟨y,trivial,hy,fun v _ => k v⟩
  | foundation =>
    rintro x _ ⟨v,_,hv⟩
    obtain ⟨y,hy,minimal⟩ := foundation h G x ⟨v,hv⟩
    exact ⟨y,trivial,hy,fun z _ => minimal z⟩

/-- The extension satisfies every pure axiom, including both schemes. -/
theorem modelsZF : ModelsZF (mem h G) where
  core := core h G
  sep := separation h G
  collection := collection h G

def checked {I : Structure sig} (F : Numbers m I) : Checked F (mem h G) where
  toCheck := (atomic_equations h P).checkMap h G
  omega := trivial
  add _ := trivial
  mul _ := trivial

/-- No standardness assumption on the numbers of the original model. -/
theorem arithmetic (e : Sentence sig) (ok : Item1IntrinsicArithmeticLeaves.Arithmetic e) :
    Holds m (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 ↔
    Holds (mem h G) (SetArithmetic.sentence ArithmeticPath.canonical e) Fin.elim0 := by
  obtain ⟨I,⟨F⟩⟩ := (omegaOfZF h).numbers h
  exact (checked h G F).arithmetic (modelsZF h G).toBasicSets e ok

end Extension
end WA0Beeper.Choice.SetForcing
