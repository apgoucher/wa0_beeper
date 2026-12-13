import WA0Beeper.Choice.Check
import WA0Beeper.Theory.Recursion

/-!
# Arithmetic presentations from the axioms

Use the actual elements of the model's ω as the number sort. Two uses of
internal recursion give addition and multiplication. For the second one
we first verify the pure graph formula for addition, so the step is a pure
set-theoretic formula, with the multiplicand as parameter.
-/

noncomputable section

namespace WA0Beeper.Theory.Omega
open YesMetaZFC.Logic FirstOrder
open LaverWA0 HereditaryModel VonNeumannArithmetic NumberCalibration
open SetArithmetic (Holds three)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open WA0Beeper.Choice (Numbers BasicSets)

variable {V : Type} {m : V → V → Prop} {j : V → V}
variable (O : Omega m) (h : SatisfiesZFWA0 m j)

private abbrev carrier : Item1StructuralExample.SortName → Type
  | .num => O.Elem
  | .set => Unit

/-- The second sort is irrelevant to first-order arithmetic. -/
def interpretation (add mul : O.Elem → O.Elem → O.Elem) : Structure sig where
  Carrier := O.carrier
  nonempty | .num => ⟨O.z⟩ | .set => ⟨()⟩
  funcInterp
    | .zero, .nil => O.z
    | .succ, .cons x .nil => O.next x
    | .add, .cons x (.cons y .nil) => add x y
    | .mul, .cons x (.cons y .nil) => mul x y
  relInterp _ _ := False

private def frame (h : SatisfiesZFWA0 m j) (add mul : O.Elem → O.Elem → O.Elem) :
    Frame m (O.interpretation add mul) where
  name x := (x : O.Elem).val
  injective := fun _ _ e => Subtype.ext e
  predecessor := O.cases
  empty := O.empty
  successor i := O.successor (i : O.Elem).val
  covered i x hx := ⟨⟨x,O.covered _ (i : O.Elem).property _ hx⟩,rfl⟩
  transitive i := O.transitive _ (i : O.Elem).property
  extensional := by
    intro a b eq
    exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
      a trivial b trivial fun z _ => eq z
  foundation := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
  omegaSet := O.omegaSet
  omegaMembers x := ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨i,e⟩ => e.symm ▸ (i : O.Elem).property⟩
  difference a := h.separation (n := 1) (.imp (.mem 0 1) .bot) (fun _ => a) O.omegaSet
  disagree := by
    intro i g f
    have basic : BasicSets m :=
      ⟨fun ax => (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core ax),h.separation⟩
    obtain ⟨b,hb⟩ := basic.disagree (O.succ (i : O.Elem).val) g f
    exact ⟨b,fun x => (hb x).trans (and_congr ((O.successor _ x).trans or_comm) Iff.rfl)⟩

include h O in
theorem numbers :
    ∃ I : Structure.{0,0,0,0} sig, Nonempty (Numbers m I) := by
  have ext {x y} (hx : ∀ z, m z x ↔ m z y) : x = y :=
    ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
      _ trivial _ trivial (fun z _ => hx z)
  have suc (x y : O.Elem) : Holds m (VonNeumannArithmetic.successor 0 1) (three x.val y.val O.zero) ↔ O.next x = y := by
    rw [eval_succ]
    change Succ m x.val y.val ↔ _
    exact ⟨fun e => Subtype.ext (ext fun z => (O.successor x.val z).trans (e z).symm),
      fun eq => eq ▸ O.successor x.val⟩
  let plusData := fun i => O.recursion h i O.next _ _ suc
  let a := fun i => (plusData i).choose
  let add := fun i => (plusData i).choose_spec.choose
  have ha (i) := (plusData i).choose_spec.choose_spec
  let F := O.frame h add add
  have plusStep (i x y : O.Elem) : Holds m (VonNeumannArithmetic.plus 0 2 1)
      (three x.val y.val i.val) ↔ add x i = y := by
    rw [eval_sum]
    change Sum m x.val i.val y.val ↔ _
    have it : Iterates m Eq (fun _ => Succ m) x.val i.val y.val ↔ y.val = (add x i).val := by
      apply iterate_spec F Eq (fun _ => Succ m) x.val (add x) ⟨a x,(ha x).1,(ha x).2.1⟩ _ _ i
      · intro z
        change x.val = z ↔ z = (add x O.z).val
        rw [show add x O.z = x from (ha x).2.2.1]
        exact eq_comm
      · intro k z
        change Succ m (add x k).val z ↔ z = (add x (O.next k)).val
        rw [show add x (O.next k) = O.next (add x k) from (ha x).2.2.2 k]
        exact succ_spec F (add x k) z
    exact ⟨fun h' => Subtype.ext (it.mp h'.2.2.2).symm,fun e =>
      ⟨(O.omegaMembers _).mp x.property,(O.omegaMembers _).mp i.property,
       (O.omegaMembers _).mp y.property,it.mpr (congrArg Subtype.val e.symm)⟩⟩
  let mulData := fun i => O.recursion h O.z (fun x => add x i) _ _ (plusStep i)
  let b := fun i => (mulData i).choose
  let mul := fun i => (mulData i).choose_spec.choose
  have hb (i) := (mulData i).choose_spec.choose_spec
  exact ⟨O.interpretation add mul, ⟨{
    toFrame := O.frame h add mul
    az := fun i => (ha i).2.2.1
    asuc := fun i => (ha i).2.2.2
    mz := fun i => (hb i).2.2.1
    msuc := fun i => (hb i).2.2.2
    add := a
    mul := b
    addSpec := fun i => ⟨(ha i).1,(ha i).2.1⟩
    mulSpec := fun i => ⟨(hb i).1,(hb i).2.1⟩
  }⟩⟩

end WA0Beeper.Theory.Omega
