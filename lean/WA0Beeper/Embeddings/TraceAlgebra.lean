import WA0Beeper.Embeddings.Sequence
import WA0Beeper.Embeddings.Iteration
import WA0Beeper.DoughertyJechCycle

/-!
# Iterating the trace operation alone

For the arithmetic argument the carrier can be a set of traces of
partial maps. It need not consist entirely of traces of full embeddings.
Right combs of standard depth can still be evaluated using the original
embedding. The left powers are obtained by ordinary set recursion.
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

def cut (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :
    RankCut m (algebra h H) (cutoff h H k) :=
  (realization h H).cut h (Map.original h H) k

def generator (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :=
  (cut h H k).trace h (Map.original h H)

def comb (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :=
  (LDTerm.comb k).eval (algebra h H).op (Map.original h H)

def identity (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :=
  (cut h H k).trace h (comb h H k)

theorem comb_cr (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :
    (algebra h H).cr (comb h H k) = cutoff h H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (algebra h H).cr ((algebra h H).op (Map.original h H) (comb h H k)) = _
    rw [RankEmbeddings.cr_op,ih,cutoff,cutoff,Function.iterate_succ_apply']
    rfl

structure TraceAlgebra (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) where
  carrier : V
  gen : m (generator h H k) carrier
  unit : m (identity h H k) carrier
  op : V → V → V
  closed : ∀ {x y}, m x carrier → m y carrier → m (op x y) carrier
  spec : ∀ x y z, m x carrier → m y carrier → m z carrier →
    (Holds m RankCut.operationFormula (three x y z) ↔ op x y = z)
  ld : ∀ {x y z}, m x carrier → m y carrier → m z carrier →
    op (op x y) (op x z) = op x (op y z)
  left : ∀ {x}, m x carrier → op (identity h H k) x = x
  right : ∀ {x}, m x carrier → op x (identity h H k) = identity h H k

namespace TraceAlgebra
variable (A : TraceAlgebra h H k)

abbrev Elem := {x // m x A.carrier}

def mul (x y : A.Elem) : A.Elem := ⟨_,A.closed x.property y.property⟩

def start : A.Elem := ⟨_,A.unit⟩
def base : A.Elem := ⟨_,A.gen⟩

theorem eval (n : Nat) :
    ((LDTerm.comb n).eval A.mul A.base).val = (cut h H k).trace h (comb h H n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := Map.original h H
    let b := (LDTerm.comb n).eval A.mul A.base
    let z := A.mul A.base b
    have eq := (A.spec _ _ _ A.gen b.property z.property).mpr rfl
    change Holds m RankCut.operationFormula (three _ b.val z.val) at eq
    have hb : b.val = (cut h H k).trace h (comb h H n) := ih
    rw [hb] at eq
    exact ((RankCut.operation_spec (cut h H k) h a (comb h H n) z.val).mp eq).symm

theorem test (n : Nat) :
    (LDTerm.comb n).eval A.mul A.base = A.start ↔ cutoff h H k ≤ cutoff h H n := by
  rw [← comb_cr h H n]
  have high : cutoff h H k ≤ (algebra h H).cr (comb h H k) := (comb_cr h H k).ge
  rw [← (cut h H k).high h high,← A.eval]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

theorem iterate (F : Numbers m I) :
    ∃ P : InternalCycle.Powers h F A.Elem, P.op = A.mul ∧ P.id = A.start ∧ P.gen = A.base ∧
      ∃ p, ∀ i : N h F, ∀ y, Entry m p (F.name i) y ↔ y = (P.pow i).val := by
  let f (x : V) := A.op x (generator h H k)
  let q : HF.Formula 3 := rename (three 0 2 1) RankCut.operationFormula
  have defn (x y : V) (hx : m x A.carrier) (hy : m y A.carrier) :
      Holds m q (three x y (generator h H k)) ↔ f x = y := by
    unfold q
    rw [holds_rename]
    have e : three x y (generator h H k) ∘ three 0 2 1 = three x (generator h H k) y :=
      funext fun i => Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) i
    rw [e]
    exact A.spec _ _ _ hx A.gen hy
  obtain ⟨p,s,inside,zero,next,graph⟩ := iteration h F A.carrier _ A.unit f
    (fun x hx => A.closed hx A.gen) (n := 1) q (fun _ => generator h H k) defn
  let pow (i : N h F) : A.Elem := ⟨_,inside i⟩
  have spec (x y z : A.Elem) :
      Holds m RankCut.operationFormula (three x.val y.val z.val) ↔ A.mul x y = z :=
    (A.spec _ _ _ x.property y.property z.property).trans
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have g := Model.powerGraph h F A.mul pow Subtype.val p graph
    (n := 0) RankCut.operationFormula Fin.elim0 (by
      intro x y z
      have e : Fin.cases x.val (Fin.cases y.val (Fin.cases z.val Fin.elim0)) = three x.val y.val z.val :=
        funext fun i => Fin.cases rfl (fun l => Fin.cases rfl
          (fun u => Fin.cases rfl (fun w => w.elim0) u) l) i
      rw [e]
      exact spec x y z)
  exact ⟨⟨A.mul,fun x y z => Subtype.ext (A.ld x.property y.property z.property).symm,
    A.start,fun x => Subtype.ext (A.left x.property),fun x => Subtype.ext (A.right x.property),
    A.base,pow,Subtype.ext zero,fun i => Subtype.ext (next i),g⟩,rfl,rfl,rfl,p,graph⟩

end TraceAlgebra
end WA0Beeper.DoughertyJech.Embeddings
