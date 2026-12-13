import WA0Beeper.Embeddings.TraceAlgebra
import WA0Beeper.Embeddings.LocalMinimum
import WA0Beeper.DoughertyJechModel
import WA0Beeper.Arithmetic.Internal

/-!
# Local embeddings suffice for the internal Laver table

Only a sequence of traces is iterated internally. A trace of a positive
power may be realized by different graphs at different heights. Collection
gives one height above which none of the shorter order types occurs. The
local comparison of charts then forces a return to the identity trace.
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

def Traces (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) (g x : V) :=
  ∀ w, m w x ↔ m w (cut h H k).t ∧ RankCut.Reads m g w

/-- The part of elementarity used to compare two successive graphs.
Here δ is a level below the cutoff that the first graph moves across it. -/
def Transfers (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) (g g' : V) :=
  let R := algebra h H
  let γ := cutoff h H k
  let L := level h H k
  let a := Map.original h H
  ∃ δ < γ, ∀ β < γ, ∀ c, R.inLevel γ c → R.Chart L.pair (R.graph a δ) δ β c →
    ∃ β' : Ordinal h H, β' ∈ R.values γ g ∧ ∃ d, R.applies g c d ∧ R.Chart L.pair g' γ β' d

/-- T α g asserts that g admits an extension through the specified height.
The height change itself need not be internally definable. -/
structure LocalSystem (A : TraceAlgebra h H k) where
  T : Ordinal h H → V → Prop
  definable : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
    Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g
  start : Ordinal h H
  original : ∀ α, start ≤ α → T α ((Map.original h H).graph (cutoff h H k))
  down : ∀ α δ g, start ≤ α → α ≤ δ → T δ g → T α g
  step : Ordinal h H → Ordinal h H
  high : ∀ α, start ≤ α → start ≤ step α
  transfer : ∀ α g x, start ≤ α → T (step α) g → m x A.carrier →
    Traces h H k g x → x ≠ identity h H k →
    ∃ g', T α g' ∧ Traces h H k g' (A.op x (generator h H k)) ∧ Transfers h H k g g'

namespace LocalSystem
variable {A : TraceAlgebra h H k} (S : LocalSystem A) {F : Numbers m I}

include S in
theorem returns (P : InternalCycle.Powers h F A.Elem)
    (op : P.op = A.mul) (zero : P.id = A.start) (gen : P.gen = A.base)
    (p : V) (read : ∀ i : N h F, ∀ y, Entry m p (F.name i) y ↔ y = (P.pow i).val) :
    ∃ i, 0 < i ∧ P.pow i = P.id := by
  by_contra none
  let D := realization h H
  let γ := cutoff h H k
  let L := level h H k
  let a := Map.original h H
  let C (g : V) := D.localCollapse h γ g
  have one : P.pow (Model.succ 0) = A.base := by rw [P.step,P.zero,P.left,gen]
  apply no_local_descent h H F S.T (fun g => (C g).length) p (cut h H k).t
    S.definable (D.localOrders h L) S.start (a.graph γ) _ S.down S.step S.high
  · rintro α g ge ⟨valid,i,x,hi,ne,entry,tr⟩
    obtain ⟨n,rfl⟩ : ∃ n : N h F, i = F.name n := (F.omegaMembers i).mp hi
    obtain rfl := (read n x).mp entry
    have pos : 0 < (n : N h F) := Model.pos_of_ne_zero (fun e => ne (congrArg F.name e))
    have nz : (P.pow n).val ≠ identity h H k := by
      intro eq
      exact none ⟨n,pos,by rw [zero]; exact Subtype.ext eq⟩
    obtain ⟨g',valid',shift,δ,lt,move⟩ :=
      S.transfer α g _ ge valid (P.pow n).property tr nz
    refine ⟨g',L.localDrop a lt (C g) (C g') move,valid',F.name (Model.succ n),_,
      (F.omegaMembers _).mpr ⟨_,rfl⟩,fun e => Model.succ_ne_zero n (F.injective e),
      (read _ _).mpr rfl,?_⟩
    rw [P.step,op,gen]
    exact shift
  · intro α ge
    refine ⟨S.original α ge,F.name (Model.succ (0 : N h F)),_,
      (F.omegaMembers _).mpr ⟨_,rfl⟩,fun e => Model.succ_ne_zero _ (F.injective e),
      (read _ _).mpr rfl,?_⟩
    rw [one]
    exact (cut h H k).mem h a

theorem witness {K : Nat} {A : TraceAlgebra h H (K+1)}
    (S : LocalSystem A) (pos : 0 < K) : HasInternalWitness m K := by
  obtain ⟨I,⟨F⟩⟩ := (Theory.omegaOfZF h).numbers h
  obtain ⟨P,op,zero,gen,p,read⟩ := A.iterate F
  have alive : (LDTerm.comb K).eval P.op P.gen ≠ P.id := by
    rw [op,gen,zero,ne_eq,A.test]
    unfold cutoff
    rw [Function.iterate_succ_apply]
    let a := Map.original h H
    exact not_le_of_gt ((a.strict.iterate K)
      (lt_of_le_of_ne (a.inflationary _) (Ne.symm a.moves_cr)))
  have high : (LDTerm.comb (K+1)).eval P.op P.gen = P.id := by
    rw [op,gen,zero,A.test]
  obtain ⟨c,valid,nonzero⟩ := P.table (S.returns P op zero gen p read) K pos alive high
  exact ⟨I,⟨F.presentation⟩,modelNumberSystem h F,c,valid,nonzero⟩

end LocalSystem
end WA0Beeper.DoughertyJech.Embeddings
