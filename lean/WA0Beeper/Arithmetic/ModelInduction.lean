import WA0Beeper.Arithmetic.Bounded
import WA0Beeper.Choice.Check
import WA0Beeper.Theory.Omega
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Arithmetic induction in a possibly nonstandard number sort

For induction we require a definition of the predicate by a pure formula
with parameters. Separation produces the set of counterexamples in the
given model. Foundation and the predecessor axiom then give induction.
-/

namespace WA0Beeper.Arithmetic.Model

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open SetArithmetic (Holds)
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

abbrev ns := Item1IntrinsicQuantified.N

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}

/-- Type synonym to keep the operations and order local to this presentation. -/
def N (_h : SatisfiesZFWA0 m j) (_F : Numbers m I) := Number I

variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

instance : Zero (N h F) := ⟨Number.zero I⟩
instance : One (N h F) := ⟨Number.succ I (Number.zero I)⟩
instance : Add (N h F) := ⟨Number.add I⟩
instance : Mul (N h F) := ⟨Number.mul I⟩
instance : LT (N h F) := ⟨fun x y => m (F.name x) (F.name y)⟩
instance : LE (N h F) := ⟨fun x y => x < y ∨ x = y⟩

def succ (x : N h F) : N h F := Number.succ I x

theorem cases (x : N h F) : x = 0 ∨ ∃ y, x = succ y := F.predecessor x

theorem succ_ne_zero (x : N h F) : succ x ≠ 0 := by
  intro e
  have mem : m (F.name x) (F.name (succ x)) := (F.successor x _).mpr (Or.inr rfl)
  rw [e] at mem
  exact F.empty _ mem

theorem lt_succ (x y : N h F) : x < succ y ↔ x ≤ y := by
  change m (F.name x) (F.name (succ y)) ↔ (x < y ∨ x = y)
  exact (F.successor y _).trans (or_congr Iff.rfl F.injective.eq_iff)

theorem asymm {x y : N h F} (xy : x < y) : ¬ y < x :=
  (WA0Beeper.Theory.omegaOfZF h).asymmetric _ _ xy

theorem succ_inj {x y : N h F} (e : succ x = succ y) : x = y := by
  have hx : x < succ x := (lt_succ ..).mpr (Or.inr rfl)
  have hy : y < succ y := (lt_succ ..).mpr (Or.inr rfl)
  rw [e] at hx
  rw [← e] at hy
  rcases (lt_succ ..).mp hx with xy|eq
  · rcases (lt_succ ..).mp hy with yx|eq
    · exact (asymm xy yx).elim
    · exact eq.symm
  · exact eq

variable (h F)

/-- Induction over every pure set predicate on the internal number names.
The extra parameters in ρ may be arbitrary sets in the model. -/
theorem induct {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V)
    (P : N h F → Prop)
    (spec : ∀ x : N h F, Holds m φ (Fin.cases (F.name x) ρ) ↔ P x)
    (base : P 0) (step : ∀ x, P x → P (succ x)) : ∀ x, P x := by
  obtain ⟨b,hb⟩ := h.separation (.imp φ .bot) ρ F.omegaSet
  have bad (x : N h F) : m (F.name x) b ↔ ¬ P x :=
    (hb _).trans ((and_congr Iff.rfl (not_congr (spec x))).trans
      ⟨And.right,fun hx => ⟨(F.omegaMembers _).mpr ⟨x,rfl⟩,hx⟩⟩)
  intro x
  by_contra fail
  obtain ⟨u,_,hu,minimal⟩ := F.foundation b trivial ⟨_,trivial,(bad x).mpr fail⟩
  obtain ⟨i,rfl⟩ := (F.omegaMembers u).mp ((hb u).mp hu).1
  apply (bad i).mp hu
  rcases cases (h := h) (F := F) i with rfl | ⟨y,rfl⟩
  · exact base
  · apply step
    by_contra no
    exact minimal _ trivial ((bad y).mpr no) ((F.successor y _).mpr (Or.inr rfl))

private theorem slots {B : Context} (η : Valuation I B) :
    ∃ n, ∃ s : SetArithmetic.Slots B [] n, ∃ ρ, SetArithmetic.Fits F.name s η ρ := by
  induction B with
  | nil =>
    exact ⟨0,⟨(fun i => nomatch i),(fun i => nomatch i)⟩,Fin.elim0,
      ⟨(fun i => nomatch i),(fun i => nomatch i)⟩⟩
  | cons t B ih =>
    let tail : Valuation I B := ⟨fun i => η.boundVal (.there i),η.freeVal⟩
    obtain ⟨n,s,ρ,fits⟩ := ih tail
    cases t with
    | num =>
      refine ⟨n+1,s.bind,Fin.cases (F.name (η.boundVal .here)) ρ,?_⟩
      exact ⟨fun i => by cases i with | here => rfl | there k => exact fits.bound k,
        fun i => nomatch i⟩
    | set =>
      let t : SetArithmetic.Slots (.set::B) [] n :=
        ⟨fun i => by cases i with | there k => exact s.bound k,fun i => nomatch i⟩
      exact ⟨n,t,ρ,⟨fun i => by cases i with | there k => exact fits.bound k,
        fun i => nomatch i⟩⟩

/-- The same induction principle directly for formulas of arithmetic. -/
theorem inductArith {B : Context} (p : Formula sig (ns::B) [])
    (arith : Item1IntrinsicArithmeticLeaves.Arithmetic p) (η : Valuation I B)
    (P : N h F → Prop)
    (spec : ∀ x : N h F, p.satisfies (push η x) ↔ P x)
    (base : P 0) (step : ∀ x, P x → P (succ x)) : ∀ x, P x := by
  obtain ⟨n,s,ρ,fits⟩ := slots F η
  refine induct h F (SetArithmetic.formula VonNeumannArithmetic.symbols s.bind p)
    ρ P (fun x => ?_) base step
  have e : F.presentation.name = F.name := by
    unfold Choice.Numbers.presentation NumberCalibration.presentation
    generalize VonNeumannArithmetic.symbols_spec m = aux
    rcases aux with ⟨_,_,_,_,_⟩
    rfl
  refine Iff.trans (SetArithmetic.formula_spec F.presentation s.bind p arith (push η x) _ ?_) (spec x)
  rw [e]
  exact fits.bind x

theorem inductDelta {B : Context} (p : Delta (ns::B)) (η : Valuation I B)
    (P : N h F → Prop)
    (spec : ∀ x : N h F, p.raw.satisfies (push η x) ↔ P x)
    (base : P 0) (step : ∀ x, P x → P (succ x)) : ∀ x, P x :=
  inductArith h F p.raw p.bounded.arithmetic η P spec base step

end WA0Beeper.Arithmetic.Model
