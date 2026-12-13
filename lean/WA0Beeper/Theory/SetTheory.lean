import Mathlib.Tactic.Tauto
import Mathlib.Logic.Equiv.Basic

/-!
The pure and bounded languages of the WA₀ schemas, with their semantics.
These definitions come from `laver_wa0` (FiniteElementarity, CutoffReflection,
RestrictionFormula, PureZFCore and HereditaryModel). Here the domain for
`Eval` is the entire model and equality is actual equality.
-/

namespace LaverWA0.HF

/-- The pure membership language with equality and de Bruijn variables.
Negation, conjunction and existential quantification have their usual
classical definitions from falsity, implication and universal quantification. -/
inductive Formula : Nat → Type where
  | bot {n} : Formula n
  | eq {n} (i j : Fin n) : Formula n
  | mem {n} (i j : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n+1)) : Formula n

end LaverWA0.HF

namespace LaverWA0.CutoffReflection

universe u
variable {A : Type u}

/-- Satisfaction over raw representatives; equality is interpreted by eqv,
and a quantified representative must lie in the specified domain. -/
def Eval (eqv mem : A → A → Prop) (domain : A → Prop) :
    {n : Nat} → HF.Formula n → (Fin n → A) → Prop
  | _, .bot, _ => False
  | _, .eq i j, ρ => eqv (ρ i) (ρ j)
  | _, .mem i j, ρ => mem (ρ i) (ρ j)
  | _, .imp p q, ρ => Eval eqv mem domain p ρ → Eval eqv mem domain q ρ
  | _, .all p, ρ => ∀ x, domain x → Eval eqv mem domain p (Fin.cases x ρ)

end LaverWA0.CutoffReflection

namespace LaverWA0.Restriction

inductive Term where
  | var (slot : Nat)
  | appJ (arg : Term)

inductive Bounded where
  | eq (left right : Term)
  | mem (left right : Term)
  | neg (body : Bounded)
  | conj (left right : Bounded)
  | disj (left right : Bounded)
  | exMem (slot : Nat) (bound : Term) (body : Bounded)
  | allMem (slot : Nat) (bound : Term) (body : Bounded)

universe u
variable {V : Type u}

def Term.eval (j : V → V) (env : Nat → V) : Term → V
  | .var k => env k
  | .appJ a => j (a.eval j env)

def assign (env : Nat → V) (k : Nat) (v : V) : Nat → V :=
  fun i => if i = k then v else env i

def Bounded.Holds (mem : V → V → Prop) (j : V → V) (env : Nat → V) : Bounded → Prop
  | .eq x y => x.eval j env = y.eval j env
  | .mem x y => mem (x.eval j env) (y.eval j env)
  | .neg p => ¬ p.Holds mem j env
  | .conj p q => p.Holds mem j env ∧ q.Holds mem j env
  | .disj p q => p.Holds mem j env ∨ q.Holds mem j env
  | .exMem k t p => ∃ v, mem v (t.eval j env) ∧ p.Holds mem j (assign env k v)
  | .allMem k t p => ∀ v, mem v (t.eval j env) → p.Holds mem j (assign env k v)

/-- Separation for bounded formulas in the expanded language. The variable for
membership candidates is slot 0 and the environment supplies all parameters. -/
def BoundedSeparation (mem : V → V → Prop) (j : V → V) : Prop :=
  ∀ (p : Bounded) (env : Nat → V) (carrier : V), ∃ g, ∀ w,
    mem w g ↔ mem w carrier ∧ p.Holds mem j (assign env 0 w)

end LaverWA0.Restriction

namespace LaverWA0.PureZFCore
open HF (Formula)
open CutoffReflection (Eval)

private abbrev neg {n} (a : Formula n) := a.imp .bot
private def conj {n} (a b : Formula n) := neg (a.imp (neg b))
private def disj {n} (a b : Formula n) := (neg a).imp b
private def bothWays {n} (a b : Formula n) := conj (a.imp b) (b.imp a)
private def ex {n} (a : Formula (n+1)) : Formula n := neg (.all (neg a))

private def subset {n} (x y : Fin n) : Formula n := .all (.imp (.mem 0 x.succ) (.mem 0 y.succ))
private def empty {n} (x : Fin n) : Formula n := .all (neg (.mem 0 x.succ))
private def successor {n} (x y : Fin n) : Formula n :=
  .all (bothWays (.mem 0 y.succ) (disj (.mem 0 x.succ) (.eq 0 x.succ)))

inductive Axiom where
  | extensionality | pairing | union | powerSet | infinity | foundation
  deriving DecidableEq

def sentence : Axiom → Formula 0
  | .extensionality => .all (.all (.imp (.all (bothWays (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
  | .pairing => .all (.all (ex (.all (bothWays (.mem 0 1) (disj (.eq 0 3) (.eq 0 2))))))
  | .union => .all (ex (.all (bothWays (.mem 0 1) (ex (conj (.mem 0 3) (.mem 1 0))))))
  | .powerSet => .all (ex (.all (bothWays (.mem 0 1) (subset 0 2))))
  | .infinity => ex (conj (ex (conj (.mem 0 1) (empty 0)))
      (.all (.imp (.mem 0 1) (ex (conj (.mem 0 2) (successor 1 0))))))
  | .foundation => .all (.imp (ex (.mem 0 1))
      (ex (conj (.mem 0 1) (.all (.imp (.mem 0 2) (neg (.mem 0 1)))))))

variable {A : Type*} (E mem : A → A → Prop) (D : A → Prop)

private abbrev every (P : A → Prop) := ∀ x, D x → P x
private abbrev someIn (P : A → Prop) := ∃ x, D x ∧ P x

/-- Abstract equality exposes which statements are invariant under changing
representatives. Each quantifier ranges only over the indicated domain. -/
def Law : Axiom → Prop
  | .extensionality => every D fun x => every D fun y =>
      (every D fun z => mem z x ↔ mem z y) → E x y
  | .pairing => every D fun x => every D fun y => someIn D fun p =>
      every D fun z => mem z p ↔ E z x ∨ E z y
  | .union => every D fun x => someIn D fun u => every D fun z =>
      mem z u ↔ someIn D fun v => mem v x ∧ mem z v
  | .powerSet => every D fun x => someIn D fun p => every D fun z =>
      mem z p ↔ every D fun v => mem v z → mem v x
  | .infinity => someIn D fun i =>
      (someIn D fun z => mem z i ∧ every D fun v => ¬mem v z) ∧
      every D fun x => mem x i → someIn D fun y => mem y i ∧
        every D fun v => mem v y ↔ mem v x ∨ E v x
  | .foundation => every D fun x => (someIn D fun y => mem y x) →
      someIn D fun y => mem y x ∧ every D fun z => mem z x → ¬mem z y

private theorem eval_conj {n} (a b : Formula n) (ρ : Fin n → A) :
    Eval E mem D (conj a b) ρ ↔ Eval E mem D a ρ ∧ Eval E mem D b ρ := by
  change ¬(Eval E mem D a ρ → ¬Eval E mem D b ρ) ↔ _
  tauto

private theorem eval_disj {n} (a b : Formula n) (ρ : Fin n → A) :
    Eval E mem D (disj a b) ρ ↔ Eval E mem D a ρ ∨ Eval E mem D b ρ := by
  change (¬Eval E mem D a ρ → Eval E mem D b ρ) ↔ _
  tauto

private theorem eval_both {n} (a b : Formula n) (ρ : Fin n → A) :
    Eval E mem D (bothWays a b) ρ ↔ (Eval E mem D a ρ ↔ Eval E mem D b ρ) := by
  rw [bothWays,eval_conj]
  change ((_ → _) ∧ (_ → _)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

private theorem eval_ex {n} (a : Formula (n+1)) (ρ : Fin n → A) :
    Eval E mem D (ex a) ρ ↔ ∃ x, D x ∧ Eval E mem D a (Fin.cases x ρ) := by
  change ¬(∀ x, D x → ¬Eval E mem D a (Fin.cases x ρ)) ↔ _
  simp

/-- Validation against relativised semantics, including the unbounded
quantifiers in Power Set, Infinity and Foundation. -/
theorem sentence_spec (ax : Axiom) (ρ : Fin 0 → A) :
    Eval E mem D (sentence ax) ρ ↔ Law E mem D ax := by
  cases ax <;> simp only [sentence,Law,subset,empty,successor,eval_ex,eval_both,eval_conj,eval_disj,
    Eval,every,someIn,Fin.cases_zero,Fin.cases_succ] <;> rfl

end LaverWA0.PureZFCore

namespace LaverWA0.HereditaryModel
open CutoffReflection (Eval)

/-- Satisfaction for the ordinary ZF axioms and the three clauses of WA₀.
Collection with pure Separation gives the usual functional Replacement scheme. -/
structure SatisfiesZFWA0 {V : Type} (member : V → V → Prop) (j : V → V) : Prop where
  core : ∀ a : PureZFCore.Axiom, Eval (· = ·) member (fun _ => True) (PureZFCore.sentence a) Fin.elim0
  separation : ∀ {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (a : V), ∃ b, ∀ x,
    member x b ↔ member x a ∧ Eval (· = ·) member (fun _ => True) φ (Fin.cases x ρ)
  collection : ∀ {n} (φ : HF.Formula (n+2)) (a : V) (ρ : Fin n → V),
    (∀ x, member x a → ∃ y, Eval (· = ·) member (fun _ => True) φ (Fin.cases y (Fin.cases x ρ))) →
    ∃ b, ∀ x, member x a → ∃ y, member y b ∧ Eval (· = ·) member (fun _ => True) φ (Fin.cases y (Fin.cases x ρ))
  moves : ∃ x, j x ≠ x
  elementary : ∀ {n} (φ : HF.Formula n) (ρ : Fin n → V),
    Eval (· = ·) member (fun _ => True) φ ρ ↔ Eval (· = ·) member (fun _ => True) φ (j ∘ ρ)
  boundedSeparation : Restriction.BoundedSeparation member j

end LaverWA0.HereditaryModel
