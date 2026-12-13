import WA0Beeper.Arithmetic.Numbers

/-!
# Building bounded arithmetic sentences

Each constructor produces a formula of the project's actual first-order
language together with a proof of its syntactic complexity. The evaluation
lemmas let us read these formulas in any model with a discrete order and division with remainder.
The only unbounded quantifiers introduced by `Prefix` are existential.
-/

namespace WA0Beeper.Arithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder LaverWA0.RawEndpoint
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

abbrev Context := SortContext sig
abbrev Valuation (I : Structure sig) (B : Context) := Env I B []
abbrev Expr (B : Context) := FirstOrder.Term sig B [] N

variable {B : Context} {I : Structure sig}

/-- The most recently bound number is always in the first slot. -/
def here : Expr (N::B) := .bvar .here
def up (t : Expr B) : Expr (N::B) := t.weakenBound N
def push (η : Valuation I B) (x : Number I) : Valuation I (N::B) := η.pushBound (sort := N) x

def suc (t : Expr B) : Expr B := .app (σ := sig) .succ (.cons t .nil)
def num : Nat → Expr B
  | 0 => .app (σ := sig) .zero .nil
  | n+1 => suc (num n)
def add (t u : Expr B) : Expr B := .app (σ := sig) .add (.cons t (.cons u .nil))
def mul (t u : Expr B) : Expr B := .app (σ := sig) .mul (.cons t (.cons u .nil))

def value (t : Expr B) (η : Valuation I B) : Number I := t.eval η

@[simp] theorem value_here (η : Valuation I B) (x : Number I) : value here (push η x) = x := rfl
@[simp] theorem value_up (t : Expr B) (η : Valuation I B) (x : Number I) :
    value (up t) (push η x) = value t η := by
  unfold value up push
  rw [FirstOrder.Term.eval_weakenBound]
@[simp] theorem value_suc (t : Expr B) (η : Valuation I B) : value (suc t) η = Number.succ I (value t η) := rfl
@[simp] theorem value_num (n : Nat) (η : Valuation I B) : value (num n) η = Number.numeral I n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num, value_suc, ih, Number.numeral]
@[simp] theorem value_add (t u : Expr B) (η : Valuation I B) :
    value (add t u) η = Number.add I (value t η) (value u η) := rfl
@[simp] theorem value_mul (t u : Expr B) (η : Valuation I B) :
    value (mul t u) η = Number.mul I (value t η) (value u η) := rfl

/-- `<` is the abbreviation `∃ r, m + (r + 1) = n` used in the
definition of the bounded fragment. -/
theorem lt_spec (A : NumberSystem I) (t u : Expr B) (η : Valuation I B) :
    (lt t u).satisfies η ↔ A.lt (value t η) (value u η) := by
  change (∃ x : Number I, Number.add I (value (up t) (push η x)) (Number.succ I x) =
    value (up u) (push η x)) ↔ _
  simp only [value_up]
  exact A.lt_spec ..

structure Delta (B : Context) where
  raw : Formula sig B []
  bounded : Bounded raw

namespace Delta

def holds (_A : NumberSystem I) (p : Delta B) (η : Valuation I B) : Prop := p.raw.satisfies η

def eq (t u : Expr B) : Delta B := ⟨.equal t u, .eq t u⟩
def less (t u : Expr B) : Delta B := ⟨lt t u, .less t u⟩
def conj (p q : Delta B) : Delta B := ⟨.conj p.raw q.raw, .and p.bounded q.bounded⟩
def disj (p q : Delta B) : Delta B := ⟨.disj p.raw q.raw, .or p.bounded q.bounded⟩
def neg (p : Delta B) : Delta B := ⟨.neg p.raw, .neg p.bounded⟩
def imp (p q : Delta B) : Delta B := ⟨.imp p.raw q.raw, .imp p.bounded q.bounded⟩
def exLt (t : Expr B) (p : Delta (N::B)) : Delta B :=
  ⟨.existsE N (.conj (lt here (up t)) p.raw), .exLt t p.bounded⟩
def allLt (t : Expr B) (p : Delta (N::B)) : Delta B :=
  ⟨.forallE N (.imp (lt here (up t)) p.raw), .allLt t p.bounded⟩

variable (A : NumberSystem I) (t u : Expr B) (p q : Delta B) (r : Delta (N::B)) (η : Valuation I B)

@[simp] theorem holds_eq : (eq t u).holds A η ↔ value t η = value u η := Iff.rfl
@[simp] theorem holds_less : (less t u).holds A η ↔ A.lt (value t η) (value u η) := lt_spec ..
@[simp] theorem holds_conj : (conj p q).holds A η ↔ p.holds A η ∧ q.holds A η := Iff.rfl
@[simp] theorem holds_disj : (disj p q).holds A η ↔ p.holds A η ∨ q.holds A η := Iff.rfl
@[simp] theorem holds_neg : (neg p).holds A η ↔ ¬p.holds A η := Iff.rfl

@[simp] theorem holds_exLt : (exLt t r).holds A η ↔ ∃ x, A.lt x (value t η) ∧ r.holds A (push η x) := by
  change (∃ x : Number I, (lt here (up t)).satisfies (push η x) ∧ r.holds A (push η x)) ↔ _
  simp only [lt_spec A, value_here, value_up]

@[simp] theorem holds_allLt : (allLt t r).holds A η ↔ ∀ x, A.lt x (value t η) → r.holds A (push η x) := by
  change (∀ x : Number I, (lt here (up t)).satisfies (push η x) → r.holds A (push η x)) ↔ _
  simp only [lt_spec A, value_here, value_up]

/-- The graph of the remainder function. The quotient is at most the dividend.
We include the convention `n % 0 = n` to avoid side conditions on subterms. -/
def remEq (a d z : Expr B) : Delta B :=
  .conj (.disj (.eq d (num 0)) (.less z d))
    (.exLt (suc a) (.eq (add (up z) (mul (up d) here)) (up a)))

@[simp] theorem holds_remEq (a d z : Expr B) :
    (remEq a d z).holds A η ↔ A.rem (value a η) (value d η) = value z η := by
  simp only [remEq, holds_conj, holds_disj, holds_eq, holds_less, holds_exLt,
    value_num, value_suc, value_add, value_mul, value_up, value_here]
  exact A.rem_spec ..

/-- Bind the computed remainder in the next formula. Both existential
quantifiers in this expansion are bounded by the dividend plus one. -/
def letRem (a d : Expr B) (body : Delta (N::B)) : Delta B :=
  .exLt (suc a) (.conj (remEq (up a) (up d) here) body)

@[simp] theorem holds_letRem (a d : Expr B) (body : Delta (N::B)) :
    (letRem a d body).holds A η ↔ body.holds A (push η (A.rem (value a η) (value d η))) := by
  simp only [letRem, holds_exLt, value_suc, holds_conj, holds_remEq, value_up, value_here]
  constructor
  · rintro ⟨_, _, rfl, h⟩
    exact h
  · exact fun h => ⟨_, A.rem_bound .., rfl, h⟩

end Delta

structure Prefix (B : Context) where
  raw : Formula sig B []
  sigmaOne : SigmaOne raw

namespace Prefix

variable (A : NumberSystem I)

def matrix (p : Delta B) : Prefix B := ⟨p.raw, .bounded p.bounded⟩
def ex (p : Prefix (N::B)) : Prefix B := ⟨.existsE N p.raw, .ex p.sigmaOne⟩
def holds (_A : NumberSystem I) (p : Prefix B) (η : Valuation I B) : Prop := p.raw.satisfies η

@[simp] theorem holds_matrix (p : Delta B) (η : Valuation I B) :
    (matrix p).holds A η ↔ p.holds A η := Iff.rfl
@[simp] theorem holds_ex (p : Prefix (N::B)) (η : Valuation I B) :
    (ex p).holds A η ↔ ∃ x : Number I, p.holds A (push η x) := Iff.rfl

end Prefix

end WA0Beeper.Arithmetic
