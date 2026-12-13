import WA0Beeper.Theory

/-!
# Number systems in arbitrary models of arithmetic

The witnesses include the size of a purported finite table. This size may
be nonstandard, so the model's number sort cannot be replaced by Lean's
naturals. All arithmetic operations below are the actual interpretations
of the four function symbols. We need only the laws of strict order and
remainder used by the bounded formulas.
-/

namespace WA0Beeper.Arithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

abbrev Number (I : Structure sig) := I.Carrier N

namespace Number

variable (I : Structure sig)

def zero : Number I := I.funcInterp .zero .nil
def succ (x : Number I) : Number I := I.funcInterp .succ (.cons x .nil)
def add (x y : Number I) : Number I := I.funcInterp .add (.cons x (.cons y .nil))
def mul (x y : Number I) : Number I := I.funcInterp .mul (.cons x (.cons y .nil))
def numeral : Nat → Number I
  | 0 => zero I
  | k+1 => succ I (numeral k)

@[simp] theorem numeral_fullModel (k : Nat) : numeral fullModel k = k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [numeral, ih]; rfl

end Number

/-- The order and division laws used in the translation. As in `Nat`,
taking a remainder modulo zero returns the dividend. -/
structure NumberSystem (I : Structure sig) where
  lt : Number I → Number I → Prop
  rem : Number I → Number I → Number I
  lt_spec : ∀ x y, (∃ z, Number.add I x (Number.succ I z) = y) ↔ lt x y
  rem_spec : ∀ a d z, ((d = Number.zero I ∨ lt z d) ∧
    ∃ q, lt q (Number.succ I a) ∧ Number.add I z (Number.mul I d q) = a) ↔ rem a d = z
  rem_bound : ∀ a d, lt (rem a d) (Number.succ I a)

def standard : NumberSystem fullModel where
  lt x y := (x : Nat) < y
  rem x y := (x : Nat) % y
  lt_spec := by
    change ∀ x y : Nat, (∃ z : Nat, x + (z+1) = y) ↔ x < y
    intro x y
    constructor
    · rintro ⟨z,h⟩
      omega
    · intro h
      exact ⟨y-x-1, by omega⟩
  rem_spec := by
    change ∀ a d z : Nat, ((d = 0 ∨ z < d) ∧ ∃ q < a + 1, z + d*q = a) ↔ a%d = z
    intro a d z
    constructor
    · rintro ⟨h, q, _, rfl⟩
      rcases h with rfl | h
      · simp
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rintro rfl
      exact ⟨(Nat.eq_zero_or_pos d).imp_right (Nat.mod_lt a),
        a / d, Nat.lt_succ_of_le (Nat.div_le_self ..), Nat.mod_add_div ..⟩
  rem_bound := fun a d => Nat.lt_succ_of_le (Nat.mod_le a d)

/-- An internally coded array. Neither its size nor either component of
the Gödel code is required to be a standard natural. -/
structure InternalCode (I : Structure sig) where
  size : Number I
  a : Number I
  b : Number I

namespace InternalCode

variable {I : Structure sig} (c : InternalCode I) (A : NumberSystem I)

def entry (x y : Number I) : Number I :=
  let i := Number.add I (Number.mul I c.size x) y
  A.rem c.a (Number.succ I (Number.mul I (Number.succ I i) c.b))

def Closed : Prop := ∀ x, A.lt x c.size → ∀ y, A.lt y c.size → A.lt (c.entry A x y) c.size
def LD : Prop := ∀ x, A.lt x c.size → ∀ y, A.lt y c.size → ∀ z, A.lt z c.size →
  c.entry A (c.entry A x y) (c.entry A x z) = c.entry A x (c.entry A y z)
def RightOne : Prop := ∀ x, A.lt x c.size →
  A.rem (Number.succ I x) c.size = c.entry A x (A.rem (Number.numeral I 1) c.size)
def Valid : Prop := A.lt (Number.zero I) c.size ∧ c.Closed A ∧ c.LD A ∧ c.RightOne A
def Nonzero (K : Nat) : Prop :=
  c.entry A (A.rem (Number.numeral I 1) c.size) (A.rem (Number.numeral I K) c.size) ≠ Number.zero I

end InternalCode

end WA0Beeper.Arithmetic
