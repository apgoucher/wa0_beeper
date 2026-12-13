import WA0Beeper.Compiler.Terms

/-! Raw names have finite support in the coordinates of one table. -/
namespace LaverWA0.ScopeSupportFibres
open WA0Beeper.FiniteTable (BinaryFamily act act_le)

abbrev Position (level : Nat) := Fin (level + 1)

inductive Name (P : Type) where
  | numeral (n : Nat)
  | cutoff (p : P)
  | slice (p : Option P) (omitted : Option Nat) (stamp : Nat)

def support {P} : Name P → Option P
  | .numeral _ => none
  | .cutoff p => some p
  | .slice p _ _ => p

def rename {P Q} (f : P → Q) : Name P → Name Q
  | .numeral n => .numeral n
  | .cutoff p => .cutoff (f p)
  | .slice p k t => .slice (p.map f) k t

theorem support_rename {P Q} (f : P → Q) (x : Name P) :
    support (rename f x) = (support x).map f := by cases x <;> rfl

def move (A : BinaryFamily) (level key : Nat) (p : Position level) : Position level :=
  ⟨act A level key p.val, Nat.lt_succ_of_le (act_le A level key p.val)⟩

end LaverWA0.ScopeSupportFibres
