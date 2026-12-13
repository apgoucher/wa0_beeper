import Std

namespace WA0Beeper

inductive State where
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  deriving DecidableEq, Repr

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

structure Instr where
  write : Bool
  dir : Dir
  next : State

open State in
def instruction : State → Bool → Instr
  | A, false => ⟨false, .L, K⟩
  | A, true => ⟨true, .R, H⟩
  | B, false => ⟨true, .L, B⟩
  | B, true => ⟨true, .L, D⟩
  | C, false => ⟨true, .L, C⟩
  | C, true => ⟨true, .L, I⟩
  | D, false => ⟨true, .L, D⟩
  | D, true => ⟨false, .L, N⟩
  | E, false => ⟨true, .R, A⟩
  | E, true => ⟨true, .R, E⟩
  | F, false => ⟨true, .R, L⟩
  | F, true => ⟨true, .R, P⟩
  | G, false => ⟨false, .R, G⟩
  | G, true => ⟨false, .R, Q⟩
  | H, false => ⟨false, .R, H⟩
  | H, true => ⟨true, .R, Q⟩
  | I, false => ⟨false, .L, W⟩
  | I, true => ⟨false, .L, E⟩
  | J, false => ⟨true, .R, S⟩
  | J, true => ⟨true, .L, J⟩
  | K, false => ⟨true, .L, F⟩
  | K, true => ⟨true, .R, K⟩
  | L, false => ⟨false, .L, D⟩
  | L, true => ⟨false, .R, X⟩
  | M, false => ⟨false, .L, M⟩
  | M, true => ⟨false, .L, V⟩
  | N, false => ⟨false, .L, J⟩
  | N, true => ⟨true, .L, N⟩
  | O, false => ⟨false, .R, T⟩
  | O, true => ⟨false, .R, E⟩
  | P, false => ⟨true, .L, L⟩
  | P, true => ⟨false, .R, P⟩
  | Q, false => ⟨false, .R, C⟩
  | Q, true => ⟨true, .L, U⟩
  | R, false => ⟨true, .R, G⟩
  | R, true => ⟨true, .R, H⟩
  | S, false => ⟨false, .R, K⟩
  | S, true => ⟨true, .R, S⟩
  | T, false => ⟨false, .R, T⟩
  | T, true => ⟨false, .R, O⟩
  | U, false => ⟨false, .L, U⟩
  | U, true => ⟨false, .L, R⟩
  | V, false => ⟨false, .R, T⟩
  | V, true => ⟨false, .L, V⟩
  | W, false => ⟨false, .L, B⟩
  | W, true => ⟨false, .L, M⟩
  | X, false => ⟨false, .R, Z⟩
  | X, true => ⟨true, .R, Y⟩
  | Y, false => ⟨true, .L, I⟩
  | Y, true => ⟨true, .L, G⟩
  | Z, false => ⟨true, .L, K⟩
  | Z, true => ⟨false, .L, F⟩

/-- Tape halves, with cell zero nearest to the head. -/
abbrev Side := Nat → Bool
def blank : Side := fun _ => false
def push (b : Bool) (t : Side) : Side
  | 0 => b
  | i+1 => t i

def bits (b : Bool) : Nat → Side → Side
  | 0, t => t
  | n+1, t => push b (bits b n t)

theorem bits_in (b : Bool) (n : Nat) (t : Side) :
    bits b n (push b t) = push b (bits b n t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (push b) ih

@[simp] theorem push_blank : push false blank = blank := by
  funext i; cases i <;> rfl

structure Cfg where
  q : State
  left : Side
  read : Bool
  right : Side

def initial : Cfg := ⟨.A, blank, false, blank⟩

def mark (q : State) (b : Bool) : Nat := if q = .C ∧ b = false then 1 else 0

def step (c : Cfg) : Cfg :=
  let i := instruction c.q c.read
  match i.dir with
  | .L => ⟨i.next, fun n => c.left (n+1), c.left 0, push i.write c.right⟩
  | .R => ⟨i.next, push i.write c.left, c.right 0, fun n => c.right (n+1)⟩

/-- Exact elapsed transitions; the first component counts marked transitions. -/
def run : Nat → Cfg → Nat × Cfg
  | 0, c => (0,c)
  | n+1, c => let r := run n (step c); (mark c.q c.read + r.1, r.2)

def BeepsForever (c := initial) : Prop := ∀ k, ∃ t, k ≤ (run t c).1

/-- A finite execution with a specified number of beeps. -/
def Path (c : Cfg) (k : Nat) (d : Cfg) : Prop := ∃ t, run t c = (k,d)

namespace Path
theorem refl (c : Cfg) : Path c 0 c := ⟨0,rfl⟩
theorem run_add (a b : Nat) (c : Cfg) : run (a+b) c =
    let r := run a c; let s := run b r.2; (r.1+s.1,s.2) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => simp [Nat.succ_add, run, ih, Nat.add_assoc]
theorem trans {c d e : Cfg} {k j : Nat} (p : Path c k d) (q : Path d j e) :
    Path c (k+j) e := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  exact ⟨a+b,by simp [run_add,ha,hb]⟩
end Path

/-- The head reads the first cell of the indicated half. -/
def R (q : State) (l r : Side) : Cfg := ⟨q,l,r 0,fun n => r (n+1)⟩
def L (q : State) (l r : Side) : Cfg := ⟨q,fun n => l (n+1),l 0,r⟩

end WA0Beeper
