import WA0Beeper.Counter

/-! The two-symbol machine in q5/transitions.txt, with an external halt.
The tape halves and elementary operations on unary runs are shared
with the beeper. A path label is a lower bound on elapsed instructions. -/
namespace WA0Beeper.Q5

inductive State where
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | S | T | U | V | W | X
  deriving DecidableEq, Repr

structure Instr where
  write : Bool
  dir : Dir
  next : Option State

def instruction : State → Bool → Instr
  | .A, false => ⟨true, .L, some .K⟩
  | .A, true => ⟨false, .L, some .F⟩
  | .B, false => ⟨true, .L, some .B⟩
  | .B, true => ⟨true, .L, some .D⟩
  | .C, false => ⟨false, .R, none⟩
  | .C, true => ⟨true, .L, some .I⟩
  | .D, false => ⟨true, .L, some .D⟩
  | .D, true => ⟨false, .L, some .N⟩
  | .E, false => ⟨false, .R, some .A⟩
  | .E, true => ⟨true, .R, some .E⟩
  | .F, false => ⟨true, .R, some .X⟩
  | .F, true => ⟨true, .R, some .P⟩
  | .G, false => ⟨false, .R, some .G⟩
  | .G, true => ⟨false, .R, some .Q⟩
  | .H, false => ⟨false, .R, some .H⟩
  | .H, true => ⟨true, .R, some .Q⟩
  | .I, false => ⟨false, .L, some .W⟩
  | .I, true => ⟨false, .R, some .S⟩
  | .J, false => ⟨true, .L, some .M⟩
  | .J, true => ⟨true, .L, some .J⟩
  | .K, false => ⟨true, .L, some .F⟩
  | .K, true => ⟨true, .R, some .K⟩
  | .L, false => ⟨false, .L, some .D⟩
  | .L, true => ⟨true, .L, some .Q⟩
  | .M, false => ⟨true, .L, some .T⟩
  | .M, true => ⟨true, .L, some .T⟩
  | .N, false => ⟨false, .L, some .J⟩
  | .N, true => ⟨true, .L, some .N⟩
  | .O, false => ⟨false, .R, some .W⟩
  | .O, true => ⟨false, .R, some .E⟩
  | .P, false => ⟨true, .L, some .L⟩
  | .P, true => ⟨false, .R, some .P⟩
  | .Q, false => ⟨false, .R, some .C⟩
  | .Q, true => ⟨true, .L, some .U⟩
  | .R, false => ⟨true, .R, some .G⟩
  | .R, true => ⟨true, .R, some .H⟩
  | .S, false => ⟨false, .R, some .K⟩
  | .S, true => ⟨true, .R, some .S⟩
  | .T, false => ⟨false, .R, some .I⟩
  | .T, true => ⟨false, .R, some .M⟩
  | .U, false => ⟨false, .L, some .U⟩
  | .U, true => ⟨false, .L, some .R⟩
  | .V, false => ⟨true, .R, some .F⟩
  | .V, true => ⟨true, .R, some .A⟩
  | .W, false => ⟨false, .L, some .B⟩
  | .W, true => ⟨false, .R, some .O⟩
  | .X, false => ⟨true, .R, some .H⟩
  | .X, true => ⟨true, .R, some .V⟩

structure Cfg where
  q : State
  left : Side
  read : Bool
  right : Side

def initial : Cfg := ⟨.E, blank, false, blank⟩

def R (q : State) (l r : Side) : Cfg := ⟨q,l,r 0,fun n => r (n+1)⟩
def L (q : State) (l r : Side) : Cfg := ⟨q,fun n => l (n+1),l 0,r⟩

def Fpoint (a m : Nat) (rest g : Side) :=
  L .F (O (ones a (O (O g)))) (ones m rest)

/-- Any binary transition table on the same 24 working states. -/
abbrev Program := State → Bool → Instr

def move (i : Instr) (q : State) (l r : Side) : Cfg :=
  match i.dir with
  | .R => R q (push i.write l) r
  | .L => L q l (push i.write r)

/-- A missing successor means the halt instruction has executed. -/
def Program.step (p : Program) (c : Cfg) : Option Cfg :=
  let i := p c.q c.read
  i.next.map fun q => move i q c.left c.right

def Program.runFrom (p : Program) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n+1, c => (p.step c).bind (p.runFrom n)

theorem Program.run_add (p : Program) (a b : Nat) (c : Cfg) :
    p.runFrom (a+b) c = (p.runFrom a c).bind (p.runFrom b) := by
  induction a generalizing c with
  | zero => simp [runFrom]
  | succ a ih =>
    rw [Nat.succ_add, runFrom, runFrom]
    cases p.step c <;> simp [ih]

/-- Every program starts in E on the blank tape. -/
def Program.run (p : Program) (t : Nat) := p.runFrom t initial

theorem Program.run_succ (p : Program) (t : Nat) :
    p.run (t+1) = (p.run t).bind p.step := by
  unfold run
  rw [Program.run_add]
  cases p.runFrom t initial with
  | none => rfl
  | some c =>
    change (p.step c).bind (p.runFrom 0) = p.step c
    cases p.step c <;> rfl

abbrev step := Program.step instruction
abbrev run := Program.runFrom instruction

/-- The t-th instruction from the blank tape is the first halt. -/
def HaltsAt (t : Nat) : Prop :=
  run t initial = none ∧ ∀ s < t, run s initial ≠ none

def Halts : Prop := ∃ t, HaltsAt t

def Path (c : Cfg) (k : Nat) (d : Cfg) : Prop :=
  ∃ t, k ≤ t ∧ run t c = some d

theorem run_add (a b : Nat) (c : Cfg) :
    run (a+b) c = (run a c).bind (run b) :=
  Program.run_add instruction a b c

namespace Path

theorem refl (c : Cfg) : Path c 0 c := ⟨0, Nat.le_refl _, rfl⟩

theorem trans {c d e : Cfg} {k j : Nat} (p : Path c k d) (q : Path d j e) :
    Path c (k+j) e := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  exact ⟨a+b,Nat.add_le_add ha hb,by rw [run_add,ea]; exact eb⟩

theorem weaken {c d : Cfg} {k k' : Nat} (p : Path c k d) (le : k' ≤ k) :
    Path c k' d := by
  obtain ⟨a,ha,ea⟩ := p
  exact ⟨a, Nat.le_trans le ha, ea⟩

end Path

theorem singleR (q : State) (b : Bool) (l r : Side)
    (live : (instruction q b).next.isSome := by decide) :
    Path (R q l (push b r)) 1
      (move (instruction q b) ((instruction q b).next.get live) l r) := by
  refine ⟨1, Nat.le_refl _, ?_⟩
  change (step ⟨q, l, b, r⟩).bind (run 0) = _
  unfold step Program.step
  generalize instruction q b = i at *
  cases i with
  | mk w d n => cases n <;> cases d <;> first | rfl | contradiction

theorem singleL (q : State) (b : Bool) (l r : Side)
    (live : (instruction q b).next.isSome := by decide) :
    Path (L q (push b l) r) 1
      (move (instruction q b) ((instruction q b).next.get live) l r) := by
  refine ⟨1, Nat.le_refl _, ?_⟩
  change (step ⟨q, l, b, r⟩).bind (run 0) = _
  unfold step Program.step
  generalize instruction q b = i at *
  cases i with
  | mk w d n => cases n <;> cases d <;> first | rfl | contradiction

/-- A scan in a self-loop consumes n identical bits in exactly n steps. -/
theorem scanLeft (q : State) (b w : Bool) (loop : instruction q b = ⟨w, .L, some q⟩)
    (n : Nat) (l r : Side) :
    Path (L q (bits b n l) r) n (L q l (bits w n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    have first : Path (L q (bits b (n+1) l) r) 1
        (L q (bits b n l) (push w r)) := by
      refine ⟨1, Nat.le_refl _, ?_⟩
      change (Program.step instruction ⟨q, bits b n l, b, r⟩).bind (run 0) = _
      unfold Program.step
      simp only [loop]
      rfl
    simpa only [bits, bits_in, Nat.one_add] using first.trans (ih l (push w r))

theorem scanRight (q : State) (b w : Bool) (loop : instruction q b = ⟨w, .R, some q⟩)
    (n : Nat) (l r : Side) :
    Path (R q l (bits b n r)) n (R q (bits w n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    have first : Path (R q l (bits b (n+1) r)) 1
        (R q (push w l) (bits b n r)) := by
      refine ⟨1, Nat.le_refl _, ?_⟩
      change (Program.step instruction ⟨q, l, b, bits b n r⟩).bind (run 0) = _
      unfold Program.step
      simp only [loop]
      rfl
    simpa only [bits, bits_in, Nat.one_add] using first.trans (ih (push w l) r)

end WA0Beeper.Q5
