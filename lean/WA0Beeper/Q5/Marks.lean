import WA0Beeper.Q5.Counter

namespace WA0Beeper.Q5

/-- Number of ones in the nearest n cells on one side of the head. -/
def marks : Nat → Side → Nat
  | 0, _ => 0
  | n+1, s => marks n (fun i => s (i+1)) + (s 0).toNat

/-- A finite interval contains at least k ones after the instruction at c
writes its bit. Moving the head does not change the tape, so this also
counts the final tape when the instruction halts. -/
def Program.MarksAtLeast (p : Program) (c : Cfg) (k : Nat) : Prop :=
  ∃ l r, k ≤ marks l c.left + marks r c.right + (p c.q c.read).write.toNat

def MarksAtLeast (c : Cfg) (k : Nat) : Prop :=
  Program.MarksAtLeast instruction c k

private theorem marks_zeros (m n : Nat) (s : Side) :
    marks (m+n) (zeros n s) = marks m s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem marks_ones (n : Nat) (s : Side) : marks n (ones n s) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- C halts with the a active bits, both guards and the counter mark
intact. Any older marks beyond the active prefix only increase the count. -/
theorem marks_of_counter (a n : Nat) (g : Side) :
    ∃ d, Path (counter a n (O blank) g) 0 d ∧ step d = none ∧ MarksAtLeast d (a+3) := by
  let guard := I (I (ones a (O (O g))))
  let left := zeros (countI n) (I (zeros (countJ n) guard))
  refine ⟨R .C (O left) blank, ⟨1, Nat.zero_le _, rfl⟩, rfl,
    a+2+countJ n+1+countI n+1, 0, ?_⟩
  change a+3 ≤ marks (a+2+countJ n+1+countI n) left
  unfold left
  rw [marks_zeros]
  change a+3 ≤ marks (a+2+countJ n) (zeros (countJ n) guard) + 1
  rw [marks_zeros]
  change a+3 ≤ marks (a+2) (ones (a+2) (O (O g))) + 1
  rw [marks_ones]
  exact Nat.le_refl _

private theorem marks_blank (n : Nat) : marks n blank = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem marks_drop_le (n : Nat) (s : Side) :
    marks n (fun i => s (i+1)) ≤ marks (n+1) s :=
  Nat.le_add_right _ _

private theorem marks_push_le (n : Nat) (b : Bool) (s : Side) :
    marks n (push b s) ≤ marks (n-1) s + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    change marks n s + b.toNat ≤ marks n s + 1
    exact Nat.add_le_add_left (by cases b <;> decide) _

/-- The two sides together contain at most one mark per past step. -/
private theorem marks_sides {p : Program} {t : Nat} {c : Cfg}
    (h : Program.run p t = some c) (l r : Nat) :
    marks l c.left + marks r c.right ≤ t := by
  induction t generalizing c l r with
  | zero =>
    change some initial = some c at h
    cases h
    simp [initial, marks_blank]
  | succ t ih =>
    rw [Program.run_succ] at h
    cases e : Program.run p t with
    | none => rw [e] at h; contradiction
    | some d =>
      rw [e] at h
      change Program.step p d = some c at h
      unfold Program.step at h
      generalize p d.q d.read = i at h
      obtain ⟨b, dir, next⟩ := i
      cases next with
      | none => contradiction
      | some q =>
        cases dir with
        | L =>
          change some (L q d.left (push b d.right)) = some c at h
          cases h
          exact Nat.le_trans
            (Nat.add_le_add (marks_drop_le l d.left) (marks_push_le r b d.right))
            (by have := ih e (l+1) (r-1); omega)
        | R =>
          change some (R q (push b d.left) d.right) = some c at h
          cases h
          exact Nat.le_trans
            (Nat.add_le_add (marks_push_le l b d.left) (marks_drop_le r d.right))
            (by have := ih e (l-1) (r+1); omega)

theorem Program.marks_le_steps {p : Program} {t : Nat} {c : Cfg} {k : Nat}
    (h : Program.run p t = some c) (m : Program.MarksAtLeast p c k) : k ≤ t+1 := by
  obtain ⟨l, r, le⟩ := m
  exact Nat.le_trans le (Nat.add_le_add (marks_sides h l r)
    (by cases (p c.q c.read).write <;> decide))

end WA0Beeper.Q5
