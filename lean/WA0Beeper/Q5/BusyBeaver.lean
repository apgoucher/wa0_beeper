import WA0Beeper.Q5.Marks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-! Busy Beaver functions at 24 states. All transition tables use the
same 24 working states, start in E on the blank tape, and count the
instruction that halts, including its write. -/

namespace WA0Beeper.Q5

/-- A run takes t+1 steps if it reaches c in t steps and then halts. -/
def haltingTimes : Set Nat :=
  ⋃ p : Program, {n | ∃ t c, p.run t = some c ∧ p.step c = none ∧ n = t+1}

/-- Numbers of marks attained or exceeded on a halted tape. -/
def attainableMarks : Set Nat :=
  {k | ∃ p : Program, ∃ t c, p.run t = some c ∧ p.step c = none ∧ p.MarksAtLeast c k}

private theorem no_restart {p : Program} {t : Nat} {c : Cfg}
    (h : p.run t = some c) (stop : p.step c = none) {u : Nat} (lt : t < u) :
    p.run u = none := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [Program.run_succ]
    by_cases e : t = u
    · subst u
      rw [h]
      exact stop
    · rw [ih (by omega)]
      rfl

instance : Fintype State := Fintype.ofList
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L,
   .M, .N, .O, .P, .Q, .R, .S, .T, .U, .V, .W, .X]
  (by intro q; cases q <;> decide)

theorem state_count : Fintype.card State = 24 := by decide

private theorem haltingTimes_finite : haltingTimes.Finite := by
  letI : Fintype Dir := Fintype.ofList [.L, .R] (by intro d; cases d <;> decide)
  letI : Fintype Instr :=
    Fintype.ofInjective (fun i : Instr => (i.write, i.dir, i.next)) (by
      rintro ⟨w, d, q⟩ ⟨w', d', q'⟩ e
      cases e
      rfl)
  apply Set.finite_iUnion
  intro p
  apply Set.Subsingleton.finite
  rintro _ ⟨t, c, h, stop, rfl⟩ _ ⟨u, d, j, last, rfl⟩
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · rw [no_restart h stop lt] at j
    contradiction
  · rw [eq]
  · rw [no_restart j last gt] at h
    contradiction

private def immediate : Program := fun _ _ => ⟨true, .R, none⟩

private theorem max_time : ∃ t ∈ haltingTimes, ∀ n ∈ haltingTimes, n ≤ t := by
  have ne : haltingTimes.Nonempty :=
    ⟨1, Set.mem_iUnion.mpr ⟨immediate, 0, initial, rfl, rfl, rfl⟩⟩
  exact Set.exists_max_image haltingTimes id haltingTimes_finite ne

/-- Maximum halting time of any 24-state two-symbol machine. -/
noncomputable def S24 : Nat := Classical.choose max_time

theorem S24_spec : S24 ∈ haltingTimes ∧ ∀ n ∈ haltingTimes, n ≤ S24 :=
  Classical.choose_spec max_time

private theorem marks_bound {k : Nat} (m : k ∈ attainableMarks) : k ≤ S24 := by
  obtain ⟨p, t, c, h, stop, marks⟩ := m
  exact Nat.le_trans (Program.marks_le_steps h marks)
    (S24_spec.2 _ (Set.mem_iUnion.mpr ⟨p, t, c, h, stop, rfl⟩))

private theorem max_marks : ∃ k ∈ attainableMarks, ∀ n ∈ attainableMarks, n ≤ k := by
  have finite : attainableMarks.Finite :=
    (Set.finite_le_nat S24).subset (fun _ m => marks_bound m)
  have ne : attainableMarks.Nonempty :=
    ⟨1, immediate, 0, initial, rfl, rfl, 0, 0, Nat.le_refl _⟩
  exact Set.exists_max_image attainableMarks id finite ne

/-- Maximum number of ones left by a halting 24-state two-symbol machine. -/
noncomputable def Sigma24 : Nat := Classical.choose max_marks

theorem Sigma24_spec : Sigma24 ∈ attainableMarks ∧ ∀ n ∈ attainableMarks, n ≤ Sigma24 :=
  Classical.choose_spec max_marks

theorem Sigma24_le_S24 : Sigma24 ≤ S24 := marks_bound Sigma24_spec.1

theorem steps_le_S24 {t : Nat} (h : HaltsAt t) : t ≤ S24 := by
  obtain ⟨halt, before⟩ := h
  cases t with
  | zero => contradiction
  | succ t =>
    change Program.run instruction (t+1) = none at halt
    rw [Program.run_succ] at halt
    have prev : Program.run instruction t ≠ none := before t (by omega)
    cases e : Program.run instruction t with
    | none => contradiction
    | some c =>
      rw [e] at halt
      exact S24_spec.2 _ (Set.mem_iUnion.mpr ⟨instruction, t, c, e, halt, rfl⟩)

theorem marks_le_Sigma24 {t : Nat} {c : Cfg} {k : Nat}
    (h : run t initial = some c) (stop : step c = none) (m : MarksAtLeast c k) :
    k ≤ Sigma24 :=
  Sigma24_spec.2 k ⟨instruction, t, c, h, stop, m⟩

end WA0Beeper.Q5
