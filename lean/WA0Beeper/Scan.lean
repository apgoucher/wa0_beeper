import WA0Beeper.Machine

namespace WA0Beeper
abbrev I := push true
abbrev O := push false
abbrev ones := bits true
abbrev zeros := bits false

/-- A change of direction retains the same cut between the two tape halves. -/
theorem singleR (q : State) (b : Bool) (l r : Side) :
    Path (R q l (push b r)) (mark q b)
      (let i := instruction q b
       match i.dir with
       | .R => R i.next (push i.write l) r
       | .L => L i.next l (push i.write r)) := by
  generalize he : instruction q b = i
  cases i with
  | mk w dir dest =>
    cases dir <;> exact ⟨1, by simp [run, step, R, L, push, he]⟩

theorem singleL (q : State) (b : Bool) (l r : Side) :
    Path (L q (push b l) r) (mark q b)
      (let i := instruction q b
       match i.dir with
       | .R => R i.next (push i.write l) r
       | .L => L i.next l (push i.write r)) := by
  generalize he : instruction q b = i
  cases i with
  | mk w dir dest =>
    cases dir <;> exact ⟨1, by simp [run, step, R, L, push, he]⟩

theorem scanB (n : Nat) (l r : Side) :
    Path (L .B (bits false n l) r) 0 (L .B l (bits true n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .B false (bits false n l) r).trans (ih l (push true r))

theorem scanC (n : Nat) (l r : Side) :
    Path (L .C (bits false n l) r) n (L .C l (bits true n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa only [bits_in, mark, if_pos, and_self, Nat.one_add, Nat.succ_eq_add_one] using (singleL .C false (bits false n l) r).trans (ih l (push true r))

theorem scanD (n : Nat) (l r : Side) :
    Path (L .D (bits false n l) r) 0 (L .D l (bits true n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .D false (bits false n l) r).trans (ih l (push true r))

theorem scanE (n : Nat) (l r : Side) :
    Path (R .E l (bits true n r)) 0 (R .E (bits true n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .E true l (bits true n r)).trans (ih (push true l) r)

theorem scanG (n : Nat) (l r : Side) :
    Path (R .G l (bits false n r)) 0 (R .G (bits false n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .G false l (bits false n r)).trans (ih (push false l) r)

theorem scanH (n : Nat) (l r : Side) :
    Path (R .H l (bits false n r)) 0 (R .H (bits false n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .H false l (bits false n r)).trans (ih (push false l) r)

theorem scanJ (n : Nat) (l r : Side) :
    Path (L .J (bits true n l) r) 0 (L .J l (bits true n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .J true (bits true n l) r).trans (ih l (push true r))

theorem scanK (n : Nat) (l r : Side) :
    Path (R .K l (bits true n r)) 0 (R .K (bits true n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .K true l (bits true n r)).trans (ih (push true l) r)

theorem scanM (n : Nat) (l r : Side) :
    Path (L .M (bits false n l) r) 0 (L .M l (bits false n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .M false (bits false n l) r).trans (ih l (push false r))

theorem scanN (n : Nat) (l r : Side) :
    Path (L .N (bits true n l) r) 0 (L .N l (bits true n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .N true (bits true n l) r).trans (ih l (push true r))

theorem scanP (n : Nat) (l r : Side) :
    Path (R .P l (bits true n r)) 0 (R .P (bits false n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .P true l (bits true n r)).trans (ih (push false l) r)

theorem scanS (n : Nat) (l r : Side) :
    Path (R .S l (bits true n r)) 0 (R .S (bits true n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .S true l (bits true n r)).trans (ih (push true l) r)

theorem scanT (n : Nat) (l r : Side) :
    Path (R .T l (bits false n r)) 0 (R .T (bits false n l) r) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleR .T false l (bits false n r)).trans (ih (push false l) r)

theorem scanU (n : Nat) (l r : Side) :
    Path (L .U (bits false n l) r) 0 (L .U l (bits false n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .U false (bits false n l) r).trans (ih l (push false r))

theorem scanV (n : Nat) (l r : Side) :
    Path (L .V (bits true n l) r) 0 (L .V l (bits false n r)) := by
  induction n generalizing l r with
  | zero => exact Path.refl _
  | succ n ih =>
    rw [bits, bits]
    simpa [bits_in, mark] using (singleL .V true (bits true n l) r).trans (ih l (push false r))

end WA0Beeper
