import WA0Beeper.Scan

namespace WA0Beeper.Tape

/-- In a tape trace, the label on an arrow counts marked transitions. -/
private abbrev Segment (k : Nat) (c d : Cfg) := Path c k d
local notation:50 c " ⟶[" k "] " d => Segment k c d
local instance {b k : Nat} : Trans (Segment b) (Segment k) (Segment (b+k)) :=
  ⟨Path.trans⟩

-- A fixed number of instructions between scans can be checked by reduction.
local macro "raw" n:num : tactic => `(tactic|
  exact ⟨$n, by first | rfl | simp [run, step, R, L, I, O, push, blank, instruction, mark]
                              try (congr 2 <;> funext i <;> cases i <;> rfl)⟩)

/-- One copier pass with a nonempty source, including both traversals of the left copy. -/
theorem copyPass (a m s u : Nat) (tail : Side) :
    Path (R .K (I (ones s (O (ones a blank)))) (O (ones m (O (ones u tail))))) (0) (R .K (O (ones a (I blank))) (ones s (O (ones m (O (I (ones u tail))))))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .K (I (ones s (O (ones a blank)))) (O (ones m (O (ones u tail)))))
       ⟶[0] (R .P (O (I (ones s (O (ones a blank))))) (ones m (O (ones u tail)))) := by raw 3
    _ ⟶[0] (R .P (zeros m (O (I (ones s (O (ones a blank)))))) (O (ones u tail))) := scanP m _ _
    _ ⟶[0] (L .L (zeros m (O (I (ones s (O (ones a blank)))))) (I (ones u tail))) := by raw 1
    _ ⟶[0] (L .L (O (zeros m (I (ones s (O (ones a blank)))))) (I (ones u tail))) := by simp only [Segment, I, O, ones, zeros, bits_in]; exact Path.refl _
    _ ⟶[0] (L .D (zeros m (I (ones s (O (ones a blank))))) (O (I (ones u tail)))) := by raw 1
    _ ⟶[0] (L .D (I (ones s (O (ones a blank)))) (ones m (O (I (ones u tail))))) := scanD m _ _
    _ ⟶[0] (L .N (ones s (O (ones a blank))) (O (ones m (O (I (ones u tail)))))) := by raw 1
    _ ⟶[0] (L .N (O (ones a blank)) (ones s (O (ones m (O (I (ones u tail))))))) := scanN s _ _
    _ ⟶[0] (L .J (ones a blank) (O (ones s (O (ones m (O (I (ones u tail)))))))) := by raw 1
    _ ⟶[0] (L .J blank (ones a (O (ones s (O (ones m (O (I (ones u tail))))))))) := scanJ a _ _
    _ ⟶[0] (R .S (I blank) (ones a (O (ones s (O (ones m (O (I (ones u tail))))))))) := by raw 1
    _ ⟶[0] (R .S (ones a (I blank)) (O (ones s (O (ones m (O (I (ones u tail)))))))) := scanS a _ _
    _ ⟶[0] (R .K (O (ones a (I blank))) (ones s (O (ones m (O (I (ones u tail))))))) := by raw 1)

theorem copyEnd (a m u : Nat) (tail : Side) :
    Path (R .K (O (ones a blank)) (O (ones m (O (ones u tail))))) (0) (L .F (O (ones a blank)) (I (ones m (O (ones u tail))))) := by
  raw 1

theorem seed (a m s u : Nat) (tail : Side) :
    Path (L .N (ones s (O (ones a blank))) (O (ones m (O (ones u tail))))) (0) (R .K (O (ones a (I blank))) (ones s (O (ones m (O (ones u tail)))))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (L .N (ones s (O (ones a blank))) (O (ones m (O (ones u tail)))))
       ⟶[0] (L .N (O (ones a blank)) (ones s (O (ones m (O (ones u tail)))))) := scanN s _ _
    _ ⟶[0] (L .J (ones a blank) (O (ones s (O (ones m (O (ones u tail))))))) := by raw 1
    _ ⟶[0] (L .J blank (ones a (O (ones s (O (ones m (O (ones u tail)))))))) := scanJ a _ _
    _ ⟶[0] (R .S (I blank) (ones a (O (ones s (O (ones m (O (ones u tail)))))))) := by raw 1
    _ ⟶[0] (R .S (ones a (I blank)) (O (ones s (O (ones m (O (ones u tail))))))) := scanS a _ _
    _ ⟶[0] (R .K (O (ones a (I blank))) (ones s (O (ones m (O (ones u tail)))))) := by raw 1)

theorem countShift (a i j : Nat) (tail : Side) :
    Path (R .Q (zeros i (I (O (zeros j (I (I (ones a blank))))))) (I tail)) (0) (R .Q (O (zeros i (O (I (zeros j (I (I (ones a blank)))))))) tail) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (zeros i (I (O (zeros j (I (I (ones a blank))))))) (I tail))
       ⟶[0] (L .U (zeros i (I (O (zeros j (I (I (ones a blank))))))) (I tail)) := by raw 1
    _ ⟶[0] (L .U (I (O (zeros j (I (I (ones a blank)))))) (zeros i (I tail))) := scanU i _ _
    _ ⟶[0] (R .G (O (I (zeros j (I (I (ones a blank)))))) (zeros i (I tail))) := by raw 3
    _ ⟶[0] (R .G (zeros i (O (I (zeros j (I (I (ones a blank))))))) (I tail)) := scanG i _ _
    _ ⟶[0] (R .Q (O (zeros i (O (I (zeros j (I (I (ones a blank)))))))) tail) := by raw 1)

theorem countReset (a i : Nat) (tail : Side) :
    Path (R .Q (zeros i (I (I (I (ones a blank))))) (I tail)) (0) (R .Q (I (zeros i (O (I (I (ones a blank)))))) tail) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (zeros i (I (I (I (ones a blank))))) (I tail))
       ⟶[0] (L .U (zeros i (I (I (I (ones a blank))))) (I tail)) := by raw 1
    _ ⟶[0] (L .U (I (I (I (ones a blank)))) (zeros i (I tail))) := scanU i _ _
    _ ⟶[0] (R .H (O (I (I (ones a blank)))) (zeros i (I tail))) := by raw 3
    _ ⟶[0] (R .H (zeros i (O (I (I (ones a blank))))) (I tail)) := scanH i _ _
    _ ⟶[0] (R .Q (I (zeros i (O (I (I (ones a blank)))))) tail) := by raw 1)

theorem activeStart (a : Nat) (tail : Side) :
    Path (R .E blank (ones a (O (I (I tail))))) (0) (R .Q (I (I (I (ones a blank)))) tail) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .E blank (ones a (O (I (I tail)))))
       ⟶[0] (R .E (ones a blank) (O (I (I tail)))) := scanE a _ _
    _ ⟶[0] (R .Q (I (I (I (ones a blank)))) tail) := by raw 3)

theorem copyToCount (a : Nat) (tail : Side) :
    Path (L .F (O (ones a blank)) (I (I (I tail)))) (0) (R .Q (O (O (I (ones a blank)))) (I tail)) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (L .F (O (ones a blank)) (I (I (I tail))))
       ⟶[0] (R .Y (I (O (I (ones a blank)))) (I tail)) := by raw 3
    _ ⟶[0] (R .Q (O (O (I (ones a blank)))) (I tail)) := by raw 2)

theorem countPop (a j : Nat) (tail : Side) :
    Path (R .Q (I (zeros j (I (I (ones a blank))))) (O (I tail))) (0) (R .T (O (O (zeros j (O (O (zeros a blank)))))) (I tail)) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (I (zeros j (I (I (ones a blank))))) (O (I tail)))
       ⟶[0] (L .W (I (zeros j (I (I (ones a blank))))) (O (I tail))) := by raw 3
    _ ⟶[0] (L .M (zeros j (I (I (ones a blank)))) (O (O (I tail)))) := by raw 1
    _ ⟶[0] (L .M (I (I (ones a blank))) (zeros j (O (O (I tail))))) := scanM j _ _
    _ ⟶[0] (L .V (ones a blank) (O (O (zeros j (O (O (I tail))))))) := by raw 2
    _ ⟶[0] (L .V blank (zeros a (O (O (zeros j (O (O (I tail)))))))) := scanV a _ _
    _ ⟶[0] (R .T blank (zeros a (O (O (zeros j (O (O (I tail)))))))) := by raw 1
    _ ⟶[0] (R .T (zeros a blank) (O (O (zeros j (O (O (I tail))))))) := scanT a _ _
    _ ⟶[0] (R .T (O (O (zeros a blank))) (zeros j (O (O (I tail))))) := by raw 2
    _ ⟶[0] (R .T (zeros j (O (O (zeros a blank)))) (O (O (I tail)))) := scanT j _ _
    _ ⟶[0] (R .T (O (O (zeros j (O (O (zeros a blank)))))) (I tail)) := by raw 2)

theorem countPush (a i j : Nat) (tail : Side) :
    Path (R .Q (O (zeros i (I (zeros j (I (I (ones a blank))))))) (O (I tail))) (0) (L .N (I (ones a blank)) (O (ones j (I (ones i (O (O (I tail)))))))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (O (zeros i (I (zeros j (I (I (ones a blank))))))) (O (I tail)))
       ⟶[0] (L .W (O (zeros i (I (zeros j (I (I (ones a blank))))))) (O (I tail))) := by raw 3
    _ ⟶[0] (L .B (zeros i (I (zeros j (I (I (ones a blank)))))) (O (O (I tail)))) := by raw 1
    _ ⟶[0] (L .B (I (zeros j (I (I (ones a blank))))) (ones i (O (O (I tail))))) := scanB i _ _
    _ ⟶[0] (L .D (zeros j (I (I (ones a blank)))) (I (ones i (O (O (I tail)))))) := by raw 1
    _ ⟶[0] (L .D (I (I (ones a blank))) (ones j (I (ones i (O (O (I tail))))))) := scanD j _ _
    _ ⟶[0] (L .N (I (ones a blank)) (O (ones j (I (ones i (O (O (I tail)))))))) := by raw 1)

theorem beepReset (a i : Nat) :
    Path (R .Q (zeros i (I (O (I (I (I (ones a blank))))))) (O blank)) (2 + i) (R .T (O (O (O (O (zeros a blank))))) (I (ones i (I (I blank))))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (zeros i (I (O (I (I (I (ones a blank))))))) (O blank))
       ⟶[2] (L .C (zeros i (I (O (I (I (I (ones a blank))))))) (I (I blank))) := by raw 3
    _ ⟶[i] (L .C (I (O (I (I (I (ones a blank)))))) (ones i (I (I blank)))) := scanC i _ _
    _ ⟶[0] (L .M (I (I (ones a blank))) (O (O (I (ones i (I (I blank))))))) := by raw 3
    _ ⟶[0] (L .V (ones a blank) (O (O (O (O (I (ones i (I (I blank))))))))) := by raw 2
    _ ⟶[0] (L .V blank (zeros a (O (O (O (O (I (ones i (I (I blank)))))))))) := scanV a _ _
    _ ⟶[0] (R .T blank (zeros a (O (O (O (O (I (ones i (I (I blank)))))))))) := by raw 1
    _ ⟶[0] (R .T (zeros a blank) (O (O (O (O (I (ones i (I (I blank))))))))) := scanT a _ _
    _ ⟶[0] (R .T (O (O (O (zeros a blank)))) (O (I (ones i (I (I blank)))))) := by raw 3
    _ ⟶[0] (R .T (O (O (O (O (zeros a blank))))) (I (ones i (I (I blank))))) := by raw 1)

theorem beepPush (a i j : Nat) :
    Path (R .Q (zeros i (I (O (O (zeros j (I (I (I (ones a blank))))))))) (O blank)) (2 + i) (L .N (I (ones a blank)) (O (I (ones j (O (O (I (ones i (I (I blank)))))))))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .Q (zeros i (I (O (O (zeros j (I (I (I (ones a blank))))))))) (O blank))
       ⟶[2] (L .C (zeros i (I (O (O (zeros j (I (I (I (ones a blank))))))))) (I (I blank))) := by raw 3
    _ ⟶[i] (L .C (I (O (O (zeros j (I (I (I (ones a blank)))))))) (ones i (I (I blank)))) := scanC i _ _
    _ ⟶[0] (L .B (zeros j (I (I (I (ones a blank))))) (O (O (I (ones i (I (I blank))))))) := by raw 3
    _ ⟶[0] (L .B (I (I (I (ones a blank)))) (ones j (O (O (I (ones i (I (I blank)))))))) := scanB j _ _
    _ ⟶[0] (L .N (I (ones a blank)) (O (I (ones j (O (O (I (ones i (I (I blank)))))))))) := by raw 2)

theorem popZero (tail : Side) :
    Path (R .T blank (I (O (I tail)))) (0) (R .T blank (I tail)) := by
  raw 2

theorem popPositive (tail : Side) :
    Path (R .T blank (I (I tail))) (0) (R .E blank tail) := by
  raw 2

theorem retryStart (s : Nat) :
    Path (R .T blank (I (I (ones s blank)))) (0) (L .K (I (ones s blank)) blank) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .T blank (I (I (ones s blank))))
       ⟶[0] (R .E blank (ones s blank)) := by raw 2
    _ ⟶[0] (R .E (ones s blank) blank) := scanE s _ _
    _ ⟶[0] (L .K (I (ones s blank)) blank) := by raw 2)

theorem transfer (a r : Nat) :
    Path (R .F (ones a blank) (O (I (O (I (ones r blank)))))) (0) (L .N (O (I (ones a blank))) (O (O (ones r blank)))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .F (ones a blank) (O (I (O (I (ones r blank))))))
       ⟶[0] (R .Z (O (O (I (ones a blank)))) (I (ones r blank))) := by raw 3
    _ ⟶[0] (L .D (I (O (I (ones a blank)))) (O (ones r blank))) := by raw 3
    _ ⟶[0] (L .N (O (I (ones a blank))) (O (O (ones r blank)))) := by raw 1)

theorem emptyTransfer (a : Nat) :
    Path (R .F (ones a blank) (O (I blank))) (0) (L .K (I (I (I (ones a blank)))) (O (I blank))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .F (ones a blank) (O (I blank)))
       ⟶[0] (R .Z (O (O (I (ones a blank)))) blank) := by raw 3
    _ ⟶[0] (R .L (I (I (ones a blank))) (I (I blank))) := by raw 3
    _ ⟶[0] (L .I (I (O (I (I (ones a blank))))) (I blank)) := by raw 3
    _ ⟶[0] (L .K (I (I (I (ones a blank)))) (O (I blank))) := by raw 3)

theorem finalCopy (a r : Nat) :
    Path (R .F (ones a blank) (O (I (I (O (ones r blank)))))) (0) (L .K (I (I (ones a blank))) (O (I (ones r blank)))) := by
  simpa only [Nat.zero_add, Nat.add_zero] using (calc
    (R .F (ones a blank) (O (I (I (O (ones r blank))))))
       ⟶[0] (R .Y (I (O (I (ones a blank)))) (O (ones r blank))) := by raw 3
    _ ⟶[0] (R .A (I (I (ones a blank))) (O (I (ones r blank)))) := by raw 3
    _ ⟶[0] (L .K (I (I (ones a blank))) (O (I (ones r blank)))) := by raw 1)

end WA0Beeper.Tape
