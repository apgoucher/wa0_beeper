import WA0Beeper.Q5.Machine

namespace WA0Beeper.Q5

-- Fixed-length fragments between scans are checked by reduction.
local macro "raw" n:num : tactic => `(tactic| exact ⟨$n, by omega, by rfl⟩)

/-- J extends the copy. M and T clean two cells, even over old marks. -/
private theorem extend (g r : Side) :
    ∃ g' : Side, Path (L .J (O g) r) 0 (R .S (I (O (O g'))) r) := by
  have split : ∃ b c g', g = push b (push c g') := by
    refine ⟨g 0, g 1, fun i => g (i+2), ?_⟩
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  obtain ⟨b, c, g', rfl⟩ := split
  refine ⟨g', ?_⟩
  cases b <;> cases c
  · raw 5
  · raw 7
  · raw 5
  · raw 7

/-- Traverse the source and the growing left copy in both directions. -/
private theorem expandLeft (s a : Nat) (g r : Side) :
    ∃ g' : Side, Path (L .N (ones s (O (ones a (O g)))) r) (s+a+a+s)
      (R .K (ones s (O (ones (a+1) (O (O g'))))) r) := by
  have n := scanLeft .N true true rfl s (O (ones a (O g))) r
  have j := singleL .N false (ones a (O g)) (ones s r)
  have left := scanLeft .J true true rfl a (O g) (O (ones s r))
  obtain ⟨g', e⟩ := extend g (ones a (O (ones s r)))
  have right := scanRight .S true true rfl a (I (O (O g'))) (O (ones s r))
  rw [bits_in] at right
  have k := singleR .S false (ones (a+1) (O (O g'))) (ones s r)
  have back := scanRight .K true true rfl s (O (ones (a+1) (O (O g')))) r
  have p := (((((n.trans j).trans left).trans e).trans right).trans k).trans back
  exact ⟨g', p.weaken (by omega)⟩

/-- From F on a remaining source bit, move one cell into the right copy.
The first erased cell guarantees a zero for L, even when the middle is empty. -/
private theorem expandRight (m : Nat) (l tail : Side) :
    Path (L .F (I l) (I (ones m (O tail)))) (m+m)
      (L .N l (O (ones m (O (I tail))))) := by
  have start : Path (L .F (I l) (I (ones m (O tail)))) 2
      (R .P (O (I l)) (ones m (O tail))) := by raw 2
  have erase := scanRight .P true false rfl m (O (I l)) (O tail)
  rw [bits_in] at erase
  have turn : Path (R .P (O (zeros m (I l))) (O tail)) 2
      (L .D (zeros m (I l)) (O (I tail))) := by raw 2
  have restore := scanLeft .D false true rfl m (I l) (O (I tail))
  have next := singleL .D true l (ones m (O (I tail)))
  exact ((((start.trans erase).trans turn).trans restore).trans next).weaken (by omega)

/-- At N, one zero remains before the left copy of length a. Extending
restores the second zero. Each transfer preserves s+a and crosses the
source, left copy and middle twice. -/
private theorem copyLoop (s a m : Nat) (tail g : Side) :
    ∃ g' : Side, Path (L .N (ones s (O (ones a (O g)))) (O (ones m (O tail))))
      (2*s*(s+a+m)) (Fpoint (a+s+1) (m+1) (O (ones s tail)) g') := by
  induction s generalizing a tail g with
  | zero =>
    obtain ⟨g', p⟩ := expandLeft 0 a g (O (ones m (O tail)))
    have k := singleR .K false (O (ones (a+1) (O (O g')))) (ones m (O tail))
    exact ⟨g', (p.trans k).weaken (by simp)⟩
  | succ s ih =>
    obtain ⟨g', p⟩ := expandLeft (s+1) a g (O (ones m (O tail)))
    let l := ones s (O (ones (a+1) (O (O g'))))
    have k := singleR .K false (I l) (ones m (O tail))
    have right := expandRight m l tail
    obtain ⟨g'', loop⟩ := ih (a+1) (I tail) (O g')
    rw [show a+(s+1) = (a+1)+s by omega, show ones (s+1) tail = ones s (I tail)
      from (bits_in true s tail).symm]
    refine ⟨g'', (((p.trans k).trans right).trans loop).weaken ?_⟩
    rw [show s+(a+1)+m = s+1+a+m by omega, Nat.mul_succ 2 s, Nat.add_mul]
    omega

/-- Start with an empty left copy, reserving one extra bit on the left. -/
theorem seeded (s m : Nat) (tail g : Side) :
    ∃ g' : Side, Path (L .N (ones s (O (O g))) (O (ones m (O tail))))
      (2*s*s + 2*s*m) (Fpoint (s+1) (m+1) (O (ones s tail)) g') := by
  simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_add, show ones 0 (O g) = O g from rfl]
    using copyLoop s 0 m tail g

/-- Start immediately after K fills the separator, with no extra bit.
The empty source occurs only on the initially blank tape. -/
private theorem unseeded (s m : Nat) (g : Side) (h : s = 0 → g = blank) :
    ∃ g' : Side, Path (L .F (ones s (O (O g))) (I (ones m blank))) 0
      (Fpoint s (m+1) (O (ones s blank)) g') := by
  cases s with
  | zero =>
    rw [h rfl]
    refine ⟨blank, ?_⟩
    simp only [Fpoint, ones, bits, O, push_blank]
    exact Path.refl _
  | succ s =>
    have right := expandRight m (ones s (O (O g))) blank
    obtain ⟨g', loop⟩ := seeded s m (I blank) g
    rw [show O blank = blank from push_blank] at right
    rw [show ones (s+1) blank = ones s (I blank) from (bits_in true s blank).symm]
    exact ⟨g', (right.trans loop).weaken (Nat.zero_le _)⟩

private theorem firstCopy (w : Nat) (g : Side) (h : w = 0 → g = blank) :
    ∃ g' : Side, Path (R .E (O (O g)) (ones w blank)) 1
      (Fpoint w 2 (O (ones w blank)) g') := by
  have scan := scanRight .E true true rfl w (O (O g)) blank
  have start : Path (R .E (ones w (O (O g))) blank) 3
      (L .F (ones w (O (O g))) (I (I blank))) := by raw 3
  obtain ⟨g', p⟩ := unseeded w 1 g h
  exact ⟨g', ((scan.trans start).trans p).weaken (by omega)⟩

/-- F X V A joins the three runs. K crosses the last w+1 bits. -/
private theorem secondCopy (w : Nat) (g : Side) :
    ∃ g' : Side, Path (Fpoint w 2 (O (ones w blank)) g) 0
      (Fpoint (2*w+4) 1 (O (ones (2*w+4) blank)) g') := by
  have start : Path (Fpoint w 2 (O (ones w blank)) g) 5
      (R .K (ones (w+3) (O (O g))) (ones (w+1) blank)) := by raw 5
  have scan := scanRight .K true true rfl (w+1) (ones (w+3) (O (O g))) blank
  rw [← bits_add, show (w+3)+(w+1) = 2*w+4 by omega] at scan
  have k : Path (R .K (ones (2*w+4) (O (O g))) blank) 1
      (L .F (ones (2*w+4) (O (O g))) (I blank)) := by raw 1
  obtain ⟨g', p⟩ := unseeded (2*w+4) 0 g (by omega)
  exact ⟨g', (((start.trans scan).trans k).trans p).weaken (Nat.zero_le _)⟩

/-- With v = n+2, F X V reaches exactly the configuration after K's
write for a source of length v+4 and a middle of length n. -/
private theorem thirdCopy (n : Nat) (g : Side) :
    ∃ g' : Side, Path (Fpoint (n+2) 1 (O (ones (n+2) blank)) g) 0
      (Fpoint (n+6) (n+1) (O (ones (n+6) blank)) g') := by
  have start : Path (Fpoint (n+2) 1 (O (ones (n+2) blank)) g) 3
      (L .F (ones (n+6) (O (O g))) (I (ones n blank))) := by raw 3
  obtain ⟨g', p⟩ := unseeded (n+6) n g (by omega)
  exact ⟨g', (start.trans p).weaken (Nat.zero_le _)⟩

theorem prepare (w : Nat) (g : Side) (h : w = 0 → g = blank) :
    ∃ g' : Side, Path (R .E (O (O g)) (ones w blank)) 1
      (Fpoint (2*w+8) (2*w+3) (O (ones (2*w+8) blank)) g') := by
  obtain ⟨g₁, p₁⟩ := firstCopy w g h
  obtain ⟨g₂, p₂⟩ := secondCopy w g₁
  obtain ⟨g₃, p₃⟩ := thirdCopy (2*w+2) g₂
  exact ⟨g₃, (p₁.trans p₂).trans p₃⟩

end WA0Beeper.Q5
