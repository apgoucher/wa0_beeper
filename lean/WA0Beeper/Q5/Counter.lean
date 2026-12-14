import WA0Beeper.Q5.Machine

/-! Counting a pending operand by moving a single mark. Only the two
cells to the left of the active data are known to be blank. -/
namespace WA0Beeper.Q5

local macro "raw" n:num : tactic => `(tactic| exact ⟨$n, by omega, by rfl⟩)

/-- U finds the mark. If the cell beyond it is blank, R moves the mark
one position further left and G erases the incoming bit. -/
private theorem countShift (i : Nat) (l tail : Side) :
    Path (R .Q (zeros i (I (O l))) (I tail)) 0
      (R .Q (O (zeros i (O (I l)))) tail) := by
  have start := singleR .Q true (zeros i (I (O l))) tail
  have seek := scanLeft .U false false rfl i (I (O l)) (I tail)
  have turn : Path (L .U (I (O l)) (zeros i (I tail))) 0
      (R .G (O (I l)) (zeros i (I tail))) := by raw 3
  have back := scanRight .G false false rfl i (O (I l)) (I tail)
  have next := singleR .G true (zeros i (O (I l))) tail
  exact ((((start.trans seek).trans turn).trans back).trans next).weaken (Nat.zero_le _)

/-- When the mark is next to the guard, H marks the incoming bit. -/
private theorem countReset (i : Nat) (l tail : Side) :
    Path (R .Q (zeros i (I (I l))) (I tail)) 0
      (R .Q (I (zeros i (O (I l)))) tail) := by
  have start := singleR .Q true (zeros i (I (I l))) tail
  have seek := scanLeft .U false false rfl i (I (I l)) (I tail)
  have turn : Path (L .U (I (I l)) (zeros i (I tail))) 0
      (R .H (O (I l)) (zeros i (I tail))) := by raw 3
  have back := scanRight .H false false rfl i (O (I l)) (I tail)
  have next := singleR .H true (zeros i (O (I l))) tail
  exact ((((start.trans seek).trans turn).trans back).trans next).weaken (Nat.zero_le _)

private theorem activeStart (a : Nat) (tail g : Side) :
    Path (R .E (O (O g)) (ones a (O (I (I tail))))) 0
      (R .Q (I (I (I (ones a (O (O g)))))) tail) := by
  have scan := scanRight .E true true rfl a (O (O g)) (O (I (I tail)))
  have setup : Path (R .E (ones a (O (O g))) (O (I (I tail)))) 0
      (R .Q (I (I (I (ones a (O (O g)))))) tail) := by raw 5
  exact (scan.trans setup).weaken (Nat.zero_le _)

/-- Restore the counted region as the middle run of a seeded copy. -/
theorem countPush (a i j : Nat) (tail g : Side) :
    Path (R .Q (O (zeros i (I (zeros j (I (I (ones a (O (O g))))))))) (O (I tail))) 0
      (L .N (I (ones a (O (O g)))) (O (ones j (I (ones i (O (O (I tail)))))))) := by
  let guard := I (I (ones a (O (O g))))
  let r := O (O (I tail))
  have start : Path (R .Q (O (zeros i (I (zeros j guard)))) (O (I tail))) 0
      (L .B (zeros i (I (zeros j guard))) r) := by raw 4
  have right := scanLeft .B false true rfl i (I (zeros j guard)) r
  have mark := singleL .B true (zeros j guard) (ones i r)
  have left := scanLeft .D false true rfl j guard (I (ones i r))
  have next := singleL .D true (I (ones a (O (O g)))) (ones j (I (ones i r)))
  exact ((((start.trans right).trans mark).trans left).trans next).weaken (Nat.zero_le _)

/-- The mark is separated from the head by countI zeros and from
the right guard by countJ zeros. -/
def counter (a n : Nat) (tail g : Side) :=
  R .Q (zeros (countI n) (I (zeros (countJ n) (I (I (ones a (O (O g)))))))) tail

theorem counter_step (a : Nat) {n : Nat} (hn : 0<n) (tail g : Side) :
    Path (counter a n (I tail) g) 0 (counter a (n+1) tail g) := by
  obtain ⟨lo,hi⟩ := band_range hn
  by_cases h : n+1 = 2*band n
  · have bn : band (n+1) = 2*band n := by
      have hn' : (n+1).log2 = n.log2+1 := by
        apply (Nat.log2_eq_iff (by omega)).2
        change 2^(n.log2+1) ≤ n+1 ∧ n+1 < 2^(n.log2+1+1)
        simp only [Nat.pow_succ]; unfold band at h; omega
      simp [band,hn',Nat.pow_succ,Nat.mul_comm]
    have sum := count_sum hn
    have j : countJ n=0 := by unfold countJ; omega
    have i' : countI (n+1)=0 := by unfold countI; omega
    have j' : countJ (n+1)=countI n+1 := by unfold countJ; omega
    simpa only [counter,j,i',j',zeros,bits,bits_in] using
      countReset (countI n) (I (ones a (O (O g)))) tail
  · have bn : band (n+1) = band n := by
      unfold band
      congr 1
      apply (Nat.log2_eq_iff (by omega)).2
      simp only [Nat.pow_succ]
      unfold band at *; omega
    obtain ⟨j,hj⟩ : ∃ j, countJ n=j+1 := ⟨countJ n-1,by unfold countJ; omega⟩
    have i' : countI (n+1)=countI n+2 := by unfold countI; omega
    have j' : countJ (n+1)=j := by unfold countJ at *; omega
    simpa only [counter,hj,i',j',zeros,bits,O,bits_in] using
      countShift (countI n) (zeros j (I (I (ones a (O (O g)))))) tail

theorem counter_run (a n k : Nat) (hn : 0<n) (tail g : Side) :
    Path (counter a n (ones k tail) g) 0 (counter a (n+k) tail g) := by
  induction k generalizing n with
  | zero => exact Path.refl _
  | succ k ih =>
    have p := (counter_step a hn (ones k tail) g).trans (ih (n+1) (by omega))
    rw [show n+(k+1)=(n+1)+k by omega]; exact p


/-- Zero is W about to consume the first bit of the next run. -/
def active : Nat → Side → Side → Cfg
  | 0, tape, g => R .W (O (O g)) tape
  | a+1, tape, g => R .E (O (O g)) (ones a (O tape))

theorem eatZero (n : Nat) (tail g : Side) :
    Path (active 0 (ones (n+1) (O (I tail))) g) 0
      (active n (I tail) (O (O g))) := by
  cases n <;> raw 2

theorem enterCounter (a n : Nat) (tail g : Side) :
    Path (active (a+1) (ones (n+2) (O tail)) g) 0 (counter a (n+1) (O tail) g) := by
  have z := counter_run a 1 n (by decide) (O tail) g
  rw [show 1+n=n+1 by omega] at z
  exact (activeStart a _ g).trans z

/-- F X V A F P L Q places the mark at position 1. -/
theorem enterF (a n : Nat) (tail g : Side) :
    Path (Fpoint (a+2) (n+3) (O tail) g) 0 (counter a (n+4) (O tail) g) := by
  have start : Path (Fpoint (a+2) (n+3) (O tail) g) 0
      (counter a 1 (ones (n+3) (O tail)) g) := by raw 7
  have z := counter_run a 1 (n+3) (by decide) (O tail) g
  rw [show 1+(n+3)=n+4 by omega] at z
  exact start.trans z

theorem donePower (a n : Nat) (tail g : Side) (hn : countI n=0) :
    ∃ g', Path (counter a n (O (I tail)) g) 0 (active 0 (I tail) g') := by
  unfold counter
  rw [hn]
  refine ⟨zeros (countJ n) (I (I (ones a (O (O g))))), ?_⟩
  raw 5

end WA0Beeper.Q5
