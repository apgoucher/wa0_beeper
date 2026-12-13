import WA0Beeper.Copy
namespace WA0Beeper
open Tape

def band (n : Nat) := 2^n.log2
theorem band_range {n : Nat} (hn : 0<n) : band n ≤ n ∧ n < 2*band n := by
  exact ⟨Nat.log2_self_le (by omega), by simpa [band,Nat.pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=n))⟩

/-- At Q after n bits, i zeros separate the head from the mark and j zeros
separate the mark from the rightmost guard. -/
def countI (n : Nat) := 2*(n-band n)
def countJ (n : Nat) := 2*band n-n-1
def counter (a n : Nat) (tail : Side) :=
  R .Q (zeros (countI n) (I (zeros (countJ n) (I (I (ones a blank)))))) tail

theorem count_sum {n : Nat} (hn : 0<n) : countI n + countJ n + 1 = n := by
  have := band_range hn
  unfold countI countJ
  omega

theorem counter_step (a : Nat) {n : Nat} (hn : 0<n) (tail : Side) :
    Path (counter a n (I tail)) 0 (counter a (n+1) tail) := by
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
    simpa only [counter,j,i',j',zeros,bits,bits_in] using countReset a (countI n) tail
  · have bn : band (n+1) = band n := by
      unfold band
      congr 1
      apply (Nat.log2_eq_iff (by omega)).2
      simp only [Nat.pow_succ]
      unfold band at *; omega
    obtain ⟨j,hj⟩ : ∃ j, countJ n=j+1 := ⟨countJ n-1,by unfold countJ; omega⟩
    have i' : countI (n+1)=countI n+2 := by unfold countI; omega
    have j' : countJ (n+1)=j := by unfold countJ at *; omega
    simpa only [counter,hj,i',j',zeros,bits,O,bits_in] using countShift a (countI n) j tail

theorem counter_run (a n k : Nat) (hn : 0<n) (tail : Side) :
    Path (counter a n (ones k tail)) 0 (counter a (n+k) tail) := by
  induction k generalizing n with
  | zero => exact Path.refl _
  | succ k ih =>
    have p := (counter_step a hn (ones k tail)).trans (ih (n+1) (by omega))
    rw [show n+(k+1)=(n+1)+k by omega]; exact p

end WA0Beeper
