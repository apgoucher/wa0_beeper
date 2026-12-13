import WA0Beeper.Counter
import WA0Beeper.Trials

namespace WA0Beeper
open Backward Tape

theorem backward_rec (a n : Nat) :
    mul (mul (a+1) (n+1)) a = mul (a+1) n := by
  apply eq_of_neg_all
  intro d
  simp only [neg_mul]
  rw [← negate_succ d a, (tables d).mul_mod_right, ← (tables d).row_recurrence,
    ← (tables d).mul_mod_right _ (neg d (n+1)+1), negate_succ]

theorem power_zero {p n : Nat} (hp : 0 < p) (fit : p ≤ 2^n) : mul p (2^n) = 0 := by
  have h := mul_projects n p (2^n)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (mul_lt_left hp _) fit)] at h
  rw [h,finite, (neg_eq_zero_iff n _).2 (Nat.mod_self _), (tables n).mul_zero,neg_zero]

/-- A zero result consumes the next run at T. A positive result has a
unary prefix at E, followed by a separator and the next operand. -/
def active : Nat → Side → Cfg
  | 0, tape => R .T blank tape
  | a+1, tape => R .E blank (ones a (O tape))

theorem eatZero (n : Nat) (tail : Side) :
    Path (active 0 (ones (n+1) (O (I tail)))) 0 (active n (I tail)) := by
  cases n with
  | zero => exact popZero tail
  | succ n => exact popPositive _

theorem enterCounter (a n : Nat) (tail : Side) :
    Path (active (a+1) (ones (n+2) (O tail))) 0 (counter a (n+1) (O tail)) := by
  have z := counter_run a 1 n (by decide) (O tail)
  rw [show 1+n=n+1 by omega] at z
  exact (activeStart a _).trans z

/-- Enter the same counter through F after the first three bits. -/
theorem enterF (a n : Nat) (tail : Side) :
    Path (Fpoint (a+2) (n+3) (O tail)) 0 (counter a (n+4) (O tail)) := by
  have h := copyToCount (a+2) (ones n (O tail))
  have z := counter_run a 3 (n+1) (by decide) (O tail)
  rw [show n+4=3+(n+1) by omega]
  exact h.trans z

private theorem donePower (a n : Nat) (tail : Side) (hn : countI n=0) :
    Path (counter a n (O (I tail))) 0 (active 0 (I tail)) := by
  have h := countPop a (countJ n) tail
  simp only [O,zeros_blank,push_blank] at h
  unfold counter; rw [hn]; exact h

private theorem pushOperand (a i j : Nat) (tail : Side) :
    Path (R .Q (O (zeros i (I (zeros j (I (I (ones a blank))))))) (O (I tail))) 0
      (Fpoint (a+2) ((i+j)+2) (O (ones (a+1) (O (I tail))))) := by
  have h := countPush a i j tail
  have hp := seeded (a+1) ((i+j)+1) (O (I tail))
  have shape (t : Side) : ones (i+j+1) t = ones j (I (ones i t)) := by
    rw [show i+j+1=(i+1)+j by omega]; exact bits_add ..
  rw [shape] at hp
  exact h.trans hp

/-- Exponent of the least power of two greater than or equal to n. -/
def ceiling (n : Nat) := if n=band n then n.log2 else n.log2+1

theorem ceiling_spec {n : Nat} (hn : 0<n) :
    n ≤ 2^(ceiling n) ∧ 2^(ceiling n) < 2*n := by
  obtain ⟨lo,hi⟩ := band_range hn
  unfold ceiling; split <;> try simp only [Nat.pow_succ]
  all_goals unfold band at *; omega

/-- Evaluation at Q with one more operand to its right. A recursive push
increases n towards the next power; the return strictly decreases a. -/
theorem evalWindow (a n d pad : Nat) (lo : n ≤ 2^d) (hi : 2^d < 2*n)
    (wrap : mul (a+1) (2^d+pad) = 0) (tail : Side) :
    Path (counter a n (O (I tail))) 0 (active (mul (a+1) (n+pad)) (I tail)) := by
  obtain ⟨low,high⟩ := band_range (show 0<n by omega)
  by_cases stop : n=2^d
  · rw [stop,wrap]
    apply donePower
    unfold countI band
    rw [(Nat.log2_eq_iff (k:=d) (by have := Nat.two_pow_pos d; omega)).2 (by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega)]
    simp
  · have pow : n ≠ band n := by
      intro eqn
      have lt := (Nat.log2_lt (by omega : n≠0)).2 (show n<2^d by omega)
      have p := Nat.pow_le_pow_right (n:=2) (by decide) (show n.log2+1 ≤ d by omega)
      simp only [Nat.pow_succ] at p; unfold band at eqn; omega
    obtain ⟨i,hci⟩ : ∃ i, countI n=i+1 := ⟨countI n-1,by unfold countI; omega⟩
    let j := countJ n
    have sum := count_sum (show 0<n by omega)
    change countI n+j+1=n at sum
    have n3 : 3 ≤ n := by
      by_cases v : n=2
      · subst n; exact False.elim (pow rfl)
      by_cases v : n=1
      · subst n; exact False.elim (pow rfl)
      omega
    have pushPath := pushOperand a i j tail
    have h₁ : Path (counter a n (O (I tail))) 0
        (Fpoint (a+2) n (O (ones (a+1) (O (I tail))))) := by
      rw [show i+j+2=n by omega] at pushPath
      unfold counter; rw [hci]; exact pushPath
    have h₂ := enterF a (n-3) (ones (a+1) (O (I tail)))
    rw [show n-3+3=n by omega, show n-3+4=n+1 by omega] at h₂
    have inner := evalWindow a (n+1) d pad (by omega) (by omega) wrap (ones a (O (I tail)))
    let x := mul (a+1) ((n+1)+pad)
    have lt : x < a+1 := mul_lt_left (by omega) _
    have outer : Path (active x (ones (a+1) (O (I tail)))) 0
        (active (mul x a) (I tail)) := by
      cases hx : x with
      | zero => rw [mul_zero_left]; exact eatZero a tail
      | succ v =>
        have start := enterCounter v (a-1) (I tail)
        rw [show a-1+2=a+1 by omega,show a-1+1=a by omega] at start
        obtain ⟨lowA,highA⟩ := ceiling_spec (show 0<a by omega)
        exact start.trans (evalWindow v a (ceiling a) 0 lowA highA (power_zero (by omega) (by omega)) tail)
    have all := h₁.trans (h₂.trans (inner.trans outer))
    dsimp only [x] at all
    rw [show n+1+pad=(n+pad)+1 by omega, backward_rec] at all
    exact all
termination_by (a, 2^d-n)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

theorem evaluateCounter (a n : Nat) (ordered : a+1 ≤ n) (tail : Side) :
    Path (counter a n (O (I tail))) 0 (active (mul (a+1) n) (I tail)) := by
  obtain ⟨lo,hi⟩ := ceiling_spec (show 0<n by omega)
  exact evalWindow a n (ceiling n) 0 lo hi (power_zero (by omega) (by omega)) tail

end WA0Beeper
