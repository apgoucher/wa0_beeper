import WA0Beeper.Q5.Copy
import WA0Beeper.Q5.Counter
import WA0Beeper.Evaluator

namespace WA0Beeper.Q5
open Backward

private theorem ceiling_unique {n d : Nat} (lo : n ≤ 2^d) (hi : 2^d < 2*n) :
    ceiling n = d := by
  obtain ⟨a,b⟩ := ceiling_spec (show 0<n by omega)
  by_cases lt : ceiling n < d
  · have := Nat.pow_le_pow_right (n:=2) (by decide) (show ceiling n+1 ≤ d by omega)
    rw [Nat.pow_succ] at this
    omega
  by_cases gt : d < ceiling n
  · have := Nat.pow_le_pow_right (n:=2) (by decide) (show d+1 ≤ ceiling n by omega)
    rw [Nat.pow_succ] at this
    omega
  omega

private theorem gap_decreases {n : Nat} (hn : 0<n) (ne : n ≠ band n) :
    2^(ceiling (n+1))-(n+1) < 2^(ceiling n)-n := by
  have lt : n < 2^(ceiling n) := by
    unfold ceiling
    rw [if_neg ne, Nat.pow_succ]
    have := (band_range hn).2
    unfold band at this
    omega
  have := (ceiling_spec hn).2
  rw [ceiling_unique (n:=n+1) (d:=ceiling n) (by omega) (by omega)]
  omega

/-- Count just the copying work, including both subcomputations at each push. -/
def cost (p n : Nat) : Nat :=
  if h : 0<p ∧ 0<n ∧ n≠band n then
    2*p*p + 2*p*(n-1) + cost p (n+1) + cost (mul p (n+1)) (p-1)
  else 0
termination_by (p, 2^(ceiling n)-n)
decreasing_by
  · exact Prod.Lex.right _ (gap_decreases h.2.1 h.2.2)
  · exact Prod.Lex.left _ _ (mul_lt_left h.1 _)

theorem cost_eq (p n : Nat) (hp : 0<p) (hn : 0<n) (ne : n≠band n) :
    cost p n = 2*p*p + 2*p*(n-1) + cost p (n+1) + cost (mul p (n+1)) (p-1) := by
  rw [cost, dif_pos ⟨hp, hn, ne⟩]

private theorem pushOperand (a n : Nat) (hn : 0<n) (ne : n ≠ band n) (tail g : Side) :
    ∃ g', Path (counter a n (O (I tail)) g) (2*(a+1)*(a+1) + 2*(a+1)*(n-1))
      (counter a (n+1) (O (ones (a+1) (O (I tail)))) g') := by
  have := (band_range hn).1
  obtain ⟨i,hci⟩ : ∃ i, countI n=i+1 := ⟨countI n-1,by unfold countI; omega⟩
  let j := countJ n
  have sum := count_sum hn
  change countI n+j+1=n at sum
  have n3 : 3 ≤ n := by
    by_cases v : n=2
    · subst n; exact False.elim (ne rfl)
    by_cases v : n=1
    · subst n; exact False.elim (ne rfl)
    omega
  have h₁ : Path (counter a n (O (I tail)) g) 0
      (L .N (ones (a+1) (O (O g))) (O (ones (n-1) (O (O (I tail)))))) := by
    have shape (t : Side) : ones (n-1) t = ones j (I (ones i t)) := by
      rw [show n-1=(i+1)+j by omega]; exact bits_add ..
    unfold counter
    rw [hci, shape]
    exact countPush a i j tail g
  obtain ⟨g',copy⟩ := seeded (a+1) (n-1) (O (I tail)) g
  rw [show n-1+1=n by omega] at copy
  have h₂ := enterF a (n-3) (ones (a+1) (O (I tail))) g'
  rw [show n-3+3=n by omega,show n-3+4=n+1 by omega] at h₂
  exact ⟨g', ((h₁.trans copy).trans h₂).weaken (by omega)⟩

/-- The counter evaluates a backward product. In a nonterminal call it
first evaluates (p,n+1), then uses that result as the new left operand.
Each call can leave unrelated marks beyond the two clean cells. -/
theorem evalWindow (a n d : Nat) (lo : n ≤ 2^d) (hi : 2^d < 2*n) (fit : a+1 ≤ 2^d)
    (tail g : Side) :
    ∃ g', Path (counter a n (O (I tail)) g) (cost (a+1) n)
      (active (mul (a+1) n) (I tail) g') := by
  have hn : 0<n := by omega
  by_cases stop : n=2^d
  · have eqn : n=band n := by
      have h := ceiling_unique lo hi
      by_contra ne
      have := gap_decreases hn ne
      rw [h] at this
      omega
    rw [cost, dif_neg (fun h => h.2.2 eqn : ¬ (0<a+1 ∧ 0<n ∧ n≠band n)),
      show mul (a+1) n=0 by rw [stop]; exact power_zero (by omega) fit]
    exact donePower a n tail g (by unfold countI; omega)
  · have ne : n ≠ band n := by
      intro eqn
      have h := ceiling_unique lo hi
      unfold ceiling at h
      rw [if_pos eqn] at h
      unfold band at eqn
      exact stop (h ▸ eqn)
    obtain ⟨g₁,push⟩ := pushOperand a n hn ne tail g
    obtain ⟨g₂,inner⟩ := evalWindow a (n+1) d (by omega) (by omega) fit
      (ones a (O (I tail))) g₁
    let x := mul (a+1) (n+1)
    have lt : x < a+1 := mul_lt_left (by omega) _
    have outer : ∃ g₃, Path (active x (ones (a+1) (O (I tail))) g₂) (cost x a)
        (active (mul x a) (I tail) g₃) := by
      cases hx : x with
      | zero =>
        rw [mul_zero_left, cost, dif_neg (by omega)]
        exact ⟨_, eatZero a tail g₂⟩
      | succ v =>
        have start := enterCounter v (a-1) (I tail) g₂
        rw [show a-1+2=a+1 by omega,show a-1+1=a by omega] at start
        obtain ⟨lowA,highA⟩ := ceiling_spec (show 0<a by omega)
        obtain ⟨g₃,z⟩ := evalWindow v a (ceiling a) lowA highA (by omega) tail g₂
        exact ⟨_,(start.trans z).weaken (by omega)⟩
    obtain ⟨g₃,out⟩ := outer
    have all := (push.trans inner).trans out
    dsimp only [x] at all
    rw [backward_rec] at all
    rw [cost_eq _ _ (by omega) hn ne]
    exact ⟨g₃,all⟩
termination_by (a, 2^d-n)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

end WA0Beeper.Q5
