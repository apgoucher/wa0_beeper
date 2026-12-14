import WA0Beeper.Evaluator

namespace WA0Beeper.Q5

open Backward FiniteTable

/-! We count repeated calls of the evaluator, using just the lower bound for
a single push and the two recursive calls. Write N for the half-width.
The repeated calls we count are on the diagonal, with both arguments equal. -/

/-- For p just above N, the row at 2N − p has a short period at width N.
At width 2N the period can at most double. -/
private theorem zero_gap {N d p m t j : Nat} (hd : N = 2^d)
    (lo : N < p) (hi : p < 2*N) (short : p < N + 2^(m+1))
    (sum : t+j = 2*N) (dvd : 2^(m+1) ∣ j) : mul p t = 0 := by
  have width : 2^(d+1) = 2*N := by rw [Nat.pow_succ]; omega
  let a := neg (d+1) p
  have ha : a = 2*N-p := by
    dsimp only [a]
    rw [neg_small (by omega : 0<p) (by omega : p<2^(d+1)), width]
  have bound := period_bound (tables d) (by omega : a < 2^d) (period_spec d a)
  obtain ⟨i,_,hper⟩ := period_is_power_two tables d a _ (period_spec ..)
  have im : i ≤ m := by
    by_contra h
    have := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : m+1 ≤ i)
    omega
  have div : period (d+1) a ∣ 2^(m+1) := by
    rcases period_stays_or_doubles (tables (d+1)) (tables d)
        (period_spec (d+1) a) (period_spec d a) with h|h
    · rw [h,hper]; exact Nat.pow_dvd_pow 2 (by omega)
    · rw [h,hper,Nat.pow_succ 2 m,Nat.mul_comm 2]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 im) 2
  have hj : j%2^(d+1) = neg (d+1) t := by
    apply unique_inverse (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.add_mod_mod,sum,← width,Nat.mod_self]
  rw [at_degree (d:=d+1) (by omega : 0<p) (by omega) t,
    finite,← hj,(tables (d+1)).mul_mod_right,
    (zero_iff (d+1) a j).2 (Nat.dvd_trans div dvd),neg_zero]

private theorem inside {N d t : Nat} (hd : N = 2^d)
    (lo : N < t) (hi : t < 2*N) : t ≠ band t := by
  have h := (Nat.log2_eq_iff (k:=d) (by omega : t≠0)).2 (by
    rw [Nat.pow_succ]; omega)
  unfold band; rw [h]; omega

private theorem after_zero {p t : Nat} (hp : 0 < p) (hz : mul p (t+1) = 0) :
    mul p t = p-1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [← backward_rec a t,hz,mul_zero_left,Nat.succ_sub_one]

variable (work : Nat → Nat → Nat)
  (hwork : ∀ (p n : Nat), 0 < p → 0 < n → n ≠ band n →
    2*p*p + 2*p*(n-1) + work p (n+1) + work (mul p (n+1)) (p-1) ≤ work p n)

include hwork

/-- Follow the first recursive calls from t to u, collecting a lower bound
on their cost. -/
private theorem chain {N d p t u : Nat} (hd : N = 2^d)
    (lo : N < t) (tu : t ≤ u) (hi : u ≤ 2*N) (hp : N < p) :
    (u-t) * (2*N*N + 2*N*N) + work p u ≤ work p t := by
  by_cases h : t = u
  · subst t; simp
  have step := hwork p t (by omega) (by omega) (inside hd lo (by omega))
  have rest := chain hd (show N<t+1 by omega) (by omega : t+1 ≤ u) hi hp
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_of_lt hp)) (Nat.le_of_lt hp)
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_of_lt hp)) (by omega : N ≤ t-1)
  rw [show u-t = u-(t+1)+1 by omega,Nat.succ_mul]
  omega
termination_by u-t

/-- Count q disjoint second calls, one at each multiple of 2^(m+1)
from 0 up to (q−1) * 2^(m+1). -/
private theorem count_diagonal {N d p t m : Nat} (hd : N = 2^d)
    (lo : N < p) (hi : p < 2*N) (short : p < N + 2^(m+1))
    (q : Nat) (start : N < t) (room : t + q * 2^(m+1) + 2 ≤ 2*N + 2^(m+1)) :
    q * work (p-1) (p-1) ≤ work p t := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at room
    let u := 2*N - q*2^(m+1) - 2
    have hu : u+1+1 + q*2^(m+1) = 2*N := by dsimp [u]; omega
    have hz := zero_gap hd lo hi short hu (Nat.dvd_mul_left ..)
    have hp := after_zero (by omega : 0<p) hz
    have step := hwork p u (by omega) (by omega) (inside hd (by omega) (by omega))
    rw [hp] at step
    have first := chain work hwork hd start (by omega : t ≤ u) (by omega) lo
    have rest := ih (by omega : N < u+1) (by have := Nat.two_pow_pos (m+1); omega)
    rw [Nat.succ_mul]
    omega

/-- Each step up the diagonal in this block gains e−m bits of work.
The condition on the end of the block leaves room for the last two
pushes that produce each diagonal call. -/
private theorem grow {N e p m a : Nat} (hd : N = 2^(e+1))
    (hm : m ≤ e) (lo : N < p) (base : 2^a < work p p) (s : Nat)
    (hi : p+s+1 < N + 2^(m+1)) :
    2^(a+s*(e-m)) < work (p+s) (p+s) := by
  induction s with
  | zero => simpa using base
  | succ s ih =>
    have prev := ih (by omega)
    have scale : 2^(e-m) * 2^(m+1) = N := by
      rw [← Nat.pow_add,show e-m+(m+1)=e+1 by omega,hd]
    have le : 2^(m+1) ≤ 2^(e+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have calls := count_diagonal work hwork hd (by omega : N < p+s+1)
      (by omega) (by omega : p+s+1 < N+2^(m+1)) (2^(e-m))
      (by omega : N < p+s+1) (by rw [scale]; omega)
    rw [Nat.succ_sub_one] at calls
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left prev (Nat.two_pow_pos _)) calls

/-- At p=N+1 the first branch alone makes N−1 pushes, each costing
at least 4N². This exceeds 16k³ for k=N/2 and N>2. -/
private theorem bottom {N e : Nat} (hd : N = 2^(e+1)) (large : 2 < N) :
    2^(3*e+4) < work (N+1) (N+1) := by
  have cost := chain work hwork hd (Nat.lt_succ_self N) (by omega : N+1 ≤ 2*N)
    (Nat.le_refl _) (Nat.lt_succ_self N)
  have convert : 2^(3*e+4) = N*(2*N*N) := by
    rw [show 3*e+4 = (e+1) + ((1+(e+1))+(e+1)) by omega, Nat.pow_add,
      Nat.pow_add 2 (1+(e+1)), Nat.pow_add 2 1, ← hd, Nat.pow_one]
  have pos : 0 < 2*N*N := Nat.mul_pos (by omega) (by omega)
  have cmp := Nat.mul_lt_mul_of_pos_right
    (by omega : N < (2*N-(N+1)) + (2*N-(N+1))) pos
  rw [Nat.add_mul] at cmp
  rw [Nat.mul_add] at cost
  rw [convert]
  exact Nat.lt_of_lt_of_le cmp (Nat.le_trans (Nat.le_add_right ..) cost)

/-- Exact exponent from the lower bounds through the complete blocks,
ending at r=2^m−2. The next block has 2^m factors of 2^(e−m). -/
private theorem blocks {N e m : Nat} (hd : N = 2^(e+1)) (large : 2 < N)
    (lo : 2 ≤ m) (hi : m ≤ e) :
    2^(2^m * (e+2-m) + 3) < work (N+2^m-2) (N+2^m-2) := by
  by_cases h : m = 2
  · subst m
    have base := bottom work hwork hd large
    have next := grow work hwork hd (by omega : 1 ≤ e) (Nat.lt_succ_self N) base 1 (by omega)
    rw [show N+2^2-2 = N+1+1 by omega,
      show 2^2*(e+2-2)+3 = 3*e+4+1*(e-1) by omega]
    exact next
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have four : 2^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  have prev := blocks hd large (by omega : 2 ≤ b) (by omega)
  have next := grow work hwork hd (by omega : b ≤ e) (by omega) prev (2^b)
    (by rw [Nat.pow_succ]; omega)
  have exp : 2^(b+1)*(e+2-(b+1))+3 = 2^b*(e+2-b)+3+2^b*(e-b) := by
    rw [Nat.pow_succ, Nat.mul_assoc,
      show 2*(e+2-(b+1)) = (e+2-b)+(e-b) by omega,Nat.mul_add]
    omega
  rw [exp,show N+2^(b+1)-2=N+2^b-2+2^b by rw [Nat.pow_succ]; omega]
  exact next
termination_by m

/-- Cost of a trial, from the lower bound for the two branches of every push. -/
theorem work_gt {e : Nat} (he : 4 ≤ e) :
    2^(2^(e+1)) < work (3*2^e-5) (3*2^e-8) := by
  let N := 2^(e+1)
  have hd : N = 2^(e+1) := rfl
  have scale : N = 2^e * 2 := Nat.pow_succ ..
  have k : 2^4 ≤ 2^e := Nat.pow_le_pow_right (by decide) he
  have half : 2^(e-1) * 2 = 2^e := by
    rw [← Nat.pow_succ,show (e-1).succ=e by omega]
  have prev := blocks work hwork hd (by omega) (by omega : 2 ≤ e-1) (by omega)
  have next := grow work hwork hd (by omega : e-1 ≤ e) (by omega) prev (2^(e-1)-3)
    (by rw [show e-1+1=e by omega]; omega)
  have exp : 2^(e-1)*(e+2-(e-1))+3+(2^(e-1)-3)*(e-(e-1)) = 2^(e+1) := by
    rw [show e+2-(e-1)=3 by omega, show e-(e-1)=1 by omega]; omega
  rw [exp,show N+2^(e-1)-2+(2^(e-1)-3) = 3*2^e-5 by omega] at next
  have start := chain work hwork hd (by omega : N < 3*2^e-8)
    (by omega : 3*2^e-8 ≤ 3*2^e-5) (by omega) (by omega : N < 3*2^e-5)
  omega

end WA0Beeper.Q5
