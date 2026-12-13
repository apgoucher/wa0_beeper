import WA0Beeper.Arithmetic.Witness
import WA0Beeper.Trials

/-!
# Arbitrary cyclic LD tables as arithmetic witnesses

The arithmetic witness only specifies a finite table with the two defining
equations and a nonzero entry. We derive that its size must be a power of
two. This avoids having to encode exponentiation or the table construction
in the arithmetic sentence.
-/

set_option autoImplicit false

namespace WA0Beeper

namespace FiniteTable

variable {N : Nat} (T : FiniteTable N)

/-- Equality at columns q and 2q propagates to columns N and N+q. -/
private theorem zero_of_repeat {a q : Nat} (le : q ≤ N)
    (same : T.mul a q = T.mul a (q+q)) : T.mul a q = 0 := by
  have extend (b : Nat) : T.mul a (q+b) = T.mul a (q+q+b) := by
    induction b with
    | zero => exact same
    | succ b ih => rw [Nat.add_succ, Nat.add_succ, T.row_recurrence, ih, ← T.row_recurrence]
  have h := extend (N-q)
  have zero : T.mul a N = 0 := by rw [← T.mul_mod_right a N, Nat.mod_self, T.mul_zero]
  rw [show q + (N-q) = N by omega, show q + q + (N-q) = N + q by omega,
    T.periodic_of_zero zero, zero] at h
  exact h.symm

/-- If h divides N, the only multiple of h strictly between N-2h and N
is N-h. -/
private theorem last_multiple {h x : Nat} (hd : h ∣ N) (lt : x < N)
    (near : N < x + h*2) (hx : x % h = 0) : x + h = N := by
  have diff := Nat.sub_mod_eq_zero_of_mod_eq ((Nat.mod_eq_zero_of_dvd hd).trans hx.symm)
  rcases multiple_below_twice (by omega : N-x < h*2) diff with e|e <;> omega

/-- Suppose h = 2^d divides N. All rows strictly above N-2h have period
dividing h. Project onto the h-element table. Every positive entry of one
of these rows which projects to zero must be exactly N-h. -/
theorem upper_period (d : Nat) (hd : 2^d ∣ N) (r : Nat)
    (lt : r < N) (near : N < r + 2^d*2) : T.mul r (2^d) = 0 := by
  have alternatives (b : Nat) (hz : (tables d).mul r b = 0) :
      T.mul r b = 0 ∨ T.mul r b + 2^d = N := by
    rcases T.row_grows _ b lt with zero|gt
    · exact .inl zero
    · exact .inr (last_multiple hd (T.mul_lt ..) (by omega) (by rw [T.projection _ hd, hz]))
  by_cases hr : r % 2^d = 0
  · have hr' := last_multiple hd lt near hr
    have hz : (tables d).mul r (2^d) = 0 := by
      rw [← (tables d).mul_mod_right r (2^d), Nat.mod_self, (tables d).mul_zero]
    rcases alternatives _ hz with zero|eq
    · exact zero
    · rcases T.row_grows r (2^d) lt with h|h <;> omega
  -- For a nonzero projected row its period q is a proper divisor of h,
  -- so 2q still divides h. The two entries at q and 2q cannot both be N-h.
  obtain ⟨q,hq⟩ := (tables d).exists_firstZero r
  have projected : (tables d).FirstZero (r % 2^d) q := by
    simpa only [FirstZero, mul_mod_left] using hq
  have bound := (tables d).period_bound (Nat.mod_lt _ (Nat.two_pow_pos d)) projected
  obtain ⟨k,_,eq⟩ := period_is_power_two tables d r q hq
  have kd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^k < 2^d)
  have dv : q+q ∣ 2^d := by
    rw [eq, ← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow _ kd
  have hz : T.mul r (q+q) = 0 := by
    have zq := hq.2.1
    rcases alternatives q zq with zero|nq
    · rw [T.periodic_of_zero zero, zero]
    have z2 : (tables d).mul r (q+q) = 0 := by
      rw [(tables d).periodic_of_zero zq, zq]
    rcases alternatives _ z2 with zero|n2
    · exact zero
    · have h := T.zero_of_repeat (q := q) (a := r) (by
        have := Nat.le_of_dvd T.positive hd
        omega) (by omega)
      rw [T.periodic_of_zero h, h]
  rw [T.reduce_period hz, Nat.mod_eq_zero_of_dvd dv, T.mul_zero]

include T in
/-- Each power of two no larger than N divides N. The row at N-2h
advances one place at a time up to its first zero, since all subsequent
rows have period dividing h. -/
theorem two_pow_dvd (d : Nat) (le : 2^d ≤ N) : 2^d ∣ N := by
  induction d with
  | zero => exact Nat.one_dvd _
  | succ d ih =>
    rw [Nat.pow_succ] at le ⊢
    have div := ih (by omega)
    let a := N - 2^d*2
    have adiv : 2^d ∣ a := Nat.dvd_sub div (Nat.dvd_mul_right _ _)
    have entry (b : Nat) (pos : 0 < b) (lt : b ≤ 2^d*2) :
        T.mul a b = (a+b) % N := by
      induction b, pos using Nat.le_induction with
      | base => exact T.mul_one a
      | succ b pb rec =>
        have inside : a+b < N := by unfold a; omega
        have hz := T.upper_period d div (a+b) inside (by unfold a; omega)
        have shift : T.mul (a+b) (a+1) = T.mul (a+b) 1 := by
          obtain ⟨v,hv⟩ := adiv
          exact hv.symm ▸ T.periodic_multiple hz v 1
        rw [T.row_recurrence, rec (by omega), Nat.mod_eq_of_lt inside, shift, T.mul_one,
          Nat.add_assoc]
    apply T.firstZero_dvd_size (a := a)
    have := Nat.two_pow_pos d
    refine ⟨by omega, ?_, ?_⟩
    · rw [entry _ (by omega) (Nat.le_refl _), show a + 2^d*2 = N by unfold a; omega,
        Nat.mod_self]
    · intro b pos lt
      rw [entry b pos (Nat.le_of_lt lt), Nat.mod_eq_of_lt (by unfold a; omega : a+b < N)]
      omega

include T in
/-- The two defining laws of a finite Laver table force its size to be
a power of two. -/
theorem size_eq_two_pow : N = 2^N.log2 := by
  have ne := Nat.ne_of_gt T.positive
  apply Nat.eq_of_dvd_of_lt_two_mul ne (T.two_pow_dvd _ (Nat.log2_self_le ne))
  rw [Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.lt_log2_self

end FiniteTable

namespace DoughertyJech

theorem tableWitness_iff (K : Nat) :
    TableWitness K ↔ ∃ d, (tables d).mul 1 K ≠ 0 := by
  constructor
  · rintro ⟨N,T,h⟩
    obtain ⟨d,hd⟩ : ∃ d, N = 2^d := ⟨N.log2, T.size_eq_two_pow⟩
    subst N
    exact ⟨d, by rwa [← T.mul_unique (tables d)]⟩
  · rintro ⟨d,h⟩
    exact ⟨_,tables d,h⟩

theorem firstRowUnbounded_of_witnesses (h : ∀ K, 0 < K → TableWitness K) :
    FirstRowUnbounded :=
  firstRow_iff.mpr fun k => (tableWitness_iff _).mp (h _ (Nat.two_pow_pos k))

end DoughertyJech
end WA0Beeper
