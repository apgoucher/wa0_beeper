-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/FinitePeriods.lean.
import WA0Beeper.Tables.Finite

set_option autoImplicit false

namespace WA0Beeper.FiniteTable

theorem multiple_below_twice {v n : Nat} (hv : v < n * 2) (hmod : v % n = 0) :
    v = 0 ∨ v = n := by
  by_cases hlt : v < n
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    exact Or.inl hmod
  · have hle : n ≤ v := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : v - n < n)] at hmod
    exact Or.inr (by omega)

variable {size : Nat}

theorem firstZero_le_of_zero (T : FiniteTable size) {a p b : Nat}
    (hp : T.FirstZero a p) (hb : 0 < b) (hz : T.mul a b = 0) : p ≤ b := by
  by_cases h : p ≤ b
  · exact h
  · exact False.elim (hp.2.2 b hb (by omega) hz)

/-- The positive entries before the first return increase strictly above the row index. -/
theorem period_bound {N : Nat} (T : FiniteTable N) {x q : Nat} (hx : x < N)
    (per : T.FirstZero x q) : x + q ≤ N := by
  have lower (k : Nat) (pos : 0 < k) (lt : k < q) : x+k ≤ T.mul x k := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact (T.row_grows x 1 hx).resolve_left (per.2.2 1 (by decide) lt)
      | succ k =>
        exact Nat.le_trans (Nat.succ_le_succ (ih (by omega) (by omega)))
          (T.firstZero_strict per (by omega) (Nat.lt_succ_self _) lt)
  by_cases q = 1
  · omega
  · have qp := per.1
    have := lower (q-1) (by omega) (by omega)
    have := T.mul_lt x (q-1)
    omega

/-- On doubling the table size, a row's least period stays fixed or doubles.
This is derived from projection and strict increase before the first zero. -/
theorem period_stays_or_doubles (T : FiniteTable (size * 2)) (U : FiniteTable size)
    {a p q : Nat} (hp : T.FirstZero a p) (hq : U.FirstZero a q) :
    p = q ∨ p = 2 * q := by
  have hdiv : size ∣ size * 2 := ⟨2, rfl⟩
  have hpzero : U.mul a p = 0 := by
    rw [← T.projection U hdiv, hp.2.1, Nat.zero_mod]
  have hqp : q ≤ p := U.firstZero_le_of_zero hq hp.1 hpzero
  have hqdiv : p % q = 0 := (U.firstZero_iff_mod hq p).mp hpzero
  have htwo : p ≤ 2 * q := by
    by_cases h : p ≤ 2 * q
    · exact h
    · have hqz : T.mul a q % size = 0 := by rw [T.projection U hdiv, hq.2.1]
      have h2qz : T.mul a (2 * q) % size = 0 := by
        rw [T.projection U hdiv]
        apply (U.firstZero_iff_mod hq (2 * q)).mpr
        simp
      have hqne := hp.2.2 q hq.1 (by omega)
      have h2qne := hp.2.2 (2 * q) (by have := hq.1; omega) (by omega)
      have hqvalue : T.mul a q = size := by
        rcases multiple_below_twice (T.mul_lt a q) hqz with hz | he
        · exact False.elim (hqne hz)
        · exact he
      have h2qvalue : T.mul a (2 * q) = size := by
        rcases multiple_below_twice (T.mul_lt a (2 * q)) h2qz with hz | he
        · exact False.elim (h2qne hz)
        · exact he
      have hstrict := T.firstZero_strict hp hq.1 (by have := hq.1; omega)
        (by omega : 2 * q < p)
      rw [hqvalue, h2qvalue] at hstrict
      omega
  by_cases he : p = 2 * q
  · exact Or.inr he
  · have hlt : p < q * 2 := by omega
    rcases multiple_below_twice hlt hqdiv with hz | heq
    · have := hp.1
      omega
    · exact Or.inl heq

abbrev BinaryFamily := ∀ n : Nat, FiniteTable (2 ^ n)

/-- A threshold used both for separating terms and for running the compiler. -/
abbrev Meets (T : FiniteTable size) (k : Nat) := ∀ p, T.FirstZero 1 p → 2^k ≤ p

abbrev UnboundedPeriods (A : BinaryFamily) := ∀ k, ∃ d, (A d).Meets k

theorem period_is_power_two (family : BinaryFamily) (m a p : Nat)
    (hp : (family m).FirstZero a p) : ∃ k, k ≤ m ∧ p = 2 ^ k := by
  induction m generalizing p with
  | zero =>
      have hle := (family 0).firstZero_le_of_zero hp (by decide : 0 < 2 ^ 0)
        (by rw [← (family 0).mul_mod_right a (2 ^ 0), Nat.mod_self, (family 0).mul_zero])
      have hpos := hp.1
      exact ⟨0, Nat.le_refl _, by omega⟩
  | succ m ih =>
      obtain ⟨q, hq⟩ := (family m).exists_firstZero a
      obtain ⟨k, hkm, hk⟩ := ih q hq
      have hd := period_stays_or_doubles (family (m + 1)) (family m) hp hq
      rcases hd with heq | hdouble
      · exact ⟨k, by omega, heq.trans hk⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [hdouble, hk, Nat.pow_succ, Nat.mul_comm]

end WA0Beeper.FiniteTable
