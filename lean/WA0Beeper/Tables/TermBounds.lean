import WA0Beeper.Tables.LDTerms
import WA0Beeper.Tables.Periods

/-!
# A uniform nonzero level for finite terms

The inverse limit and the compiler both use the absorption argument of
Dougherty and Jech, *Finite left-distributive algebras and embedding
algebras*, Lemma 2.7 and Theorem 4.4. The level depends only on a period
bound and the depth of the terms. No individual term has to be chosen yet.
-/

namespace WA0Beeper.LDTerm

open FiniteTable (BinaryFamily)

/-- Evaluate in a finite table with generator 1. -/
def tableEval {s : Nat} (T : FiniteTable s) (t : LDTerm) : Nat :=
  t.eval T.mul (1 % s)

theorem tableEval_lt {s : Nat} (T : FiniteTable s) (t : LDTerm) : t.tableEval T < s := by
  cases t with
  | gen => exact Nat.mod_lt _ T.positive
  | app _ _ => exact T.mul_lt _ _

theorem tableEval_project (A : BinaryFamily) {n m : Nat} (h : n ≤ m) (t : LDTerm) :
    t.tableEval (A m) % 2^n = t.tableEval (A n) := by
  have div := Nat.pow_dvd_pow 2 h
  induction t with
  | gen => exact Nat.mod_mod_of_dvd 1 div
  | app a b ha hb =>
    change (A m).mul (a.tableEval (A m)) (b.tableEval (A m)) % 2^n =
      (A n).mul (a.tableEval (A n)) (b.tableEval (A n))
    rw [(A m).projection (A n) div, ← ha, ← hb, (A n).mul_mod_left, (A n).mul_mod_right]

/-- A left-associated word in n+1 copies of the generator represents n+1. -/
def numeral : Nat → LDTerm
  | 0 => .gen
  | n+1 => .app (numeral n) .gen

theorem numeral_eval {s : Nat} (T : FiniteTable s) (n : Nat) :
    (numeral n).tableEval T = (n+1) % s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.mul ((numeral n).tableEval T) (1 % s) = _
    rw [ih, T.mul_mod_right, T.mul_mod_left, T.mul_one]

theorem numeral_depth (n : Nat) : (numeral n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, depth, ih]

/-- If the first row in A_(w k) has period at least 2^k, each use of w
extends by one the depth of the protected terms. -/
def level (w : Nat → Nat) : Nat → Nat
  | 0 => 1
  | d+1 => w (level w d)

theorem survivesAtLevel (A : BinaryFamily) (w : Nat → Nat)
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p)
    (d : Nat) (t : LDTerm) (fit : t.depth ≤ d) : t.tableEval (A (level w d)) ≠ 0 := by
  have survives (k : Nat) : (comb k).tableEval (A (level w k)) ≠ 0 := by
    induction k with
    | zero => exact (by decide : 1 % (2^1) ≠ 0)
    | succ k ih =>
      let m := level w k
      obtain ⟨p, hp⟩ := (A (w m)).exists_firstZero 1
      obtain ⟨e, eBound, ep⟩ := FiniteTable.period_is_power_two A _ _ _ hp
      have me : m ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ep ▸ period m p hp)
      intro zero
      change (A (w m)).mul (1 % 2^(w m)) ((comb k).tableEval (A (w m))) = 0 at zero
      rw [FiniteTable.mul_mod_left] at zero
      have pd := Nat.dvd_of_mod_eq_zero (((A (w m)).firstZero_iff_mod hp _).mp zero)
      rw [ep] at pd
      have md := Nat.dvd_trans (Nat.pow_dvd_pow 2 me) pd
      apply ih
      exact (tableEval_project A (Nat.le_trans me eBound) (comb k)).symm.trans (Nat.mod_eq_zero_of_dvd md)
  let T := A (level w d)
  have absorbs (a : LDTerm) (ha : a.depth ≤ d) :
      T.mul (a.tableEval T) ((comb d).tableEval T) = (comb (d+1)).tableEval T :=
    absorb T.mul_distrib _ a d ha
  have same := (absorbs (comb d) (Nat.le_of_eq (comb_depth d))).trans (absorbs t fit).symm
  intro zero
  rw [zero, T.zero_mul, Nat.mod_eq_of_lt (tableEval_lt ..)] at same
  rcases T.row_grows _ _ (tableEval_lt T (comb d)) with hz | gt
  · exact survives d (same.symm.trans hz)
  · rw [same] at gt
    exact Nat.lt_irrefl _ gt

end WA0Beeper.LDTerm
