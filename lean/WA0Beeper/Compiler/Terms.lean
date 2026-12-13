import WA0Beeper.Tables.Actions
import WA0Beeper.Tables.TermBounds

/-! For bounded-depth terms, the uniform nonzero level places every
requested action below the table ceiling. Projection then makes these
actions stable in every larger table. -/

namespace LaverWA0

open WA0Beeper (FiniteTable LDTerm)
open WA0Beeper.FiniteTable (BinaryFamily act le_act_iff)
open WA0Beeper.LDTerm (level survivesAtLevel tableEval_project numeral numeral_eval numeral_depth)

/-- The compiler uses one-generator LD terms to name the actions on a route. -/
abbrev Term := LDTerm

abbrev Term.eval {s : Nat} (T : FiniteTable s) (t : Term) := t.tableEval T

/-- A positive table key has a term whose depth is independent of the table degree. -/
theorem positiveKey {a : Nat} (positive : 0 < a) :
    ∃ t : Term, t.depth < a ∧ ∀ (A : BinaryFamily) m, t.eval (A m) = a % 2^m := by
  refine ⟨numeral (a-1),by rw [numeral_depth]; omega,?_⟩
  intro A m
  rw [Term.eval, numeral_eval, show a-1+1 = a by omega]

/-- Restricting a term to a smaller table clips its index action at that level. -/
theorem cappedProjection (A : BinaryFamily) (t : Term) {x m q : Nat} (mq : m ≤ q) :
    act A m (t.eval (A m)) x = min m (act A q (t.eval (A q)) x) := by
  have readAt (r s : Nat) (rs : r ≤ s) :
      (A r).mul (t.eval (A s)) (2^x) = (A r).mul (t.eval (A r)) (2^x) := by
    change (A r).mul (t.tableEval (A s)) (2^x) = (A r).mul (t.tableEval (A r)) (2^x)
    rw [← (A r).mul_mod_left (t.tableEval (A s)) (2^x), tableEval_project A rs]
  have agree (r : Nat) (rm : r ≤ m) :
      r ≤ act A q (t.eval (A q)) x ↔ r ≤ act A m (t.eval (A m)) x := by
    rw [le_act_iff A q _ x r (Nat.le_trans rm mq), le_act_iff A m _ x r rm,
      readAt r q (Nat.le_trans rm mq), readAt r m rm]
  have cap := FiniteTable.act_le A m (t.eval (A m)) x
  have lower := (agree _ cap).mpr (Nat.le_refl _)
  have upper := (agree (min m (act A q (t.eval (A q)) x)) (Nat.min_le_left ..)).mp (Nat.min_le_right ..)
  omega

/-- A successful finite read certifies its own stability in every larger table. -/
theorem stableAbove (A : BinaryFamily) (t : Term) {x m q : Nat}
    (below : act A m (t.eval (A m)) x < m) (mq : m ≤ q) :
    act A q (t.eval (A q)) x = act A m (t.eval (A m)) x := by
  have eq := cappedProjection A t (x := x) mq
  omega

/-- A period modulus computes a stage for the actions of every term up to
the given depth on every index through lastIndex. -/
theorem stableActionsAt (A : BinaryFamily) (w : Nat → Nat)
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p)
    (depth lastIndex : Nat) :
    let m := level w (max depth (2^lastIndex) + 1)
    ∀ t : Term, t.depth ≤ depth → ∀ x, x ≤ lastIndex →
      act A m (t.eval (A m)) x < m ∧
      ∀ q, m ≤ q → act A q (t.eval (A q)) x = act A m (t.eval (A m)) x := by
  intro m
  have survives := survivesAtLevel A w period (max depth (2^lastIndex) + 1)
  intro t ht x hx
  let probe := LDTerm.app t (numeral (2^x - 1))
  have powBound := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have fits : probe.depth ≤ max depth (2^lastIndex) + 1 := by
    change max t.depth (numeral (2^x - 1)).depth + 1 ≤ _
    rw [numeral_depth]
    omega
  have nz := survives probe fits
  have pos := Nat.two_pow_pos x
  change (A m).mul (t.eval (A m)) ((numeral (2^x-1)).tableEval (A m)) ≠ 0 at nz
  rw [numeral_eval, show 2^x - 1 + 1 = 2^x by omega, FiniteTable.mul_mod_right] at nz
  have below : act A m (t.eval (A m)) x < m :=
    Nat.lt_of_not_ge (fun h => nz ((le_act_iff A m _ x m (Nat.le_refl _)).mp h))
  exact ⟨below, fun q mq => stableAbove A t below mq⟩

end LaverWA0

namespace LaverWA0.ArithmeticPath

abbrev U := WA0Beeper.FiniteTable.UnboundedPeriods WA0Beeper.tables

end LaverWA0.ArithmeticPath
