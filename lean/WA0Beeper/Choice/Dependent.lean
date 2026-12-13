import WA0Beeper.Choice.GroundEmbeddings
import WA0Beeper.Theory.Ordinals

/-!
# Dependent choice

The rule r can inspect the entire sequence built so far. Every sequence,
including each restriction of the final sequence to a proper initial
segment, is coded by an actual set of ordered pairs in the model.
The forcing argument uses the pure formula below to transfer
dependent choice between successive generic extensions.
-/

namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds rename holds_rename)

variable {V : Type} (m : V → V → Prop)

/-- The graph s has domain d, range contained in X and no stray elements. -/
def Seq (s d X : V) : Prop :=
  Functional m s ∧
  (∀ i, m i d → ∃ y, m y X ∧ Entry m s i y) ∧
  (∀ p, m p s → ∃ i y, m i d ∧ m y X ∧ Ordered m i y p)

/-- The history passed to r at d is exactly f restricted to d. -/
def DC (κ : V) : Prop :=
  ∀ X r, (∃ x, m x X) →
    (∀ d, m d κ → ∀ s, Seq m s d X → ∃ y, m y X ∧ Entry m r s y) →
    ∃ f, Seq m f κ X ∧ ∀ d, m d κ → ∃ s y, Seq m s d X ∧
      (∀ i, m i d → ∀ z, Entry m s i z → Entry m f i z) ∧
      Entry m f d y ∧ Entry m r s y

def seqFormula {n} (s d X : Fin n) : HF.Formula n :=
  andF (functional s)
    (andF (.all (.imp (.mem 0 d.succ)
      (ex (andF (.mem 0 X.succ.succ) (entry s.succ.succ 1 0)))))
      (.all (.imp (.mem 0 s.succ) (ex (ex
        (andF (.mem 1 d.succ.succ.succ)
          (andF (.mem 0 X.succ.succ.succ) (ordered 1 0 2))))))))

theorem eval_seq {n} (s d X : Fin n) (ρ : Fin n → V) :
    Holds m (seqFormula s d X) ρ ↔ Seq m (ρ s) (ρ d) (ρ X) := by
  simp only [seqFormula,eval_and,eval_functional,eval_all,eval_imp,eval_mem,eval_ex,
    eval_entry,eval_ordered,Fin.cases_zero,Fin.cases_succ]
  rfl

-- Both subformulas start with the slots [r, X, κ].
private def total : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (seqFormula 0 1 3)
    (ex (andF (.mem 0 4) (entry 3 1 0))))))

def solution : HF.Formula 3 :=
  -- After binding f, d, s and y the slots are [y, s, d, f, r, X, κ].
  let extendsF : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  ex (andF (seqFormula 0 3 2) (.all (.imp (.mem 0 4) (ex (ex
    (andF (seqFormula 1 2 5) (andF extendsF (andF (entry 3 2 0) (entry 4 1 0)))))))))

theorem solution_spec (r X κ : V) :
    Holds m solution (SetArithmetic.three r X κ) ↔
      ∃ f, Seq m f κ X ∧ ∀ d, m d κ → ∃ s y, Seq m s d X ∧
        (∀ i, m i d → ∀ z, Entry m s i z → Entry m f i z) ∧
        Entry m f d y ∧ Entry m r s y := by
  simp only [solution,eval_ex,eval_and,eval_all,eval_imp,eval_mem,eval_seq,eval_entry]
  rfl

def dcFormula : HF.Formula 1 :=
  .all (.all (.imp (ex (.mem 0 2)) (.imp total solution)))

theorem eval_dc (κ : V) : Holds m dcFormula (fun _ => κ) ↔ DC m κ := by
  simp only [dcFormula,total,solution,eval_all,eval_imp,eval_ex,eval_mem,eval_and,
    eval_seq,eval_entry]
  rfl

end WA0Beeper.Choice
