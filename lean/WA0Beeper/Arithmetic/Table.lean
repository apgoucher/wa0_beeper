import WA0Beeper.Arithmetic.Bounded
import WA0Beeper.Arithmetic.Encoding

/-!
# A family of Σ₁ sentences witnessing nonzero Laver table entries

There are only three unbounded quantifiers, for the size and two fields
of the Gödel code. Every table lookup is expanded into the bounded
remainder computation from `Arithmetic.Bounded`.
-/

namespace WA0Beeper.Arithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder LaverWA0.RawEndpoint
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

structure CodeExpr (B : Context) where
  size : Expr B
  a : Expr B
  b : Expr B

namespace CodeExpr

variable {B : Context} {I : Structure sig} (c : CodeExpr B) (A : NumberSystem I) (η : Valuation I B)

def eval : InternalCode I := ⟨value c.size η, value c.a η, value c.b η⟩

/-- Keep referring to the same three fields under a new binder. -/
def lift : CodeExpr (N::B) := ⟨up c.size, up c.a, up c.b⟩

@[simp] theorem eval_lift (x : Number I) : c.lift.eval (push η x) = c.eval η := by
  simp only [eval, lift, value_up]

@[simp] theorem value_size : value c.size η = (c.eval η).size := rfl

/-- Introduce the entry at (x,y) as the newest variable in `body`. -/
def read (x y : Expr B) (body : Delta (N::B)) : Delta B :=
  .letRem c.a (suc (mul (suc (add (mul c.size x) y)) c.b)) body

@[simp] theorem holds_read (x y : Expr B) (body : Delta (N::B)) :
    (c.read x y body).holds A η ↔
      body.holds A (push η ((c.eval η).entry A (value x η) (value y η))) := by
  simp only [read, Delta.holds_letRem, value_suc, value_mul, value_add]
  rfl

def closed : Delta B :=
  .allLt c.size (.allLt c.lift.size
    (c.lift.lift.read (up here) here (.less here c.lift.lift.lift.size)))

@[simp] theorem holds_closed : c.closed.holds A η ↔ (c.eval η).Closed A := by
  simp only [closed, InternalCode.Closed, Delta.holds_allLt, holds_read,
    Delta.holds_less, value_size, eval_lift, value_up, value_here]

/-- Bind, in order, yz, x(yz), xy, xz and (xy)(xz).
The final equality compares the fifth result with the second. -/
def ldAt (x y z : Expr B) : Delta B :=
  c.read y z (
    c.lift.read (up x) here (
      c.lift.lift.read (up (up x)) (up (up y)) (
        c.lift.lift.lift.read (up (up (up x))) (up (up (up z))) (
          c.lift.lift.lift.lift.read (up here) here (
            .eq here (up (up (up here))))))))

@[simp] theorem holds_ldAt (x y z : Expr B) :
    (c.ldAt x y z).holds A η ↔
      (c.eval η).entry A ((c.eval η).entry A (value x η) (value y η))
        ((c.eval η).entry A (value x η) (value z η)) =
      (c.eval η).entry A (value x η) ((c.eval η).entry A (value y η) (value z η)) := by
  simp only [ldAt, holds_read, eval_lift, Delta.holds_eq, value_here, value_up]

def ld : Delta B :=
  .allLt c.size (.allLt c.lift.size (.allLt c.lift.lift.size
    (c.lift.lift.lift.ldAt (up (up here)) (up here) here)))

@[simp] theorem holds_ld : c.ld.holds A η ↔ (c.eval η).LD A := by
  simp only [ld, InternalCode.LD, Delta.holds_allLt, holds_ldAt,
    value_size, eval_lift, value_up, value_here]

/-- Reducing 1 modulo the size also covers the one-element table. -/
def rightOne : Delta B :=
  .letRem (num 1) c.size (.allLt c.lift.size
    (c.lift.lift.read here (up here) (.remEq (suc (up here)) c.lift.lift.lift.size here)))

@[simp] theorem holds_rightOne : c.rightOne.holds A η ↔ (c.eval η).RightOne A := by
  simp only [rightOne, InternalCode.RightOne, Delta.holds_allLt, Delta.holds_letRem,
    holds_read, Delta.holds_remEq, value_size, eval_lift, value_num, value_up, value_here, value_suc]

def valid : Delta B :=
  .conj (.less (num 0) c.size) (.conj c.closed (.conj c.ld c.rightOne))

@[simp] theorem holds_valid : c.valid.holds A η ↔ (c.eval η).Valid A := by
  simp only [valid, InternalCode.Valid, Delta.holds_conj, Delta.holds_less, value_num, value_size, Number.numeral,
    holds_closed, holds_ld, holds_rightOne]

def nonzero (K : Nat) : Delta B :=
  .letRem (num 1) c.size (.letRem (num K) c.lift.size
    (c.lift.lift.read (up here) here (.neg (.eq here (num 0)))))

@[simp] theorem holds_nonzero (K : Nat) : (c.nonzero K).holds A η ↔ (c.eval η).Nonzero A K := by
  simp only [nonzero, InternalCode.Nonzero, Delta.holds_letRem, holds_read, Delta.holds_neg, Delta.holds_eq,
    value_size, eval_lift, value_num, value_up, value_here, ne_eq, Number.numeral]

end CodeExpr

/-- Under ∃size ∃a ∃b the last binder holds b. -/
def fields : CodeExpr [N,N,N] := ⟨up (up here), up here, here⟩

/-- Include the bounded test `extra` alongside the table axioms. -/
def tableSentence (extra : Delta [N,N,N]) : Prefix [] :=
  .ex (.ex (.ex (.matrix (.conj fields.valid extra))))

theorem tableSentence_spec {I : Structure sig} (A : NumberSystem I) (extra : Delta [N,N,N]) :
    (tableSentence extra).raw.TrueIn I ↔
      ∃ s a b : Number I, (InternalCode.mk s a b).Valid A ∧
        extra.holds A (push (push (push Env.empty s) a) b) := by
  change (tableSentence extra).holds A Env.empty ↔ _
  simp only [tableSentence, Prefix.holds_ex, Prefix.holds_matrix,
    Delta.holds_conj, CodeExpr.holds_valid]
  rfl

def witnessSentence (K : Nat) : Sentence sig := (tableSentence (fields.nonzero K)).raw

theorem witnessSentence_sigmaOne (K : Nat) : SigmaOne (witnessSentence K) :=
  (tableSentence (fields.nonzero K)).sigmaOne

/-- Satisfaction in the internal number system of an arbitrary set model.
The code and every variable in its validity conditions range over that model. -/
theorem witnessSentence_internal {I : Structure sig} (A : NumberSystem I) (K : Nat) :
    (witnessSentence K).TrueIn I ↔ ∃ c : InternalCode I, c.Valid A ∧ c.Nonzero A K := by
  rw [witnessSentence, tableSentence_spec A]
  simp only [CodeExpr.holds_nonzero]
  constructor
  · rintro ⟨s,a,b,h,hn⟩
    exact ⟨⟨s,a,b⟩,h,hn⟩
  · rintro ⟨⟨s,a,b⟩,h,hn⟩
    exact ⟨s,a,b,h,hn⟩

theorem witnessSentence_spec (K : Nat) :
    (witnessSentence K).TrueIn fullModel ↔ TableWitness K := by
  rw [witnessSentence_internal standard, ← Code.exists_iff]
  simp only [InternalCode.Nonzero, Number.numeral_fullModel]
  constructor
  · rintro ⟨⟨s,a,b⟩,h,hn⟩
    exact ⟨⟨s,a,b⟩,h,hn⟩
  · rintro ⟨⟨s,a,b⟩,h,hn⟩
    exact ⟨⟨s,a,b⟩,h,hn⟩

/-- One-consistency converts a proof of the arithmetized sentence to an
actual finite table. -/
theorem witness_of_proof {T : Theory LaverWA0.WholenessProof.lang}
    (h : OneConsistent T) (K : Nat)
    (d : HilbertDerivation T [] (translation (witnessSentence K))) : TableWitness K :=
  (witnessSentence_spec K).mp (h _ (witnessSentence_sigmaOne K) d)

end WA0Beeper.Arithmetic
