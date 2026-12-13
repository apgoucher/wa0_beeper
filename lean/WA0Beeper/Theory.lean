import WA0Beeper.Theory.VonNeumannArithmetic
import WA0Beeper.Theory.Choice

/-! The numerical 1-consistency statements in items (3) and (4).
The Σ₁ syntax follows `laver_wa0/RawEndpoint.lean`.
-/

namespace LaverWA0.RawEndpoint
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

private abbrev NT (B : SortContext sig) := FirstOrder.Term sig B [] N

/-- The language has 0, successor, addition and multiplication. Expand
the guard m < n as an arithmetic formula before using a bounded quantifier. -/
def lt {B} (m n : NT B) : Formula sig B [] := .existsE N
  (.equal (.app (σ := sig) .add (.cons (m.weakenBound N)
    (.cons (.app (σ := sig) .succ (.cons (.bvar .here) .nil)) .nil))) (n.weakenBound N))

inductive Bounded : {B : SortContext sig} → Formula sig B [] → Prop where
  | top {B} : Bounded (B := B) .truth
  | bot {B} : Bounded (B := B) .falsum
  | eq {B} (m n : NT B) : Bounded (.equal m n)
  | less {B} (m n : NT B) : Bounded (lt m n)
  | neg {B p} : Bounded (B := B) p → Bounded p.neg
  | and {B p q} : Bounded (B := B) p → Bounded q → Bounded (p.conj q)
  | or {B p q} : Bounded (B := B) p → Bounded q → Bounded (p.disj q)
  | imp {B p q} : Bounded (B := B) p → Bounded q → Bounded (p.imp q)
  | iff {B p q} : Bounded (B := B) p → Bounded q → Bounded (p.iff q)
  | exLt {B p} (t : NT B) : Bounded p →
      Bounded (.existsE N ((lt (.bvar .here) (t.weakenBound N)).conj p))
  | allLt {B p} (t : NT B) : Bounded p →
      Bounded (.forallE N ((lt (.bvar .here) (t.weakenBound N)).imp p))

/-- A possibly empty leading existential block followed by a bounded matrix. -/
inductive SigmaOne : {B : SortContext sig} → Formula sig B [] → Prop where
  | bounded {B p} : Bounded (B := B) p → SigmaOne p
  | ex {B p} : SigmaOne (B := N :: B) p → SigmaOne (.existsE N p)

private theorem lt_arithmetic {B} (a b : NT B) : Item1IntrinsicArithmeticLeaves.Arithmetic (lt a b) :=
  ⟨rfl,rfl⟩

theorem Bounded.arithmetic {B p} (h : Bounded (B := B) p) : Item1IntrinsicArithmeticLeaves.Arithmetic p := by
  induction h with
  | top | bot => trivial
  | eq => rfl
  | less => exact lt_arithmetic ..
  | neg _ ih => exact ih
  | and _ _ ih jh | or _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih,jh⟩
  | exLt _ _ ih | allLt _ _ ih => exact ⟨rfl,lt_arithmetic ..,ih⟩

theorem SigmaOne.arithmetic {B p} (h : SigmaOne (B := B) p) : Item1IntrinsicArithmeticLeaves.Arithmetic p := by
  induction h with
  | bounded h => exact h.arithmetic
  | ex _ ih => exact ⟨rfl,ih⟩

/-- Interpret a numerical sentence in the pure membership language and
embed that language into the language with the wholeness symbol `j`. -/
abbrev translation (e : Sentence sig) : Sentence WholenessProof.lang :=
  WholenessProof.pureSentence (SetArithmetic.sentence ArithmeticPath.canonical e)

/-- Under a presentation of the internal natural numbers, the translation
agrees with ordinary first-order satisfaction in that arithmetic structure. -/
theorem translation_spec {V : Type} {m : V → V → Prop} {I : Structure sig}
    (inh : Nonempty V) (J : V → V) (P : SetArithmetic.Presentation m ArithmeticPath.canonical I)
    (e : Sentence sig) (arith : Item1IntrinsicArithmeticLeaves.Arithmetic e) :
    (translation e).TrueIn (WholenessProof.model inh m J) ↔ e.TrueIn I :=
  (WholenessProof.pureSentence_spec inh m J _).trans (SetArithmetic.sentence_spec P e arith)

/-- Every Σ₁ arithmetic theorem of `T` holds in the standard natural numbers.
Both the quantifier over sentences and the proof trees are external. -/
def OneConsistent (T : Theory WholenessProof.lang) : Prop :=
  ∀ e : Sentence sig, SigmaOne e → HilbertDerivation T [] (translation e) → e.TrueIn fullModel

/-- Reuse every node of the derivation, interpreting its theory leaves in
the stronger theory. -/
def extendProof {σ : Signature.{0,0,0}} {T U : Theory σ} (sub : ∀ s, T s → U s)
    {B} {p : OpenFormula σ B} (h : HilbertDerivation T B p) :
    HilbertDerivation U B p :=
  match h with
  | .logical_axiom a => .logical_axiom a
  | .theory_axiom a => .theory_axiom (sub _ a)
  | .modus_ponens a b => .modus_ponens (extendProof sub a) (extendProof sub b)
  | .forall_generalization a => .forall_generalization (extendProof sub a)
  | .free_strengthening a => .free_strengthening (extendProof sub a)
  | .free_substitution t a => .free_substitution t (extendProof sub a)

theorem OneConsistent.of_subtheory {T U : Theory WholenessProof.lang} (h : OneConsistent U)
    (sub : ∀ s, T s → U s) : OneConsistent T :=
  fun e shape d => h e shape (extendProof sub d)

/-- (4) → (3). Adding Choice can only increase the set of theorems. -/
theorem oneConsistent_zf_of_zfc :
    OneConsistent WholenessProof.ZFCWA0 → OneConsistent WholenessProof.ZFWA0 :=
  fun h => h.of_subtheory (fun _ a => Or.inl a)

end LaverWA0.RawEndpoint
