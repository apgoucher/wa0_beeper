import WA0Beeper.Compiler.Syntax

/-! Compactness for the intermediate calculus with named cutoffs. A stage can
contain an entire schema, e.g. transfer instances for formulas at that stage.
The proof returned by Henkin completeness uses only finitely many stages.
The graph symbol is shared even when successive finite models are unrelated. -/

namespace LaverWA0.CutoffCompactness

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open YesMetaZFC.Automation.SyntaxNatCoding

inductive Kind | num | raw | cls deriving DecidableEq
inductive Func | zero | succ | add | mul | numeralName | graph | cutoff (i : Nat)
inductive Rel | member | belongs | below | graphAt | equivName

abbrev language : Signature where
  SortSymbol := Kind
  FuncSymbol := Func
  RelSymbol := Rel
  funcDomain
    | .succ | .numeralName => [.num]
    | .add | .mul => [.num, .num]
    | _ => []
  funcCodomain
    | .graph => .cls
    | .numeralName | .cutoff _ => .raw
    | _ => .num
  relDomain
    | .member | .below | .equivName => [.raw, .raw]
    | .belongs => [.raw, .cls]
    | .graphAt => [.cls, .raw, .raw]

def coding : SymbolCoding language where
  sort := ⟨fun s => match s with | .num => 0 | .raw => 1 | .cls => 2,
    by intro a b eq; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with
    | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3 | .numeralName => 4
    | .graph => 5 | .cutoff i => i + 6,
    by intro a b eq; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun r => match r with
    | .member => 0 | .belongs => 1 | .below => 2 | .graphAt => 3 | .equivName => 4,
    by intro a b eq; cases a <;> cases b <;> simp_all⟩

abbrev graph {B F : SortContext language} : Term language B F .cls := Term.app (σ := language) .graph .nil
abbrev cutoff (i : Nat) : Term language [] [] .raw := Term.app (σ := language) (.cutoff i) .nil

/-- Both atomic sentences refer to the same cutoffs, and every graph assertion
uses the very same class constant, including across different path indices. -/
def link (i : Nat) : Sentence language :=
  .conj (.rel .below (.cons (cutoff i) (.cons (cutoff (i+1)) .nil)))
    (.rel .graphAt (.cons graph (.cons (cutoff i) (.cons (cutoff (i+1)) .nil))))

abbrev Model := Structure.{0,0,0,0} language

def advances (M : Model) (g : M.Carrier .cls) (x y : M.Carrier .raw) : Prop :=
  M.relInterp .below (.cons x (.cons y .nil)) ∧
  M.relInterp .graphAt (.cons g (.cons x (.cons y .nil)))

theorem link_true (M : Model) (i : Nat) :
    (link i).TrueIn M ↔ advances M (M.funcInterp .graph .nil)
      (M.funcInterp (.cutoff i) .nil) (M.funcInterp (.cutoff (i+1)) .nil) := Iff.rfl

abbrev Background := Theory language

private abbrev rawMembership : Item1Comprehension.Membership language .raw .cls := ⟨.belongs, rfl⟩

/-- Full class comprehension with raw, numerical and class parameters. The
new class variable is fresh, even if the body quantifies over classes. -/
def comprehension {F : SortContext language} (body : OpenFormula language (.raw :: F)) :
    Sentence language :=
  Metatheory.Formula.forall_close (Item1Comprehension.comprehension rawMembership body)

private theorem specializeClosure {M : Model} {F : SortContext language} (a : OpenFormula language F)
    (closed : (Metatheory.Formula.forall_close a).TrueIn M)
    (env : Env M [] F) : a.satisfies env := by
  induction F with
  | nil =>
    have same : env = Env.empty := by
      apply Env.ext <;> intro _ v <;> cases v
    exact same ▸ closed
  | cons t F ih =>
    let tail : Env M [] F := ⟨env.boundVal, fun v => env.freeVal (.there v)⟩
    have full : a.satisfies (tail.pushFree (env.freeVal (.here : Variable (t::F) t))) :=
      (Formula.satisfies_forallFreeTop tail a).mp
        (ih (a.forallFreeTop t) closed tail) _
    have same : tail.pushFree (env.freeVal (.here : Variable (t::F) t)) = env := by
      apply Env.ext
      · intro _ v; cases v
      · intro _ v; cases v <;> rfl
    exact same ▸ full

theorem classOfFormula {M : Model} {F : SortContext language}
    (body : OpenFormula language (.raw :: F)) (holds : (comprehension body).TrueIn M)
    (env : Env M [] F) :
    ∃ C : M.Carrier .cls, ∀ x : M.Carrier .raw,
      M.relInterp .belongs (.cons x (.cons C .nil)) ↔ body.satisfies (env.pushFree x) := by
  obtain ⟨C, hC⟩ := specializeClosure (Item1Comprehension.comprehension rawMembership body) holds env
  refine ⟨C, fun x => ?_⟩
  specialize hC x
  simp only [Formula.satisfies, Formula.satisfies_substitute] at hC
  refine hC.trans (Iff.of_eq ?_)
  apply congrArg (fun e : Env M [] (.raw::F) => body.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Conversely, closure of the class carrier under the actual definable
extensions validates the closed comprehension axiom with all its parameters. -/
theorem comprehension_of_classes {M : Model} {F : SortContext language}
    (a : OpenFormula language (.raw :: F))
    (classes : ∀ η : Env M [] F, ∃ C : M.Carrier .cls, ∀ x : M.Carrier .raw,
      M.relInterp .belongs (.cons x (.cons C .nil)) ↔ a.satisfies (η.pushFree x)) :
    (comprehension a).TrueIn M := by
  have close {G} (p : OpenFormula language G) (h : ∀ η : Env M [] G, p.satisfies η) :
      (Metatheory.Formula.forall_close p).TrueIn M := by
    induction G with
    | nil => exact h Env.empty
    | cons t G ih =>
      exact ih _ fun η => (Formula.satisfies_forallFreeTop η p).mpr fun x => h (η.pushFree x)
  apply close
  intro η
  obtain ⟨C, hc⟩ := classes η
  refine ⟨C, fun x => ?_⟩
  simp only [Formula.satisfies, Formula.satisfies_substitute]
  refine (hc x).trans (Iff.of_eq ?_)
  apply congrArg (fun e : Env M [] (.raw::F) => a.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

private abbrev graphAtom {B : SortContext language} (x y : Term language B [] .raw) :
    Formula language B [] := .rel .graphAt (.cons graph (.cons x (.cons y .nil)))

private abbrev equivAtom {B : SortContext language} (x y : Term language B [] .raw) :
    Formula language B [] := .rel .equivName (.cons x (.cons y .nil))

/-- An axiom available to a background theory for functionality on the
quotient. It imposes no totality requirement on a finite graph. -/
def graphCongruence : Sentence language :=
  .forallE .raw (.forallE .raw (.forallE .raw (.forallE .raw (
    let x  := Term.bvar (.there (.there (.there .here)))
    let x' := Term.bvar (.there (.there .here))
    let y  := Term.bvar (.there .here)
    let y' := Term.bvar .here
    .imp (equivAtom x x') (.imp (graphAtom x y) (.imp (graphAtom x' y') (equivAtom y y')))))))

theorem graphCongruence_true (M : Model) : graphCongruence.TrueIn M ↔
    ∀ x x' y y' : M.Carrier .raw,
      M.relInterp .equivName (.cons x (.cons x' .nil)) →
      M.relInterp .graphAt (.cons (M.funcInterp .graph .nil) (.cons x (.cons y .nil))) →
      M.relInterp .graphAt (.cons (M.funcInterp .graph .nil) (.cons x' (.cons y' .nil))) →
      M.relInterp .equivName (.cons y (.cons y' .nil)) := Iff.rfl

/-- The user of compactness specifies the local axioms needed at each cutoff.
They can mention other named cutoffs. -/
abbrev LocalAxioms := Nat → Background

def atCutoff (extra : LocalAxioms) (i : Nat) : Background :=
  fun s => s = link i ∨ extra i s

def stage (T : Background) (extra : LocalAxioms) (n : Nat) : Background :=
  fun s => T s ∨ ∃ i < n, atCutoff extra i s

def allStages (T : Background) (extra : LocalAxioms) : Background :=
  fun s => T s ∨ ∃ i, atCutoff extra i s

private theorem stage_mono {T : Background} {extra : LocalAxioms} {n m : Nat}
    (le : n ≤ m) (s) : stage T extra n s → stage T extra m s := by
  rintro (h | ⟨i, hi, h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨i, Nat.lt_of_lt_of_le hi le, h⟩

/-- Read the cutoff bound from a finite proof. Modus ponens takes the maximum
of the stage bounds of its premises. -/
theorem bounded_derivation {T : Background} {extra : LocalAxioms} {F A}
    (d : HilbertDerivation (allStages T extra) F A) :
    ∃ n, Nonempty (HilbertDerivation (stage T extra n) F A) := by
  induction d with
  | logical_axiom h => exact ⟨0, ⟨.logical_axiom h⟩⟩
  | theory_axiom h =>
    rcases h with h | ⟨i, h⟩
    · exact ⟨0, ⟨.theory_axiom (Or.inl h)⟩⟩
    · exact ⟨i+1, ⟨.theory_axiom (Or.inr ⟨i, Nat.lt_succ_self i, h⟩)⟩⟩
  | modus_ponens _ _ h₁ h₂ =>
    obtain ⟨n, ⟨a⟩⟩ := h₁
    obtain ⟨m, ⟨f⟩⟩ := h₂
    exact ⟨max n m, ⟨.modus_ponens (RawEndpoint.extendProof (stage_mono (Nat.le_max_left n m)) a)
      (RawEndpoint.extendProof (stage_mono (Nat.le_max_right n m)) f)⟩⟩
  | forall_generalization _ h =>
    obtain ⟨n, ⟨d⟩⟩ := h
    exact ⟨n, ⟨.forall_generalization d⟩⟩
  | free_strengthening _ h =>
    obtain ⟨n, ⟨d⟩⟩ := h
    exact ⟨n, ⟨.free_strengthening d⟩⟩
  | free_substitution s _ h =>
    obtain ⟨n, ⟨d⟩⟩ := h
    exact ⟨n, ⟨.free_substitution s d⟩⟩

/-- The countermodel has an externally indexed omega-path. Its number sort
is an ordinary Henkin model of the specified arithmetic. -/
structure PathModel (T : Background) (extra : LocalAxioms) (M : Model) : Prop where
  background : Theory.Models M T
  edges : ∀ i, advances M (M.funcInterp .graph .nil)
    (M.funcInterp (.cutoff i) .nil) (M.funcInterp (.cutoff (i+1)) .nil)
  localAxioms : ∀ i, Theory.Models M (extra i)

theorem pathModel_iff {T : Background} {extra : LocalAxioms} {M : Model} :
    PathModel T extra M ↔ Theory.Models M (allStages T extra) := by
  constructor
  · intro h s hs
    rcases hs with hT | ⟨i, hi | hlocal⟩
    · exact h.background s hT
    · subst s; exact (link_true M i).mpr (h.edges i)
    · exact h.localAxioms i s hlocal
  · intro h
    exact ⟨fun s hs => h s (.inl hs),
      fun i => (link_true M i).mp (h _ (.inr ⟨i, .inl rfl⟩)),
      fun i s hs => h _ (.inr ⟨i, .inr hs⟩)⟩

/-- Native Hilbert proof of any closed semantic consequence in the path signature. -/
noncomputable def derive {T : Background} {s : Sentence language} (h : Theory.SemanticallyEntails.{0,0,0,0} T s) :
    HilbertDerivation T [] s := Classical.choice (Completeness.strong_completeness (schedule coding) h)

/-- Given the semantic implication on omega-paths, return the finite native
Hilbert derivation to which a compiler can be applied, together with its stage. -/
noncomputable def finiteProof {T : Background} {extra : LocalAxioms} {s : Sentence language}
    (interpret : ∀ M, PathModel T extra M → s.TrueIn M) :
    (n : Nat) × HilbertDerivation (stage T extra n) [] s := by
  have entails : Theory.SemanticallyEntails (allStages T extra) s :=
    fun M h => interpret M (pathModel_iff.mpr h)
  have h := bounded_derivation
    (Classical.choice (Completeness.strong_completeness (schedule coding) entails))
  exact ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩

end LaverWA0.CutoffCompactness

/-! Relativization and adjacent-cut agreement for the three-sorted path
language. All schemata below are indexed by ordinary finite formulas. -/
namespace LaverWA0.CutoffReflection

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness

universe u
variable {A : Type u}

abbrev Raw (M : Model) := M.Carrier .raw

def eqv (M : Model) (x y : Raw M) := M.relInterp .equivName (.cons x (.cons y .nil))
def mem (M : Model) (x y : Raw M) := M.relInterp .member (.cons x (.cons y .nil))
def below (M : Model) (x a : Raw M) := M.relInterp .below (.cons x (.cons a .nil))
def point (M : Model) (i : Nat) : Raw M := M.funcInterp (.cutoff i) .nil
def cut (M : Model) (i : Nat) (x : Raw M) := below M x (point M i)
def graphAt (M : Model) (x y : Raw M) :=
  M.relInterp .graphAt (.cons (M.funcInterp .graph .nil) (.cons x (.cons y .nil)))

/-- Congruence in the assignment needs no choice of representatives for bound
variables: both sides evaluate the universal at the very same raw name. -/
theorem eval_congr {E mem : A → A → Prop} (equiv : Equivalence E)
    (respect : ∀ {x x' y y'}, E x x' → E y y' → (mem x y ↔ mem x' y'))
    (domain : A → Prop) {n} (φ : HF.Formula n) {ρ σ : Fin n → A}
    (same : ∀ i, E (ρ i) (σ i)) : Eval E mem domain φ ρ ↔ Eval E mem domain φ σ := by
  induction φ with
  | bot => rfl
  | eq i j => exact ⟨fun h => equiv.trans (equiv.symm (same i)) (equiv.trans h (same j)),
      fun h => equiv.trans (same i) (equiv.trans h (equiv.symm (same j)))⟩
  | mem i j => exact respect (same i) (same j)
  | imp p q ih jh => exact imp_congr (ih same) (jh same)
  | all p ih =>
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih
    exact Fin.cases (equiv.refl x) (fun j => same j)

abbrev Var (B : SortContext language) := Variable B Kind.raw
abbrev Form (B : SortContext language) := Formula language B []
private def binary {B} (r : Rel) (shape : language.relDomain r = [.raw,.raw]) (x y : Var B) : Form B :=
  .rel r (shape.symm ▸ .cons (.bvar x) (.cons (.bvar y) .nil))

/-- Compile the bounded reading of phi into the intermediate language. Both
the cutoff and every parameter are variables, so the same formula can be
used with a different pair of cutoffs. -/
def relativize {n} : (φ : HF.Formula n) → {B : SortContext language} →
    Var B → (Fin n → Var B) → Form B
  | .bot, _, _, _ => .falsum
  | .eq i j, _, _, vs => binary .equivName rfl (vs i) (vs j)
  | .mem i j, _, _, vs => binary .member rfl (vs i) (vs j)
  | .imp p q, _, c, vs => .imp (relativize p c vs) (relativize q c vs)
  | .all p, _, c, vs => .forallE .raw (.imp (binary .below rfl .here (.there c))
      (relativize p (.there c) (Fin.cases .here (fun i => .there (vs i)))))

theorem relativize_spec {n} (φ : HF.Formula n) {B} (c : Var B) (vs : Fin n → Var B)
    {M : Model} (η : Env M B []) :
    (relativize φ c vs).satisfies η ↔
      Eval (eqv M) (mem M) (fun x => below M x (η.boundVal c)) φ (fun i => η.boundVal (vs i)) := by
  induction φ generalizing B with
  | bot | eq | mem => rfl
  | imp p q ih jh => exact imp_congr (ih c vs η) (jh c vs η)
  | all p ih =>
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply (ih (.there c) (Fin.cases .here (fun i => .there (vs i))) (η.pushBound x)).trans
    have e : (fun i => (η.pushBound x).boundVal (Fin.cases .here (fun j => .there (vs j)) i)) =
        Fin.cases x (fun i => η.boundVal (vs i)) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [e]
    rfl

def rawPrefix : Nat → SortContext language → SortContext language
  | 0, B => B
  | n+1, B => rawPrefix n (.raw::B)

def oldVar {B : SortContext language} : (n : Nat) → Var B → Var (rawPrefix n B)
  | 0, v => v
  | n+1, v => oldVar n (.there v)

def tupleVars (B : SortContext language) : (n : Nat) → Fin n → Var (rawPrefix n B)
  | 0 => Fin.elim0
  | n+1 => Fin.cases (oldVar n .here) (tupleVars (.raw :: B) n)

def pushTuple {M : Model} {B : SortContext language} (η : Env M B []) :
    (n : Nat) → (Fin n → Raw M) → Env M (rawPrefix n B) []
  | 0, _ => η
  | n+1, ρ => pushTuple (η.pushBound (ρ 0)) n (ρ ∘ Fin.succ)

theorem oldVar_spec {M B} (η : Env M B []) (v : Var B) (n : Nat) (ρ : Fin n → Raw M) :
    (pushTuple η n ρ).boundVal (oldVar n v) = η.boundVal v := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih => exact ih (η.pushBound (ρ 0)) (.there v) _

theorem tupleVars_spec {M B} (η : Env M B []) (n : Nat) (ρ : Fin n → Raw M) (i : Fin n) :
    (pushTuple η n ρ).boundVal (tupleVars B n i) = ρ i := by
  induction n generalizing B with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact oldVar_spec (η.pushBound (ρ 0)) .here n _
    · exact ih (η.pushBound (ρ 0)) _ j

def guarded {B : SortContext language} : (n : Nat) → Var B → Form (rawPrefix n B) → Form B
  | 0, _, φ => φ
  | n+1, c, φ => .forallE .raw (.imp (binary .below rfl .here (.there c)) (guarded n (.there c) φ))

theorem guarded_spec {M B} (η : Env M B []) (n : Nat) (c : Var B) (φ : Form (rawPrefix n B)) :
    (guarded n c φ).satisfies η ↔
      ∀ ρ : Fin n → Raw M, (∀ i, below M (ρ i) (η.boundVal c)) → φ.satisfies (pushTuple η n ρ) := by
  induction n generalizing B with
  | zero => exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    constructor
    · intro h ρ inside
      exact ((ih (η.pushBound (ρ 0)) (.there c) φ).mp (h (ρ 0) (inside 0))) _ (fun j => inside j.succ)
    · intro h x hx
      apply (ih (η.pushBound x) (.there c) φ).mpr
      intro τ ht
      exact h (Fin.cases x τ) (Fin.cases hx ht)

/-- Agreement between two cuts on the formula phi, universally quantified
over every tuple from the lower cut. The only free inputs are the cutoffs
(lo,hi), held in the two bound slots supplied by a surrounding formula. -/
def agreementOn {n B} (φ : HF.Formula n) (lo hi : Var B) : Form B :=
  let vs := tupleVars B n
  guarded n lo (.iff (relativize φ (oldVar n lo) vs) (relativize φ (oldVar n hi) vs))

abbrev agreementFormula {n} (φ : HF.Formula n) : Form [.raw,.raw] :=
  agreementOn φ .here (.there .here)

def pairEnv (M : Model) (lo hi : Raw M) : Env M [.raw,.raw] [] :=
  ((Env.empty (M := M)).pushBound (sort := Kind.raw) hi).pushBound (sort := Kind.raw) lo

def Agree (M : Model) (lo hi : Raw M) {n} (φ : HF.Formula n) :=
  ∀ ρ : Fin n → Raw M, (∀ i, below M (ρ i) lo) →
    (Eval (eqv M) (mem M) (fun x => below M x lo) φ ρ ↔
      Eval (eqv M) (mem M) (fun x => below M x hi) φ ρ)

theorem agreementOn_spec {M : Model} {n B} (φ : HF.Formula n) (lo hi : Var B) (η : Env M B []) :
    (agreementOn φ lo hi).satisfies η ↔ Agree M (η.boundVal lo) (η.boundVal hi) φ := by
  rw [agreementOn, guarded_spec]
  apply forall_congr'
  intro ρ
  apply imp_congr_right
  intro _
  change ((_ ↔ _) ↔ (_ ↔ _))
  simp only [relativize_spec, oldVar_spec, tupleVars_spec]

theorem agreement_spec {M : Model} {n} (φ : HF.Formula n) (lo hi : Raw M) :
    (agreementFormula φ).satisfies (pairEnv M lo hi) ↔ Agree M lo hi φ :=
  agreementOn_spec φ _ _ _

def graphAtom {B} (x y : Var B) : Form B :=
  .rel .graphAt (.cons (FirstOrder.Term.app (σ := language) .graph .nil) (.cons (.bvar x) (.cons (.bvar y) .nil)))

/-- One ordinary sentence of the path language. Whenever the graph sends
a to a' and b to b', it transports the bounded agreement assertion on (a,b)
to the same assertion on (a',b'). No satisfaction predicate occurs in it. -/
def shiftSentence {n} (φ : HF.Formula n) : Sentence language :=
  let b' : Var [.raw,.raw,.raw,.raw] := .here
  let a' : Var [.raw,.raw,.raw,.raw] := .there .here
  let b : Var [.raw,.raw,.raw,.raw] := .there (.there .here)
  let a : Var [.raw,.raw,.raw,.raw] := .there (.there (.there .here))
  .forallE .raw (.forallE .raw (.forallE .raw (.forallE .raw
    (.imp (graphAtom a a') (.imp (graphAtom b b') (.imp (agreementOn φ a b) (agreementOn φ a' b')))))))

end LaverWA0.CutoffReflection
