import WA0Beeper.Compiler.Path
import WA0Beeper.Compiler.Terms

/-! The numerical conclusion shared by cutoff compactness and the final
challenger. Pulling back a three-sorted model takes its own number sort;
the compactness argument may therefore use nonstandard arithmetic. -/
namespace LaverWA0.NumericalEndpoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open CutoffCompactness

private abbrev sourceKind := Item1StructuralExample.SortName

def liftKind : sourceKind → Kind
  | .num => .num
  | .set => .cls

private abbrev Ctx (F : SortContext sig) := F.map liftKind

private def var {F : SortContext sig} {t : sourceKind} :
    Variable F t → Variable (Ctx F) (liftKind t)
  | .here => .here
  | .there i => .there (var i)

private def term {B F : SortContext sig} {t : sourceKind} :
    FirstOrder.Term sig B F t → FirstOrder.Term language (Ctx B) (Ctx F) (liftKind t)
  | .bvar i => .bvar (var i)
  | .fvar i => .fvar (var i)
  | .app Item1SchemaChallenge.Func.zero .nil => .app (σ := language) .zero .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => .app (σ := language) .succ (.cons (term a) .nil)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => .app (σ := language) .add (.cons (term a) (.cons (term b) .nil))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => .app (σ := language) .mul (.cons (term a) (.cons (term b) .nil))
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private def membership {B F : SortContext sig} :
    Arguments sig B F [.num, .set] → Formula language (Ctx B) (Ctx F)
  | .cons a (.cons s .nil) =>
    .rel .belongs (.cons (.app (σ := language) .numeralName (.cons (term a) .nil))
      (.cons (term s) .nil))

/-- Every native number binder remains a number binder. The definition also
admits class parameters, interpreting numerical membership through numeralName. -/
def translate {B F : SortContext sig} : Formula sig B F → Formula language (Ctx B) (Ctx F)
  | .falsum => .falsum
  | .truth => .truth
  | .equal a b => .equal (term a) (term b)
  | .rel () args => membership args
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .disj p q => .disj (translate p) (translate q)
  | .imp p q => .imp (translate p) (translate q)
  | .iff p q => .iff (translate p) (translate q)
  | .forallE t p => .forallE (liftKind t) (translate p)
  | .existsE t p => .existsE (liftKind t) (translate p)

def reduct (M : Model) : Structure sig where
  Carrier t := M.Carrier (liftKind t)
  nonempty _ := M.nonempty _
  funcInterp
    | .zero, .nil => M.funcInterp .zero .nil
    | .succ, .cons x .nil => M.funcInterp .succ (.cons x .nil)
    | .add, .cons x (.cons y .nil) => M.funcInterp .add (.cons x (.cons y .nil))
    | .mul, .cons x (.cons y .nil) => M.funcInterp .mul (.cons x (.cons y .nil))
  relInterp
    | (), .cons x (.cons X .nil) => M.relInterp .belongs (.cons (M.funcInterp .numeralName (.cons x .nil)) (.cons X .nil))

private def pull {B F : SortContext sig} {M : Model}
    (e : Env M (Ctx B) (Ctx F)) : Env (reduct M) B F :=
  ⟨fun i => e.boundVal (var i), fun i => e.freeVal (var i)⟩

private theorem pull_push {B F : SortContext sig} {M : Model}
    (e : Env M (Ctx B) (Ctx F)) {t : sourceKind} (x : M.Carrier (liftKind t)) :
    pull (B := t::B) (e.pushBound x) = (pull e).pushBound x := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem term_spec {B F : SortContext sig} {M : Model} (e : Env M (Ctx B) (Ctx F))
    {t : sourceKind} : (a : FirstOrder.Term sig B F t) → (term a).eval e = a.eval (pull e)
  | .bvar _ => by rw [term]; rfl
  | .fvar _ => by rw [term]; rfl
  | .app Item1SchemaChallenge.Func.zero .nil => by rw [term]; rfl
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [term]
    change M.funcInterp .succ (.cons ((term a).eval e) .nil) = _
    rw [term_spec e a]; rfl
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [term]
    change M.funcInterp .add (.cons ((term a).eval e) (.cons ((term b).eval e) .nil)) = _
    rw [term_spec e a, term_spec e b]; rfl
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [term]
    change M.funcInterp .mul (.cons ((term a).eval e) (.cons ((term b).eval e) .nil)) = _
    rw [term_spec e a, term_spec e b]; rfl
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private theorem membership_spec {B F : SortContext sig} {M : Model} (e : Env M (Ctx B) (Ctx F)) :
    (args : Arguments sig B F [.num,.set]) →
    (membership args).satisfies e ↔ (Formula.rel () args).satisfies (pull e)
  | .cons a (.cons s .nil) => by
    change M.relInterp .belongs (.cons (M.funcInterp .numeralName (.cons ((term a).eval e) .nil))
      (.cons ((term s).eval e) .nil)) ↔ _
    rw [term_spec e a, term_spec e s]; rfl

theorem translate_spec {B F : SortContext sig} {M : Model} (a : Formula sig B F)
    (e : Env M (Ctx B) (Ctx F)) :
    (translate a).satisfies e ↔ a.satisfies (pull e) := by
  induction a with
  | falsum | truth => rfl
  | equal a b =>
    change (term a).eval e = (term b).eval e ↔ _
    rw [term_spec, term_spec]; rfl
  | rel r args => cases r; exact membership_spec e args
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | imp p q hp hq => exact imp_congr (hp e) (hq e)
  | iff p q hp hq => exact iff_congr (hp e) (hq e)
  | forallE t p ih =>
    apply forall_congr'; intro x
    simpa only [pull_push] using ih (e.pushBound x)
  | existsE t p ih =>
    apply exists_congr; intro x
    simpa only [pull_push] using ih (e.pushBound x)

theorem sentence_spec (s : Sentence sig) (M : Model) :
    (translate s).TrueIn M ↔ s.TrueIn (reduct M) := by
  have same : pull (B := []) (F := []) (Env.empty (M := M)) = Env.empty := by
    apply Env.ext <;> intro _ v <;> cases v
  simpa only [Formula.TrueIn, same] using translate_spec s (Env.empty (M := M))

/-- A standard-number expansion for checking the numerical translation. Its
graph and cutoff relations do no work in evaluating formulas from arithmetic. -/
def standardModel : Model where
  Carrier | .num | .raw => Nat | .cls => Set Nat
  nonempty | .num | .raw => ⟨0⟩ | .cls => ⟨∅⟩
  funcInterp
    | .zero, .nil => 0
    | .succ, .cons x .nil => x + 1
    | .add, .cons x (.cons y .nil) => x + y
    | .mul, .cons x (.cons y .nil) => x * y
    | .numeralName, .cons x .nil => x
    | .graph, .nil => ∅
    | .cutoff i, .nil => i
  relInterp
    | .belongs, .cons x (.cons X .nil) => x ∈ X
    | .equivName, .cons x (.cons y .nil) => x = y
    | .member, _ | .below, _ | .graphAt, _ => False

/-- The numerical and class reduct is standard when these two bijections
preserve its arithmetic operations and its membership relation. -/
structure StandardReading (I : Structure sig) where
  sort : ∀ t : sourceKind, I.Carrier t ≃ fullModel.Carrier t
  zero : sort .num (I.funcInterp .zero .nil) = (0 : Nat)
  succ : ∀ x, sort .num (I.funcInterp .succ (.cons x .nil)) = (sort .num x : Nat) + 1
  add : ∀ x y, sort .num (I.funcInterp .add (.cons x (.cons y .nil))) = (sort .num x : Nat) + sort .num y
  mul : ∀ x y, sort .num (I.funcInterp .mul (.cons x (.cons y .nil))) = (sort .num x : Nat) * sort .num y
  member : ∀ x X, I.relInterp () (.cons x (.cons X .nil)) ↔ @Set.Mem Nat (sort .set X) (sort .num x)

section
variable {I : Structure sig} (h : StandardReading I)

private def standardEnv {B F : SortContext sig} (e : Env I B F) : Env fullModel B F :=
  ⟨fun {s} i => (h.sort s).toFun (e.boundVal i), fun {s} i => (h.sort s).toFun (e.freeVal i)⟩

private theorem standardTerm {B F : SortContext sig} (e : Env I B F)
    {t : sourceKind} : (a : FirstOrder.Term sig B F t) → h.sort t (a.eval e) = a.eval (standardEnv h e)
  | .bvar _ | .fvar _ => rfl
  | .app Item1SchemaChallenge.Func.zero .nil => h.zero
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => (h.succ _).trans (congrArg (· + 1) (standardTerm e a))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => (h.add _ _).trans (congrArg₂ Nat.add (standardTerm e a) (standardTerm e b))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => (h.mul _ _).trans (congrArg₂ Nat.mul (standardTerm e a) (standardTerm e b))
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private theorem standard_push {B F : SortContext sig} (e : Env I B F)
    {t : sourceKind} (x : I.Carrier t) :
    standardEnv h (e.pushBound x) = (standardEnv h e).pushBound (h.sort t x) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem standard_membership {B F : SortContext sig} (e : Env I B F) :
    (args : Arguments sig B F [.num,.set]) →
      (Formula.rel () args).satisfies e ↔ (Formula.rel () args).satisfies (standardEnv h e)
  | .cons a (.cons X .nil) => by
    apply (h.member (a.eval e) (X.eval e)).trans
    change (@Set.Mem Nat (h.sort .set (X.eval e)) (h.sort .num (a.eval e))) ↔
      @Set.Mem Nat (X.eval (standardEnv h e)) (a.eval (standardEnv h e))
    rw [standardTerm h, standardTerm h]

private theorem standard_satisfies {B F : SortContext sig} (a : Formula sig B F)
    (e : Env I B F) : a.satisfies e ↔ a.satisfies (standardEnv h e) := by
  induction a with
  | falsum | truth => rfl
  | equal a b =>
    change a.eval e = b.eval e ↔ a.eval (standardEnv h e) = b.eval (standardEnv h e)
    rw [← standardTerm h e a, ← standardTerm h e b]
    exact (h.sort _).injective.eq_iff.symm
  | rel r args => cases r; exact standard_membership h e args
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | imp p q hp hq => exact imp_congr (hp e) (hq e)
  | iff p q hp hq => exact iff_congr (hp e) (hq e)
  | forallE t p ih =>
    change (∀ x, p.satisfies (e.pushBound x)) ↔ ∀ y, p.satisfies ((standardEnv h e).pushBound y)
    refine (Equiv.forall_congr (h.sort t) ?_)
    intro x; simpa only [standard_push] using ih (e.pushBound x)
  | existsE t p ih =>
    change (∃ x, p.satisfies (e.pushBound x)) ↔ ∃ y, p.satisfies ((standardEnv h e).pushBound y)
    refine (Equiv.exists_congr (h.sort t) ?_)
    intro x; simpa only [standard_push] using ih (e.pushBound x)

include h in
theorem StandardReading.sentence (s : Sentence sig) : s.TrueIn I ↔ s.TrueIn fullModel := by
  have same : standardEnv (B := []) (F := []) h Env.empty = Env.empty := by
    apply Env.ext <;> intro _ v <;> cases v
  simpa only [Formula.TrueIn, same] using standard_satisfies h s Env.empty

end

private def standard : StandardReading (reduct standardModel) where
  sort s := by cases s <;> exact Equiv.refl _
  zero := rfl
  succ _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  member _ _ := Iff.rfl

/-- The translated closed formula has exactly the challenger's standard
interpretation, including every numeral chosen for the leading witness. -/
theorem standard_truth (s : Sentence sig) : (translate s).TrueIn standardModel ↔ s.TrueIn fullModel :=
  (sentence_spec s standardModel).trans (standard.sentence s)

end LaverWA0.NumericalEndpoint

/-! Extract the actual nonlogical leaves of the intermediate proof.
Even a single stage can contain infinitely many transfer and comprehension
instances. Only the following list is passed to the finite-stage realiser. -/
namespace LaverWA0.FiniteProofSupport
open YesMetaZFC.Logic.FirstOrder CutoffCompactness

abbrev listed (L : List (Sentence language)) : Background := fun s => s ∈ L

structure Support (T : Background) (F : SortContext language) (a : OpenFormula language F) where
  leaves : List (Sentence language)
  valid : ∀ s ∈ leaves, T s
  derivation : HilbertDerivation (listed leaves) F a

/-- Rebuild the same derivation, restricting its theory to the leaf
occurrences. Repeated uses are allowed. No decision procedure for truth
or provability, and no enumeration of the theory, is involved. -/
def restrict {T : Background} {F a} : HilbertDerivation T F a → Support T F a
  | .logical_axiom h => ⟨[],by simp, .logical_axiom h⟩
  | .theory_axiom (sentence := s) h =>
    ⟨[s],by simpa using h,.theory_axiom (List.mem_singleton_self s)⟩
  | .modus_ponens d e =>
    let p := restrict d
    let f := restrict e
    ⟨p.leaves ++ f.leaves, fun s hs => (List.mem_append.mp hs).elim (p.valid s) (f.valid s),
      .modus_ponens (RawEndpoint.extendProof (fun _ h => List.mem_append_left _ h) p.derivation)
        (RawEndpoint.extendProof (fun _ h => List.mem_append_right _ h) f.derivation)⟩
  | .forall_generalization d => let p := restrict d; ⟨p.leaves,p.valid,.forall_generalization p.derivation⟩
  | .free_strengthening d => let p := restrict d; ⟨p.leaves,p.valid,.free_strengthening p.derivation⟩
  | .free_substitution σ d => let p := restrict d; ⟨p.leaves,p.valid,.free_substitution σ p.derivation⟩

open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate reduct)

end LaverWA0.FiniteProofSupport

namespace LaverWA0.VonNeumannArithmetic
open SetArithmetic (Form Holds three)
variable {A : Type*} (m : A → A → Prop)
/-- Inductiveness inside a cutoff uses equality and membership of the
hereditary quotient and quantifies over representatives in that cutoff. -/
def InductiveAt {A : Type*} (E m : A → A → Prop) (D : A → Prop) (b : A) : Prop :=
  (∃ z, D z ∧ (∀ u, D u → ¬m u z) ∧ m z b) ∧
  ∀ x, D x → m x b → ∃ y, D y ∧ (∀ u, D u → (m u y ↔ m u x ∨ E u x)) ∧ m y b

theorem cutNumber {A : Type*} (E m : A → A → Prop) (D : A → Prop) (a : A) :
    CutoffReflection.Eval E m D symbols.domain (fun _ => a) ↔
      ∀ b, D b → InductiveAt E m D b → m a b := by
  apply forall_congr'; intro b
  apply imp_congr_right; intro _
  apply imp_congr _ Iff.rfl
  let emp z := ∀ u, D u → ¬ m u z
  let suc x y := ∀ u, D u → (m u y ↔ m u x ∨ E u x)
  let base := ∃ z, D z ∧ emp z ∧ m z b
  let step := ∀ x, D x → m x b → ∃ y, D y ∧ suc x y ∧ m y b
  have zero : (¬∀ z, D z → ¬¬(emp z → ¬m z b)) ↔ base := by
    change (¬∀ z, D z → ¬¬(emp z → ¬m z b)) ↔ ∃ z, D z ∧ emp z ∧ m z b
    classical
    simp
  have advance (x : A) : (¬∀ y, D y →
      ¬¬((∀ u, D u → ¬((m u y → (¬m u x → E u x)) →
        ¬((¬m u x → E u x) → m u y))) → ¬m y b)) ↔
      ∃ y, D y ∧ suc x y ∧ m y b := by
    have e (y : A) : (∀ u, D u → ¬((m u y → (¬m u x → E u x)) →
        ¬((¬m u x → E u x) → m u y))) ↔ suc x y := by
      apply forall_congr'; intro u; apply imp_congr_right; intro _; tauto
    classical
    simp_rw [e]
    simp
  change (¬((¬∀ z, D z → ¬¬(emp z → ¬m z b)) →
      ¬(∀ x, D x → m x b → ¬∀ y, D y →
        ¬¬((∀ u, D u → ¬((m u y → (¬m u x → E u x)) →
          ¬((¬m u x → E u x) → m u y))) → ¬m y b)))) ↔ base ∧ step
  simp only [zero,advance]
  change (¬(base → ¬step)) ↔ base ∧ step
  exact ⟨fun h => ⟨Classical.byContradiction (fun hb => h (fun b => (hb b).elim)),
    Classical.byContradiction (fun hs => h (fun _ => hs))⟩,fun h f => f h.1 h.2⟩

/-- The finite recursion graph's application predicate with slots for the
graph, index and value. It can also occur in the induction formula. -/
def entryFormula : Form 3 := entry 0 1 2

theorem entryFormula_spec (g x y : A) :
    Holds m entryFormula (three g x y) ↔ Entry m g x y := eval_entry ..
end LaverWA0.VonNeumannArithmetic

/-! Seven finite first-order calibration axioms identify the number sort
with von Neumann arithmetic inside the first cutoff, up to name equality.
This comparison also holds when the Henkin number sort is nonstandard. -/
namespace LaverWA0.ArithmeticPath

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness CutoffReflection HereditaryUnion
open SetArithmetic (Symbols two three two_map three_map Presentation)
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate reduct)

private abbrev Expr (B : SortContext language) (t : Kind) := FirstOrder.Term language B [] t
private abbrev Form (B : SortContext language) := Formula language B []
private abbrev c {B} : Expr B .raw := .app (σ := language) (.cutoff 0) .nil
private abbrev numberName {B} (t : Expr B .num) : Expr B .raw := .app (σ := language) .numeralName (.cons t .nil)
private abbrev inside {B} (x : Expr B .raw) : Form B := .rel .below (.cons x (.cons c .nil))
private abbrev equivalent {B} (x y : Expr B .raw) : Form B := .rel .equivName (.cons x (.cons y .nil))

private def atCut {n B} (φ : HF.Formula n) (v : Fin n → Expr B .raw) : Form B :=
  match φ with
  | .bot => .falsum
  | .eq i j => equivalent (v i) (v j)
  | .mem i j => .rel .member (.cons (v i) (.cons (v j) .nil))
  | .imp p q => .imp (atCut p v) (atCut q v)
  | .all p => .forallE .raw (.imp (inside (.bvar .here))
      (atCut p (Fin.cases (.bvar .here) (fun i => (v i).weakenBound Kind.raw))))

private theorem atCut_spec {M : Model} {n B} (φ : HF.Formula n) (v : Fin n → Expr B .raw)
    (η : Env M B []) : (atCut φ v).satisfies η ↔ Eval (eqv M) (mem M) (cut M 0) φ (fun i => (v i).eval η) := by
  induction φ generalizing B with
  | bot | eq | mem => rfl
  | imp p q hp hq => exact imp_congr (hp v η) (hq v η)
  | all p ih =>
    apply forall_congr'; intro x
    apply imp_congr_right; intro _
    apply (ih _ (η.pushBound x)).trans
    apply Iff.of_eq
    apply congrArg (Eval (eqv M) (mem M) (cut M 0) p)
    funext i; exact Fin.cases rfl (fun j => FirstOrder.Term.eval_weakenBound η x (v j)) i

private abbrev top {B t} : Expr (t::B) t := .bvar .here
private abbrev num₁ {B} : Expr (.raw::.num::B) .num := .bvar (.there .here)
private abbrev num₂ {B} : Expr (.raw::.num::.num::B) .num := .bvar (.there (.there .here))

def binaryLaw (f : ∀ {B}, Expr B .num → Expr B .num → Expr B .num)
    (p : HF.Formula 3) : Sentence language :=
  .forallE .num (.forallE .num (.forallE .raw (.imp (inside top)
    (.iff (atCut p (three (numberName num₂) (numberName num₁) top))
      (equivalent top (numberName (f num₂ num₁)))))))

inductive Law (s : Symbols) : Background where
  | inside : Law s (.forallE .num (ArithmeticPath.inside (numberName top)))
  | injective : Law s (.forallE .num (.forallE .num (.imp
      (equivalent (numberName (.bvar (.there .here))) (numberName top)) (.equal (.bvar (.there .here)) top))))
  | domain : Law s (.forallE .raw (.imp (ArithmeticPath.inside top)
      (.iff (atCut s.domain (fun _ => top)) (.existsE .num (equivalent (.bvar (.there .here)) (numberName top))))))
  | zero : Law s (.forallE .raw (.imp (ArithmeticPath.inside top)
      (.iff (atCut s.zero (fun _ => top)) (equivalent top (numberName (.app (σ := language) .zero .nil))))))
  | succ : Law s (.forallE .num (.forallE .raw (.imp (ArithmeticPath.inside top)
      (.iff (atCut s.succ (two (numberName num₁) top))
        (equivalent top (numberName (.app (σ := language) .succ (.cons num₁ .nil))))))))
  | add : Law s (binaryLaw (fun x y => .app (σ := language) .add (.cons x (.cons y .nil))) s.add)
  | mul : Law s (binaryLaw (fun x y => .app (σ := language) .mul (.cons x (.cons y .nil))) s.mul)

private abbrev Num (M : Model) := M.Carrier .num
private abbrev num (M : Model) (v : Num M) : Raw M := M.funcInterp .numeralName (.cons v .nil)
private abbrev num0 (M : Model) := M.funcInterp .zero .nil
private abbrev next (M : Model) (x : Num M) := M.funcInterp .succ (.cons x .nil)
private abbrev add (M : Model) (x y : Num M) := M.funcInterp .add (.cons x (.cons y .nil))
private abbrev mul (M : Model) (x y : Num M) := M.funcInterp .mul (.cons x (.cons y .nil))
private abbrev eval (M : Model) {n} := @Eval _ (eqv M) (mem M) (cut M 0) n

structure RawCalibration (M : Model) (S : Symbols) : Prop where
  inside : ∀ x, cut M 0 (num M x)
  injective : ∀ x y, eqv M (num M x) (num M y) → x = y
  domain : ∀ a, cut M 0 a → (eval M S.domain (fun _ => a) ↔ ∃ v, eqv M a (num M v))
  zero : ∀ a, cut M 0 a → (eval M S.zero (fun _ => a) ↔ eqv M a (num M (num0 M)))
  succ : ∀ x a, cut M 0 a → (eval M S.succ (two (num M x) a) ↔ eqv M a (num M (next M x)))
  add : ∀ x y a, cut M 0 a → (eval M S.add (three (num M x) (num M y) a) ↔ eqv M a (num M (ArithmeticPath.add M x y)))
  mul : ∀ x y a, cut M 0 a → (eval M S.mul (three (num M x) (num M y) a) ↔ eqv M a (num M (ArithmeticPath.mul M x y)))

private theorem law_two {M : Model} {B} (p : HF.Formula 2) (x y : Expr B .raw) (η : Env M B []) :
    (atCut p (two x y)).satisfies η ↔ eval M p (two (x.eval η) (y.eval η)) := by
  apply (atCut_spec ..).trans
  exact Iff.of_eq (congrArg (eval M p) (two_map (FirstOrder.Term.eval η) x y))

theorem law_three {M : Model} {B} (p : HF.Formula 3) (x y z : Expr B .raw) (η : Env M B []) :
    (atCut p (three x y z)).satisfies η ↔ eval M p (three (x.eval η) (y.eval η) (z.eval η)) := by
  apply (atCut_spec ..).trans
  exact Iff.of_eq (congrArg (eval M p) (three_map (FirstOrder.Term.eval η) x y z))

/-- These two calibration sentences can be discharged before the arithmetic
domain and the finite graphs for addition and multiplication are available. -/
def lawSentence {S a} (_ : Law S a) : Sentence language := a

theorem domainAt_spec (M : Model) :
    (lawSentence (Law.domain (s := VonNeumannArithmetic.symbols))).TrueIn M ↔
      ∀ a, cut M 0 a → (eval M VonNeumannArithmetic.symbols.domain (fun _ => a) ↔
          ∃ i, eqv M a (num M i)) := by
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  apply iff_congr _ Iff.rfl
  exact atCut_spec _ _ _

/-- The numeral returned when opening a natural-number witness must
belong to the first cut. After hereditary interpretation this supplies
accessibility of its actual numeral name. -/
def cutDomain : Sentence language :=
  .forallE .raw (.imp (inside top) (.iff (atCut VonNeumannArithmetic.symbols.domain (fun _ => top))
    (.existsE .num ((inside (numberName top)).conj
      (equivalent (.bvar (.there .here)) (numberName top))))))

theorem cutDomain_spec (M : Model) : cutDomain.TrueIn M ↔
    ∀ x, cut M 0 x → (eval M VonNeumannArithmetic.symbols.domain (fun _ => x) ↔
      ∃ i, cut M 0 (num M i) ∧ eqv M x (num M i)) := by
  apply forall_congr'; intro x
  apply imp_congr_right; intro _
  exact iff_congr (atCut_spec _ _ _) Iff.rfl

theorem zero_spec (M : Model) :
    (lawSentence (Law.zero (s := VonNeumannArithmetic.symbols))).TrueIn M ↔
      ∀ a, cut M 0 a → ((∀ z, cut M 0 z → ¬ mem M z a) ↔ eqv M a (num M (num0 M))) := by
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  apply iff_congr _ Iff.rfl
  exact atCut_spec _ _ _

theorem successor_spec (M : Model) :
    (lawSentence (Law.succ (s := VonNeumannArithmetic.symbols))).TrueIn M ↔
      ∀ n a, cut M 0 a →
        ((∀ z, cut M 0 z → (mem M z a ↔ mem M z (num M n) ∨ eqv M z (num M n))) ↔
          eqv M a (num M (next M n))) := by
  apply forall_congr'; intro n
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  apply iff_congr _ Iff.rfl
  apply (law_two _ _ _ _).trans
  apply forall_congr'; intro z
  apply imp_congr_right; intro _
  let member := mem M z a
  let earlier := mem M z (num M n)
  let last := eqv M z (num M n)
  change ¬ ((member → (¬earlier → last)) → ¬ ((¬earlier → last) → member)) ↔
    (member ↔ earlier ∨ last)
  tauto

theorem calibration {M : Model} {S} (h : Theory.Models M (Law S)) : RawCalibration M S := by
  refine ⟨h _ .inside, h _ .injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro a fit
    exact (atCut_spec _ _ _).symm.trans (h _ .domain a fit)
  · intro a fit
    exact (atCut_spec _ _ _).symm.trans (h _ .zero a fit)
  · intro x a fit
    exact (law_two _ _ _ _).symm.trans (h _ .succ x a fit)
  · intro x y a fit
    exact (law_three _ _ _ _ _).symm.trans (h _ .add x y a fit)
  · intro x y a fit
    exact (law_three _ _ _ _ _).symm.trans (h _ .mul x y a fit)

private abbrev nm {M : Model} {S} (h : RawCalibration M S) (x : Num M) : NameAt (cut M 0) :=
  ⟨num M x, h.inside x⟩
private abbrev cls {M : Model} (l : NameLaws M) := objAt l (cut M 0)
private abbrev membership {M : Model} (l : NameLaws M) := memberAt l (cut M 0)

private theorem ident {M : Model} (l : NameLaws M) (a b : NameAt (cut M 0)) :
    eqv M a.val b.val ↔ cls l a = cls l b :=
  ⟨fun same => @Quotient.sound _ (nameSetoidAt l (cut M 0)) a b same, Quotient.exact⟩

private theorem cut1 {M : Model} (l : NameLaws M) (p : HF.Formula 1) (x : NameAt (cut M 0)) :
    SetArithmetic.Holds (membership l) p (fun _ => cls l x) ↔ eval M p (fun _ => x.val) :=
  quotient_truth_at l (cut M 0) p (fun _ => x)

private theorem cut2 {M : Model} (l : NameLaws M) (p : HF.Formula 2) (x y : NameAt (cut M 0)) :
    SetArithmetic.Holds (membership l) p (two (cls l x) (cls l y)) ↔ eval M p (two x.val y.val) := by
  have h := quotient_truth_at l (cut M 0) p (two x y)
  change SetArithmetic.Holds _ _ (cls l ∘ two x y) ↔ eval M p (Subtype.val ∘ two x y) at h
  simpa only [two_map] using h

private theorem cut3 {M : Model} (l : NameLaws M) (p : HF.Formula 3) (x y z : NameAt (cut M 0)) :
    SetArithmetic.Holds (membership l) p (three (cls l x) (cls l y) (cls l z)) ↔ eval M p (three x.val y.val z.val) := by
  have h := quotient_truth_at l (cut M 0) p (three x y z)
  change SetArithmetic.Holds _ _ (cls l ∘ three x y z) ↔ eval M p (Subtype.val ∘ three x y z) at h
  simpa only [three_map] using h

/-- Read the already calibrated domain, zero and successor in the first
quotient, with numerical parameters ranging over the Henkin number sort. -/
theorem unaryQuotient {M : Model} (l : NameLaws M) (fit : ∀ i, cut M 0 (num M i))
    (dom : (lawSentence (Law.domain (s := VonNeumannArithmetic.symbols))).TrueIn M)
    (z : (lawSentence (Law.zero (s := VonNeumannArithmetic.symbols))).TrueIn M)
    (s : (lawSentence (Law.succ (s := VonNeumannArithmetic.symbols))).TrueIn M) :
    let nm := fun i => cls l ⟨num M i,fit i⟩
    (∀ i, VonNeumannArithmetic.Number (membership l) (nm i)) ∧
    (∀ a, VonNeumannArithmetic.Empty (membership l) a ↔ a = nm (num0 M)) ∧
    (∀ i a, VonNeumannArithmetic.Succ (membership l) (nm i) a ↔ a = nm (next M i)) := by
  let S := VonNeumannArithmetic.symbols
  let spec := VonNeumannArithmetic.symbols_spec (membership l)
  refine ⟨?_,?_,?_⟩
  · intro i
    apply (spec.1 _).mp
    apply (cut1 l S.domain ⟨_,fit i⟩).mpr
    exact ((domainAt_spec M).mp dom _ (fit i)).mpr ⟨i,l.equivalence.refl _⟩
  · intro a
    induction a using Quotient.ind with
    | _ a =>
      apply (spec.2.1 _).symm.trans
      apply (cut1 l S.zero a).trans
      apply (atCut_spec S.zero (fun _ => top) ((Env.empty (M := M)).pushBound (sort := Kind.raw) a.val)).symm.trans
      exact (z a.val a.property).trans (ident l a ⟨_,fit _⟩)
  · intro i a
    induction a using Quotient.ind with
    | _ a =>
      apply (spec.2.2.1 _ _).symm.trans
      apply (cut2 l S.succ ⟨_,fit i⟩ a).trans
      apply (law_two S.succ (numberName num₁) top (((Env.empty (M := M)).pushBound (sort := Kind.num) i).pushBound (sort := Kind.raw) a.val)).symm.trans
      exact (s i a.val a.property).trans (ident l a ⟨_,fit _⟩)

/-- A graph calculation in the quotient yields the exact two finite-theory
leaves for addition and multiplication. -/
theorem binaryOfQuotient {M : Model} (l : NameLaws M) (fit : ∀ i, cut M 0 (num M i))
    (cal : let nm := fun i => cls l ⟨num M i,fit i⟩
      (∀ i j z, VonNeumannArithmetic.Sum (membership l) (nm i) (nm j) z ↔ z = nm (add M i j)) ∧
      (∀ i j z, VonNeumannArithmetic.Product (membership l) (nm i) (nm j) z ↔ z = nm (mul M i j))) :
    (lawSentence (Law.add (s := VonNeumannArithmetic.symbols))).TrueIn M ∧
    (lawSentence (Law.mul (s := VonNeumannArithmetic.symbols))).TrueIn M := by
  let S := VonNeumannArithmetic.symbols
  let spec := VonNeumannArithmetic.symbols_spec (membership l)
  constructor
  · intro i j a ha
    apply (law_three _ _ _ _ _).trans
    apply (cut3 l S.add ⟨_,fit i⟩ ⟨_,fit j⟩ ⟨a,ha⟩).symm.trans
    exact (spec.2.2.2.1 _ _ _).trans ((cal.1 i j _).trans (ident l ⟨a,ha⟩ ⟨_,fit _⟩).symm)
  · intro i j a ha
    apply (law_three _ _ _ _ _).trans
    apply (cut3 l S.mul ⟨_,fit i⟩ ⟨_,fit j⟩ ⟨a,ha⟩).symm.trans
    exact (spec.2.2.2.2 _ _ _).trans ((cal.2 i j _).trans (ident l ⟨a,ha⟩ ⟨_,fit _⟩).symm)

def presentation {M : Model} {S} (l : NameLaws M) (h : RawCalibration M S) :
    Presentation (membership l) S (reduct M) where
  name x := cls l (nm h x)
  inj := fun {x y} e => h.injective x y ((ident l (nm h x) (nm h y)).mpr e)
  domain a := by
    induction a using Quotient.ind with
    | _ raw => exact (cut1 l S.domain raw).trans ((h.domain raw.val raw.property).trans
        (exists_congr (fun x => ident l raw (nm h x))))
  zero a := by
    induction a using Quotient.ind with
    | _ raw => exact (cut1 l S.zero raw).trans ((h.zero raw.val raw.property).trans (ident l raw (nm h (num0 M))))
  succ x a := by
    induction a using Quotient.ind with
    | _ raw => exact (cut2 l S.succ (nm h x) raw).trans ((h.succ x raw.val raw.property).trans (ident l raw (nm h (next M x))))
  add x y a := by
    induction a using Quotient.ind with
    | _ raw => exact (cut3 l S.add (nm h x) (nm h y) raw).trans ((h.add x y raw.val raw.property).trans (ident l raw (nm h (add M x y))))
  mul x y a := by
    induction a using Quotient.ind with
    | _ raw => exact (cut3 l S.mul (nm h x) (nm h y) raw).trans ((h.mul x y raw.val raw.property).trans (ident l raw (nm h (mul M x y))))

theorem sentence_agrees {M : Model} {S} (l : NameLaws M) (h : RawCalibration M S)
    (p : Sentence sig) (arith : Item1IntrinsicArithmeticLeaves.Arithmetic p) :
    (HereditaryModel.atBase (SetArithmetic.sentence S p)).TrueIn M ↔ (translate p).TrueIn M := by
  let φ := SetArithmetic.sentence S p
  let nil : Fin 0 → NameAt (cut M 0) := Fin.elim0
  have q := quotient_truth_at l (cut M 0) φ nil
  have he : cls l ∘ nil = Fin.elim0 := funext fun k => k.elim0
  have re : (fun k => (nil k).val) = Fin.elim0 := funext fun k => k.elim0
  change SetArithmetic.Holds (membership l) φ (cls l ∘ nil) ↔ eval M φ (fun k => (nil k).val) at q
  rw [he,re] at q
  exact (HereditaryModel.atBase_spec M φ).trans (q.symm.trans
    ((SetArithmetic.sentence_spec (presentation l h) p arith).trans (NumericalEndpoint.sentence_spec p M).symm))

end LaverWA0.ArithmeticPath

namespace LaverWA0.RawEndpoint
open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
abbrev SetProof (e : Sentence sig) := HilbertDerivation WholenessProof.ZFWA0 [] (translation e)
end LaverWA0.RawEndpoint
