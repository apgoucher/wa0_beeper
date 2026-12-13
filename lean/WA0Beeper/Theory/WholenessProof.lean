import WA0Beeper.Theory.SetTheory
import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Soundness

/-! Native one-sorted Hilbert proofs in the language of membership and a
unary function j. The theory below lists its axiom schemata syntactically.
Extracted from `laver_wa0/WholenessProof.lean`. -/
namespace LaverWA0.WholenessProof

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffReflection (Eval)

abbrev lang : Signature where
  SortSymbol := Unit
  FuncSymbol := Unit
  RelSymbol := Unit
  funcDomain _ := [()]
  funcCodomain _ := ()
  relDomain _ := [(),()]

abbrev model {V : Type} (inh : Nonempty V) (m : V → V → Prop) (J : V → V) : Structure lang where
  Carrier _ := V
  nonempty _ := inh
  funcInterp | (), .cons x .nil => J x
  relInterp | (), .cons x (.cons y .nil) => m x y

private abbrev Expr (B : SortContext lang) := FirstOrder.Term lang B [] ()
private abbrev Form (B : SortContext lang) := Formula lang B []
private def top {B} : Expr (()::B) := .bvar .here
private def wk {B} (t : Expr B) : Expr (()::B) := t.weakenBound ()
private def mem {B} (x y : Expr B) : Form B := .rel () (.cons x (.cons y .nil))
private def image {B} (x : Expr B) : Expr B := .app (σ := lang) () (.cons x .nil)

private def onTuple {n B} (φ : HF.Formula n) (s : Fin n → Expr B) : Form B :=
  match φ with
  | .bot => .falsum
  | .eq i j => .equal (s i) (s j)
  | .mem i j => mem (s i) (s j)
  | .imp p q => .imp (onTuple p s) (onTuple q s)
  | .all p => .forallE () (onTuple p (Fin.cases top (wk ∘ s)))

def pureSentence (φ : HF.Formula 0) : Sentence lang := onTuple φ Fin.elim0

variable {V : Type} {inh : Nonempty V} {m : V → V → Prop} {J : V → V}
private abbrev Inp (B : SortContext lang) := Env (model inh m J) B []
private abbrev evals {B k} (η : Inp (inh := inh) (m := m) (J := J) B) (s : Fin k → Expr B) :=
  fun l => (s l).eval η

private theorem wk_at {B} (η : Inp (inh := inh) (m := m) (J := J) B) (z : V) (s : Expr B) :
    (wk s).eval (η.pushBound z) = s.eval η := FirstOrder.Term.eval_weakenBound ..

private theorem pure_spec {B n} (φ : HF.Formula n) (s : Fin n → Expr B)
    (η : Inp (inh := inh) (m := m) (J := J) B) :
    (onTuple φ s).satisfies η ↔ Eval (· = ·) m (fun _ => True) φ (evals η s) := by
  induction φ generalizing B with
  | bot | eq | mem => rfl
  | imp p q ih jh => exact imp_congr (ih s η) (jh s η)
  | all p ih =>
    apply forall_congr'
    intro x
    have h := ih (Fin.cases top (wk ∘ s)) (η.pushBound x)
    have e : evals (η.pushBound x) (Fin.cases top (wk ∘ s)) = Fin.cases x (evals η s) := by
      funext l; exact Fin.cases rfl (fun k => wk_at ..) l
    rw [e] at h
    exact h.trans ⟨fun a _ => a, fun a => a trivial⟩

theorem pureSentence_spec (inh : Nonempty V) (m : V → V → Prop) (J : V → V) (φ : HF.Formula 0) :
    (pureSentence φ).TrueIn (model inh m J) ↔ Eval (· = ·) m (fun _ => True) φ Fin.elim0 := by
  apply (pure_spec φ _ _).trans
  have e : evals (Env.empty (M := model inh m J)) (Fin.elim0 : Fin 0 → Expr []) = Fin.elim0 :=
    funext (fun k => k.elim0)
  rw [e]

private abbrev RT := Restriction.Term
private def boundedTerm {B} (s : Nat → Expr B) : RT → Expr B
  | .var k => s k
  | .appJ t => image (boundedTerm s t)

private def bounded {B} (s : Nat → Expr B) : Restriction.Bounded → Form B
  | .eq a b => .equal (boundedTerm s a) (boundedTerm s b)
  | .mem a b => mem (boundedTerm s a) (boundedTerm s b)
  | .neg p => .neg (bounded s p)
  | .conj p q => .conj (bounded s p) (bounded s q)
  | .disj p q => .disj (bounded s p) (bounded s q)
  | .exMem k t p => .existsE () (.conj (mem top (wk (boundedTerm s t)))
      (bounded (Restriction.assign (wk ∘ s) k top) p))
  | .allMem k t p => .forallE () (.imp (mem top (wk (boundedTerm s t)))
      (bounded (Restriction.assign (wk ∘ s) k top) p))

private theorem boundedTerm_spec {B} (η : Inp (inh := inh) (m := m) (J := J) B) (s : Nat → Expr B) (t : RT) :
    (boundedTerm s t).eval η = t.eval J (fun k => (s k).eval η) := by
  induction t with
  | var => rfl
  | appJ a ih => exact congrArg J ih

private theorem bounded_spec {B} (η : Inp (inh := inh) (m := m) (J := J) B) (s : Nat → Expr B)
    (p : Restriction.Bounded) :
    (bounded s p).satisfies η ↔ p.Holds m J (fun k => (s k).eval η) := by
  induction p generalizing B with
  | eq a b => exact Iff.of_eq (congrArg₂ Eq (boundedTerm_spec η s a) (boundedTerm_spec η s b))
  | mem a b => exact Iff.of_eq (congrArg₂ m (boundedTerm_spec η s a) (boundedTerm_spec η s b))
  | neg p ih => exact not_congr (ih η s)
  | conj p q ih jh => exact and_congr (ih η s) (jh η s)
  | disj p q ih jh => exact or_congr (ih η s) (jh η s)
  | exMem k t p ih | allMem k t p ih =>
    first | apply exists_congr | apply forall_congr'
    intro x
    first | apply and_congr | apply imp_congr
    · apply Iff.of_eq
      exact congrArg (m x) ((wk_at η x _).trans (boundedTerm_spec η s t))
    · apply (ih _ _).trans
      apply Iff.of_eq
      apply congrArg (fun v => p.Holds m J v)
      funext l
      by_cases h : l=k
      · simp [Restriction.assign,h,top]; rfl
      · simp only [Restriction.assign,if_neg h,Function.comp_apply]; exact wk_at ..

private def ctx : Nat → SortContext lang | 0 => [] | n+1 => ()::ctx n
private def slot : (n : Nat) → Fin n → Variable (ctx n) ()
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun k => .there (slot n k))
private abbrev params (n : Nat) (k : Fin n) : Expr (ctx n) := .bvar (slot n k)
private def close : (n : Nat) → Form (ctx n) → Sentence lang
  | 0, p => p
  | n+1, p => close n (.forallE () p)

private def envOf (M : Structure lang) : (n : Nat) → (Fin n → M.Carrier ()) → Env M (ctx n) []
  | 0, _ => Env.empty
  | n+1, ρ => by
    change Env M (()::ctx n) []
    exact (envOf M n (ρ ∘ Fin.succ)).pushBound (sort := ()) (ρ 0)

private theorem params_eval (M : Structure lang) (n : Nat) (ρ : Fin n → M.Carrier ()) (k : Fin n) :
    (params n k).eval (envOf M n ρ) = ρ k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih => exact Fin.cases rfl (fun l => ih _ l) k

private theorem close_spec (M : Structure lang) (n : Nat) (p : Form (ctx n)) :
    (close n p).TrueIn M ↔ ∀ ρ : Fin n → M.Carrier (), p.satisfies (envOf M n ρ) := by
  induction n with
  | zero => exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [close, ih]
    constructor
    · exact fun h ρ => h (ρ ∘ Fin.succ) (ρ 0)
    · intro h ρ x
      exact h (Fin.cases (motive := fun _ => M.Carrier ()) x ρ)

/-- Full pure Separation and Collection; the candidate x, and then the
witness y in Collection, occupy the newest formula slots. -/
def separation {n} (φ : HF.Formula (n+1)) : Sentence lang :=
  let a := wk (wk top)
  let b := wk top
  let ρ := wk ∘ wk ∘ wk ∘ params n
  close n (.forallE () (.existsE () (.forallE () (.iff (mem top b)
    (.conj (mem top a) (onTuple φ (Fin.cases top ρ)))))))

def collection {n} (φ : HF.Formula (n+2)) : Sentence lang :=
  let total := Formula.forallE () (.imp (mem top (wk top))
    (.existsE () (onTuple φ (Fin.cases top (Fin.cases (wk top) (wk ∘ wk ∘ wk ∘ params n))))))
  let collected := Formula.existsE () (.forallE () (.imp (mem top (wk (wk top)))
    (.existsE () (.conj (mem top (wk (wk top))) (onTuple φ (Fin.cases top
      (Fin.cases (wk top) (wk ∘ wk ∘ wk ∘ wk ∘ params n))))))))
  close n (.forallE () (.imp total collected))

def elementarity {n} (φ : HF.Formula n) : Sentence lang :=
  close n (.iff (onTuple φ (params n)) (onTuple φ (image ∘ params n)))

def moves : Sentence lang := .existsE () (.neg (.equal (image top) top))

/-- n old parameters are available; numerical slots beyond n use the carrier.
Taking n greater than every slot occurring in p gives unrestricted finite
parameter lists. Slot zero is the tested element. -/
def boundedSeparation (n : Nat) (p : Restriction.Bounded) : Sentence lang :=
  let ρ (k : Nat) : Expr (()::()::()::ctx n) :=
    if h : k<n then wk (wk (wk (params n ⟨k,h⟩))) else wk (wk top)
  close n (.forallE () (.existsE () (.forallE () (.iff (mem top (wk top))
    (.conj (mem top (wk (wk top))) (bounded (Restriction.assign ρ 0 top) p))))))

/-- One-sorted ZF in the Collection presentation, with the wholeness embedding.
The sole separation schema that admits j has bounded quantifiers. -/
inductive ZFWA0 : Theory lang where
  | core (ax : PureZFCore.Axiom) : ZFWA0 (pureSentence (PureZFCore.sentence ax))
  | sep {n} (φ : HF.Formula (n+1)) : ZFWA0 (separation φ)
  | collect {n} (φ : HF.Formula (n+2)) : ZFWA0 (collection φ)
  | moves : ZFWA0 moves
  | elementary {n} (φ : HF.Formula n) : ZFWA0 (elementarity φ)
  | boundedSep (n) (p : Restriction.Bounded) : ZFWA0 (boundedSeparation n p)


private theorem consEval {n B} (η : Inp (inh := inh) (m := m) (J := J) B) (s : Fin n → Expr B) (t : Expr B) :
    evals η (Fin.cases t s) = Fin.cases (t.eval η) (evals η s) :=
  funext (fun i => Fin.cases rfl (fun _ => rfl) i)

private theorem topEval {B} (M : Structure lang) (η : Env M B []) (x : M.Carrier ()) :
    top.eval (η.pushBound x) = x := rfl

private theorem paramsEval (n) (ρ : Fin n → V) :
    evals (envOf (model inh m J) n ρ) (params n) = ρ := funext (params_eval (model inh m J) n ρ)

private theorem threeParams (n) (ρ : Fin n → V) (a b c : V) :
    evals ((((envOf (model inh m J) n ρ).pushBound a).pushBound b).pushBound c)
      (wk ∘ wk ∘ wk ∘ params n) = ρ := by
  funext k
  simp only [evals,Function.comp_apply,wk,FirstOrder.Term.eval_weakenBound,params_eval]
private theorem fourParams (n) (ρ : Fin n → V) (a b c d : V) :
    evals (((((envOf (model inh m J) n ρ).pushBound a).pushBound b).pushBound c).pushBound d)
      (wk ∘ wk ∘ wk ∘ wk ∘ params n) = ρ := by
  funext k
  simp only [evals,Function.comp_apply,wk,FirstOrder.Term.eval_weakenBound,params_eval]

theorem schemaSound (inh : Nonempty V) (m : V → V → Prop) (J : V → V)
    (ax : HereditaryModel.SatisfiesZFWA0 m J) : Theory.Models (model inh m J) ZFWA0 := by
  intro σ h
  cases h with
  | core a => exact (pureSentence_spec inh m J _).mpr (ax.core a)
  | moves => exact ax.moves
  | @elementary n φ =>
    apply (close_spec _ _ _).mpr
    intro ρ
    change ((onTuple φ (params n)).satisfies _ ↔ (onTuple φ (image ∘ params n)).satisfies _)
    simp only [pure_spec,paramsEval]
    have e : evals (envOf (model inh m J) n ρ) (image ∘ params n) = J ∘ ρ :=
      funext fun k => congrArg J (params_eval _ n ρ k)
    rw [e]; exact ax.elementary φ ρ
  | @sep n φ =>
    apply (close_spec _ _ _).mpr
    intro ρ a
    obtain ⟨b,hb⟩ := ax.separation φ ρ a
    refine ⟨b,fun x => ?_⟩
    change (m x b ↔ m x a ∧ (onTuple φ _).satisfies _)
    simpa only [pure_spec, consEval, topEval, threeParams (inh := inh) (m := m) (J := J) n ρ] using hb x
  | @collect n φ =>
    apply (close_spec _ _ _).mpr
    intro ρ a total
    change (∀ x : V, m x a → ∃ y : V, (onTuple φ _).satisfies _) at total
    have ht : ∀ x, m x a → ∃ y, Eval (· = ·) m (fun _ => True) φ (Fin.cases y (Fin.cases x ρ)) := by
      simpa only [pure_spec, consEval, topEval, wk_at, threeParams (inh := inh) (m := m) (J := J) n ρ] using total
    obtain ⟨b,hb⟩ := ax.collection φ a ρ ht
    refine ⟨b,fun x hx => ?_⟩
    change ∃ y : V, m y b ∧ (onTuple φ _).satisfies _
    simpa only [pure_spec, consEval, topEval, wk_at, fourParams (inh := inh) (m := m) (J := J) n ρ] using hb x hx
  | boundedSep n p =>
    apply (close_spec _ _ _).mpr
    intro ρ a
    let vals (k : Nat) : V := if h : k<n then ρ ⟨k,h⟩ else a
    obtain ⟨b,hb⟩ := ax.boundedSeparation p vals a
    refine ⟨b,fun x => ?_⟩
    change m x b ↔ m x a ∧ (bounded (Restriction.assign _ 0 top) p).satisfies _
    rw [bounded_spec]
    apply (hb x).trans
    apply and_congr_right
    intro _
    apply Iff.of_eq
    apply congrArg (fun f => p.Holds m J f)
    symm
    funext k
    by_cases z : k=0
    · subst k; rfl
    by_cases h : k<n
    · simp only [Restriction.assign,if_neg z,dif_pos h,vals]
      exact (wk_at ..).trans ((wk_at ..).trans ((wk_at ..).trans (params_eval _ n ρ _)))
    · simp only [Restriction.assign,if_neg z,dif_neg h,vals]; rfl

/- A formula can only inspect finitely many slots. This makes it possible to
pass from universal closures over finite tuples to arbitrary environments. -/
private theorem term_finite (t : Restriction.Term) :
    ∃ n : Nat, ∀ f g : Nat → V, (∀ k, k < n → f k = g k) → t.eval J f = t.eval J g := by
  induction t with
  | var k => exact ⟨k+1, fun _ _ h => h k (Nat.lt_succ_self _)⟩
  | appJ t ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, fun f g agree => congrArg J (h f g agree)⟩

private theorem bounded_finite (p : Restriction.Bounded) :
    ∃ n : Nat, ∀ f g : Nat → V, (∀ k, k < n → f k = g k) →
      (p.Holds m J f ↔ p.Holds m J g) := by
  induction p with
  | eq t u | mem t u =>
    obtain ⟨a, ht⟩ := term_finite (J := J) t
    obtain ⟨b, hu⟩ := term_finite (J := J) u
    refine ⟨max a b, fun f g h => ?_⟩
    simp only [Restriction.Bounded.Holds, ht f g (fun i hi => h i (by omega)),
      hu f g (fun i hi => h i (by omega))]
  | neg p ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, fun f g agree => not_congr (h f g agree)⟩
  | conj p q ih jh | disj p q ih jh =>
    obtain ⟨a, hp⟩ := ih
    obtain ⟨b, hq⟩ := jh
    refine ⟨max a b, fun f g h => ?_⟩
    simp only [Restriction.Bounded.Holds, hp f g (fun i hi => h i (by omega)),
      hq f g (fun i hi => h i (by omega))]
  | exMem l t p ih | allMem l t p ih =>
    obtain ⟨a, ht⟩ := term_finite (J := J) t
    obtain ⟨b, hp⟩ := ih
    refine ⟨max a b, fun f g h => ?_⟩
    rw [Restriction.Bounded.Holds, Restriction.Bounded.Holds, ht f g (fun i hi => h i (by omega))]
    first | apply exists_congr | apply forall_congr'
    intro x
    first | apply and_congr Iff.rfl | apply imp_congr Iff.rfl
    apply hp
    intro i hi
    simp only [Restriction.assign, h i (by omega)]

/-- A structure for the membership relation and the unary function satisfies
our syntactic axiom list exactly when it satisfies the ordinary semantic
clauses of ZF + WA₀. In particular, bounded Separation uses all parameters. -/
theorem schema_iff (inh : Nonempty V) (m : V → V → Prop) (J : V → V) :
    Theory.Models (model inh m J) ZFWA0 ↔ HereditaryModel.SatisfiesZFWA0 m J := by
  refine ⟨fun ax => ?_, schemaSound inh m J⟩
  refine ⟨fun a => (pureSentence_spec inh m J _).mp (ax _ (.core a)), ?_, ?_,
    ax _ .moves, ?_, ?_⟩
  · intro n φ ρ a
    obtain ⟨b,hb⟩ := (close_spec _ _ _).mp (ax _ (.sep φ)) ρ a
    refine ⟨b, fun x => ?_⟩
    specialize hb x
    change (m x b ↔ m x a ∧ (onTuple φ _).satisfies _) at hb
    simpa only [pure_spec, consEval, topEval, threeParams (inh := inh) (m := m) (J := J) n ρ] using hb
  · intro n φ a ρ total
    have hc := (close_spec _ _ _).mp (ax _ (.collect φ)) ρ a
    refine Exists.elim (hc ?_) (fun b hb => ⟨b, fun x hx => ?_⟩)
    · change (∀ x : V, m x a → ∃ y : V, (onTuple φ _).satisfies _)
      simpa only [pure_spec, consEval, topEval, wk_at,
        threeParams (inh := inh) (m := m) (J := J) n ρ] using total
    · specialize hb x hx
      change (∃ y : V, m y b ∧ (onTuple φ _).satisfies _) at hb
      simpa only [pure_spec, consEval, topEval, wk_at,
        fourParams (inh := inh) (m := m) (J := J) n ρ] using hb
  · intro n φ ρ
    have h := (close_spec _ _ _).mp (ax _ (.elementary φ)) ρ
    change ((onTuple φ (params n)).satisfies _ ↔ (onTuple φ (image ∘ params n)).satisfies _) at h
    have e : evals (envOf (model inh m J) n ρ) (image ∘ params n) = J ∘ ρ :=
      funext fun k => congrArg J (params_eval (model inh m J) n ρ k)
    simpa only [pure_spec,paramsEval,e] using h
  · intro p vals a
    obtain ⟨n, agree⟩ := bounded_finite (m := m) (J := J) p
    let ρ : Fin n → V := fun k => vals k
    obtain ⟨b,hb⟩ := (close_spec _ _ _).mp (ax _ (.boundedSep n p)) ρ a
    refine ⟨b,fun x => ?_⟩
    specialize hb x
    change (m x b ↔ m x a ∧ (bounded (Restriction.assign _ 0 top) p).satisfies _) at hb
    rw [bounded_spec] at hb
    apply hb.trans
    apply and_congr Iff.rfl
    apply agree
    intro k hk
    by_cases z : k = 0
    · subst k; rfl
    simp only [Restriction.assign,if_neg z,dif_pos hk]
    exact (wk_at ..).trans ((wk_at ..).trans ((wk_at ..).trans (params_eval (model inh m J) n ρ ⟨k,hk⟩)))

end LaverWA0.WholenessProof
