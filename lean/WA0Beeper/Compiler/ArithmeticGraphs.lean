import WA0Beeper.Compiler.NumeralCut

/-! Source proofs certifying the numerical initial segment in the same
shared split used by the finite proof. -/
namespace LaverWA0.RawScopedNumericalCut
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawHereditaryCutStage (At)
open RawNumericalCutAbsoluteness (InitialCut accessibleCut)
open RawGuardedArithmetic (name)
open RawCutNumericalLaws (In)

private abbrev W {M G} (s : RawRequest.PathNames G) (η : Env M [] G) :=
  RawHereditaryTranslation.model (s.model M η.freeVal)

private def liftEnv {M G B F} (s : RawRequest.PathNames G) (θ : Env M [] G) (η : Env M B F) :
    Env (W s θ) B F := ⟨η.boundVal,η.freeVal⟩

private theorem numTerm {M G B F} (s : RawRequest.PathNames G) (θ : Env M [] G) (η : Env M B F)
    {k : Kind} (t : FirstOrder.Term language B F k) (numeric : k = .num) : t.eval (liftEnv s θ η) = t.eval η := by
  match t with
  | .bvar _ | .fvar _ | .app CutoffCompactness.Func.zero .nil => rfl
  | .app CutoffCompactness.Func.graph .nil | .app (CutoffCompactness.Func.cutoff _) .nil | .app CutoffCompactness.Func.numeralName (.cons _ .nil) => cases numeric
  | .app CutoffCompactness.Func.succ (.cons x .nil) =>
    exact congrArg (fun v => M.funcInterp .succ (.cons v .nil)) (numTerm s θ η x rfl)
  | .app CutoffCompactness.Func.add (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun a b => M.funcInterp .add (.cons a (.cons b .nil))) (numTerm s θ η x rfl) (numTerm s θ η y rfl)
  | .app CutoffCompactness.Func.mul (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun a b => M.funcInterp .mul (.cons a (.cons b .nil))) (numTerm s θ η x rfl) (numTerm s θ η y rfl)
termination_by t.size
decreasing_by all_goals simp only [Term.size,Arguments.size]; omega

theorem paFormula {M G B F} (s : RawRequest.PathNames G) (θ : Env M [] G) (p : Formula language B F)
    (supported : Arithmetic p) (η : Env M B F) : p.satisfies (liftEnv s θ η) ↔ p.satisfies η := by
  induction p with
  | truth | falsum => rfl
  | rel => contradiction
  | equal x y => cases supported; exact Iff.of_eq (congrArg₂ Eq (numTerm s θ η x rfl) (numTerm s θ η y rfl))
  | neg _ ih => exact not_congr (ih supported η)
  | imp _ _ ih jh => exact imp_congr (ih supported.1 η) (jh supported.2 η)
  | iff _ _ ih jh => exact iff_congr (ih supported.1 η) (jh supported.2 η)
  | conj _ _ ih jh => exact and_congr (ih supported.1 η) (jh supported.2 η)
  | disj _ _ ih jh => exact or_congr (ih supported.1 η) (jh supported.2 η)
  | forallE _ _ ih => obtain ⟨rfl,body⟩ := supported; exact forall_congr' fun x => ih body (η.pushBound x)
  | existsE _ _ ih => obtain ⟨rfl,body⟩ := supported; exact exists_congr fun x => ih body (η.pushBound x)

noncomputable def arithmeticAt (w : Setup) (N : Nat) {a} (law : ScopeArithmetic.PA a) : At w N a := by
  apply Proof.kernel
  apply ScopeCollection.logicOver
  intro M classes η
  let s := Setup.names N
  apply (s.sentence_spec ..).mpr
  apply (RawHereditaryTranslation.sentence_spec ..).mpr
  have empty : liftEnv s η (Env.empty (M := M)) = Env.empty := Env.ext (fun i => nomatch i) (fun i => nomatch i)
  simpa only [Formula.TrueIn,empty] using
    (paFormula s η a (ScopeArithmetic.supported law) Env.empty).mpr (classes a (ScopeArithmetic.numberLeaf law))

/-- A shared path realizes all five initial-cut axioms at once. -/
private noncomputable def fromCut (w : Setup) (N : Nat) (a : Sentence language)
    (valid : ∀ M : Model, (c : InitialCut M) → (∀ n, c.carrier n ↔ In M n) → a.TrueIn M) : At w N a := by
  apply Proof.impE (a := w.numeralInside N)
  apply Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes literal fits
  let s := Setup.names N
  let world := W s η
  have pa : Theory.Models M ScopeArithmetic.PA := fun t h => classes t (ScopeArithmetic.numberLeaf h)
  let c := accessibleCut pa ((RawEventualStage.numeralSpec η).mp literal) classes
  have below := (s.sentence_spec η Setup.firstNumeral).mp fits
  apply (s.sentence_spec ..).mpr
  apply (RawHereditaryTranslation.sentence_spec ..).mpr
  let inherited : InitialCut world := ⟨c.carrier,c.zero_mem,c.succ_mem,c.add_mem,c.mul_mem,c.downward⟩
  apply valid world inherited
  intro n
  constructor
  · intro hn
    refine ⟨hn,name M n,below n,?_⟩
    change CutoffReflection.eqv world (name M n) (name M n)
    rw [show CutoffReflection.eqv world = RawAccessibleNames.Eqv M from RawFiniteSetOperations.eqRead s η]
    exact (RawBisimulation.equal_equivalence codes).refl _
  · exact fun h => h.1

open RawCutNumericalLaws in
noncomputable def startsAt (w : Setup) (N : Nat) : At w N starts :=
  fromCut w N starts fun M c h => (starts_spec M).mpr ((h _).mp c.zero_mem)

open RawCutNumericalLaws in
noncomputable def advanceAt (w : Setup) (N : Nat) : At w N advance :=
  fromCut w N advance fun M c h => (advance_spec M).mpr fun _ hx => (h _).mp (c.succ_mem ((h _).mpr hx))

open RawCutNumericalLaws in
noncomputable def plusAt (w : Setup) (N : Nat) : At w N plus :=
  fromCut w N plus fun M c h => (plus_spec M).mpr fun _ _ hx hy => (h _).mp (c.add_mem ((h _).mpr hx) ((h _).mpr hy))

open RawCutNumericalLaws in
noncomputable def timesAt (w : Setup) (N : Nat) : At w N times :=
  fromCut w N times fun M c h => (times_spec M).mpr fun _ _ hx hy => (h _).mp (c.mul_mem ((h _).mpr hx) ((h _).mpr hy))

open RawCutNumericalLaws in
noncomputable def initialAt (w : Setup) (N : Nat) : At w N initial :=
  fromCut w N initial fun M c h => (initial_spec M).mpr fun _ _ lt hy =>
    (h _).mp (RawNumericalCutAbsoluteness.cutDown c ((h _).mpr hy) (Or.inl lt))

end LaverWA0.RawScopedNumericalCut

/-! Interpret the raw language in the arithmetic initial cut. Raw names
still have literal membership. Smallness additionally requires accessibility
of its first argument. This is the working model for the recursion graph. -/
namespace LaverWA0.RawNumericalCutLanguage
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawNumericalCutAbsoluteness (InitialCut accessibleCut)
open RawAccessibleNames (Accessible)
open RawGuardedArithmetic (Members name)

/-- Both arguments of raw membership still range over all raw names. -/
def literalModel {M : Model} (c : InitialCut M) : Model :=
  {c.model with relInterp := fun r a => match r, a with
    | .below,.cons x (.cons y .nil) => Accessible M x ∧ CutoffReflection.below M x y
    | r, a => c.model.relInterp r a}

theorem readSame (M : Model) (c : InitialCut M) :
    RawBisimulation.read (literalModel c) RawEventualStage.relation = RawBisimulation.read M RawEventualStage.relation := by
  funext C x y
  apply propext
  apply (RawRelationCodes.read_spec ..).trans
  apply Iff.trans _ (RawRelationCodes.read_spec M RawRelationCodes.coordinates C x y).symm
  apply exists_congr; intro z
  exact and_congr Iff.rfl Iff.rfl

private def guard {B F} (x : FirstOrder.Term language B F .raw) : Formula language B F :=
  (RawAccessibleNames.guard (.fvar (.here : Variable [Kind.raw] Kind.raw))).substitute
    (.map VariableSubstitution.empty (VariableSubstitution.cons x VariableSubstitution.empty))

private theorem guard_spec {M B F} (η : Env M B F) (x : FirstOrder.Term language B F .raw) :
    (guard x).satisfies η ↔ Accessible M (x.eval η) :=
  (Formula.satisfies_substitute ..).trans (RawAccessibleNames.guard_spec ..)

def formula {B F} : Formula language B F → Formula language B F
  | .truth => .truth
  | .falsum => .falsum
  | .equal x y => .equal x y
  | .rel .below (.cons x (.cons y .nil)) => (guard x).conj (.rel .below (.cons x (.cons y .nil)))
  | .rel .member a => .rel .member a
  | .rel .belongs a => .rel .belongs a
  | .rel .equivName a => .rel .equivName a
  | .rel .graphAt a => .rel .graphAt a
  | .neg p => .neg (formula p)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .forallE .num p => .forallE .num ((guard (nu (.bvar .here))).imp (formula p))
  | .existsE .num p => .existsE .num ((guard (nu (.bvar .here))).conj (formula p))
  | .forallE .raw p => .forallE .raw (formula p)
  | .existsE .raw p => .existsE .raw (formula p)
  | .forallE .cls p => .forallE .cls (formula p)
  | .existsE .cls p => .existsE .cls (formula p)

private def up {M : Model} (c : InitialCut M) : (s : Kind) → (literalModel c).Carrier s → M.Carrier s
  | .num,i => i.val
  | .raw,x => x
  | .cls,C => C

private theorem upInjective {M : Model} (c : InitialCut M) (s : Kind) : Function.Injective (up c s) := by
  cases s with
  | num => exact Subtype.val_injective
  | raw | cls => exact fun _ _ h => h

def env {M : Model} (c : InitialCut M) {B F} (η : Env (literalModel c) B F) : Env M B F :=
  ⟨fun {s} i => up c s (η.boundVal i), fun {s} i => up c s (η.freeVal i)⟩

private theorem push {M : Model} (c : InitialCut M) {B F s} (η : Env (literalModel c) B F) (i : (literalModel c).Carrier s) :
    env c (η.pushBound i) = (env c η).pushBound (up c s i) := by
  apply Env.ext
  · intro _ v; cases v <;> rfl
  · intro _ v; rfl

private theorem pushFree {M : Model} (c : InitialCut M) {B F s} (η : Env (literalModel c) B F) (i : (literalModel c).Carrier s) :
    env c (η.pushFree i) = (env c η).pushFree (up c s i) := by
  apply Env.ext
  · intro _ v; rfl
  · intro _ v; cases v <;> rfl

private theorem term {M : Model} (c : InitialCut M) {B F s} (η : Env (literalModel c) B F) :
    (t : FirstOrder.Term language B F s) → t.eval (env c η) = up c s (t.eval η)
  | .bvar _ | .fvar _ | .app Func.zero .nil | .app Func.graph .nil | .app (Func.cutoff _) .nil => rfl
  | .app Func.succ (.cons n .nil) => congrArg (fun i => M.funcInterp .succ (.cons i .nil)) (term c η n)
  | .app Func.numeralName (.cons n .nil) => congrArg (name M) (term c η n)
  | .app Func.add (.cons n (.cons m .nil)) => congrArg₂ (RawNumericalCutAbsoluteness.add M) (term c η n) (term c η m)
  | .app Func.mul (.cons n (.cons m .nil)) => congrArg₂ (RawNumericalCutAbsoluteness.mul M) (term c η n) (term c η m)
termination_by t => t.size
decreasing_by all_goals simp only [Term.size, Arguments.size]; omega

private theorem atom {M : Model} (c : InitialCut M) {B F} (η : Env (literalModel c) B F)
    (r : Rel) (a : Arguments language B F (language.relDomain r)) :
    (formula (.rel r a)).satisfies (env c η) ↔ (Formula.rel r a).satisfies η := by
  match r,a with
  | .below,.cons x (.cons y .nil) =>
    change ((guard x).satisfies _ ∧ CutoffReflection.below M (x.eval _) (y.eval _)) ↔ _
    rw [guard_spec,term c η x,term c η y]
    rfl
  | .member,.cons x (.cons y .nil) | .equivName,.cons x (.cons y .nil) | .belongs,.cons x (.cons y .nil) =>
    simp only [formula,Formula.satisfies,Arguments.eval,term]
    rfl
  | .graphAt,.cons g (.cons x (.cons y .nil)) =>
    simp only [formula,Formula.satisfies,Arguments.eval,term]
    rfl

theorem formula_spec {M : Model} (c : InitialCut M) (meaning : ∀ n, c.carrier n ↔ Accessible M (name M n))
    {B F} (p : Formula language B F) (η : Env (literalModel c) B F) :
    (formula p).satisfies (env c η) ↔ p.satisfies η := by
  induction p with
  | truth | falsum => rfl
  | equal x y =>
    change x.eval (env c η) = y.eval (env c η) ↔ x.eval η = y.eval η
    rw [term,term]
    exact (upInjective c _).eq_iff
  | rel r a => exact atom c η r a
  | neg _ ih => exact not_congr (ih η)
  | conj _ _ ih jh => exact and_congr (ih η) (jh η)
  | disj _ _ ih jh => exact or_congr (ih η) (jh η)
  | imp _ _ ih jh => exact imp_congr (ih η) (jh η)
  | iff _ _ ih jh => exact iff_congr (ih η) (jh η)
  | forallE s p ih =>
    cases s with
    | raw =>
      apply forall_congr'; intro x
      have h := ih (@Env.pushBound language (literalModel c) _ _ Kind.raw η x)
      rw [push (s := Kind.raw) c η x] at h
      exact h
    | cls =>
      apply forall_congr'; intro x
      have h := ih (@Env.pushBound language (literalModel c) _ _ Kind.cls η x)
      rw [push (s := Kind.cls) c η x] at h
      exact h
    | num =>
      constructor
      · intro all i
        apply (ih (η.pushBound i)).mp
        rw [push]
        exact all i.val ((guard_spec ..).mpr ((meaning i.val).mp i.property))
      · intro all i hi
        let v : (literalModel c).Carrier .num := ⟨i,(meaning i).mpr ((guard_spec ..).mp hi)⟩
        simpa only [push,up] using (ih (η.pushBound (sort := Kind.num) v)).mpr (all v)
  | existsE s p ih =>
    cases s with
    | raw =>
      apply exists_congr; intro x
      have h := ih (@Env.pushBound language (literalModel c) _ _ Kind.raw η x)
      rw [push (s := Kind.raw) c η x] at h
      exact h
    | cls =>
      apply exists_congr; intro x
      have h := ih (@Env.pushBound language (literalModel c) _ _ Kind.cls η x)
      rw [push (s := Kind.cls) c η x] at h
      exact h
    | num =>
      constructor
      · rintro ⟨i,hi,y⟩
        let v : (literalModel c).Carrier .num := ⟨i,(meaning i).mpr ((guard_spec ..).mp hi)⟩
        refine ⟨v,(ih (η.pushBound (sort := Kind.num) v)).mp ?_⟩
        simpa only [push,up] using y
      · rintro ⟨i,yes⟩
        exact ⟨i.val,(guard_spec ..).mpr ((meaning i.val).mp i.property),
          by simpa only [push,up] using (ih (η.pushBound i)).mpr yes⟩

variable {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (members : Members M)
  (classes : Theory.Models M (WithComprehension ScopeArithmetic.PA))

local notation "I" => accessibleCut pa members classes
local notation "W" => literalModel I

/-- The same class can be used in the submodel after translating its
defining formula at the supplied assignment. -/
theorem comprehension {F} (p : Form (.raw::F)) : (CutoffCompactness.comprehension p).TrueIn W := by
  apply comprehension_of_classes
  intro η
  obtain ⟨C,h⟩ := classOfFormula (formula p) (classes _ (.classOf _)) (env I η)
  refine ⟨C,fun x => (h x).trans ?_⟩
  have t := formula_spec I (fun _ => Iff.rfl) p (@Env.pushFree language W [] F Kind.raw η x)
  rw [pushFree (s := Kind.raw) I η x] at t
  exact t

/-- Every definable predicate of the literal submodel admits induction,
even with raw and class parameters. The outside induction predicate is
guarded, so the step uses only an eligible predecessor. -/
theorem iterate {F} (η : Env W [] F) (q : Form (.num::F))
    (base : q.satisfies (η.pushFree (sort := Kind.num) (RawGuardedArithmetic.zero W)))
    (step : ∀ i : (W).Carrier .num, q.satisfies (η.pushFree i) →
      q.satisfies (η.pushFree (RawGuardedArithmetic.next W i))) (n : (W).Carrier .num) :
    q.satisfies (η.pushFree n) := by
  let P (i : M.Carrier .num) := (I).carrier i → (formula q).satisfies ((env I η).pushFree (sort := Kind.num) i)
  let test : Form (.num::F) := (guard (nu (.fvar .here))).imp (formula q)
  have code (i : M.Carrier .num) : test.satisfies ((env I η).pushFree (sort := Kind.num) i) ↔ P i :=
    imp_congr (guard_spec ..) Iff.rfl
  have same (i : (W).Carrier .num) : (formula q).satisfies ((env I η).pushFree (sort := Kind.num) i.val) ↔
      q.satisfies (η.pushFree i) := by
    have h := formula_spec I (fun _ => Iff.rfl) q (η.pushFree i)
    rw [pushFree] at h
    exact h
  apply (same n).mp
  apply RawGuardedArithmetic.formulaInduction pa members classes (env I η) test code _ _ n.property n.property
  · exact fun _ => (same (RawGuardedArithmetic.zero W)).mpr base
  · intro i ih hs
    let j : (W).Carrier .num := ⟨i,(RawGuardedArithmetic.successorAccessible pa members classes i).mp hs⟩
    exact (same (RawGuardedArithmetic.next W j)).mpr (step j ((same j).mp (ih j.property)))

theorem induction {F} (η : Env W [] F) : RawClassInduction.sentence.satisfies η := by
  intro C base step n
  let p : Form [.num,.cls] := .rel .belongs (.cons (nu (.fvar .here)) (.cons (.fvar (.there .here)) .nil))
  exact iterate pa members classes (@Env.pushFree language W [] [] Kind.cls Env.empty C) p base step n

theorem open_spec {Q : Model} {F} (η : Env Q [] F) (p : Formula language [Kind.num] F)
    (i : Q.Carrier .num) : (@Formula.openBoundTop language F Kind.num p).satisfies (η.pushFree i) ↔ p.satisfies (η.pushBound i) := by
  let σ : Substitution language [Kind.num] F [] (Kind.num::F) :=
    .map (VariableSubstitution.instantiateTop (FreshVariable.newest (σ := language) (free := F) Kind.num))
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num))
  change (p.substitute σ).satisfies (η.pushFree (sort := Kind.num) i) ↔ _
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq; apply congrArg (fun e => p.satisfies e)
  exact Env.ext (fun v => by cases v with | here => rfl | there v => cases v) (fun _ => rfl)

private theorem close {Q : Model} {F} (p : Form F) (h : ∀ ξ : Env Q [] F, p.satisfies ξ) :
    (Metatheory.Formula.forall_close p).TrueIn Q := by
  induction F with
  | nil => exact h Env.empty
  | cons s F ih => exact ih _ (fun ξ => (Formula.satisfies_forallFreeTop ..).mpr (fun i => h (ξ.pushFree i)))

private def shift {F} : Substitution language [.num] F [.num] F :=
  .map (VariableSubstitution.cons (.app (σ := language) .succ (.cons (.bvar .here) .nil))
    VariableSubstitution.empty) VariableSubstitution.freeId

theorem paModel : Theory.Models W ScopeArithmetic.PA := by
  intro s ax
  cases ax with
  | nonzero => exact fun i h => pa _ .nonzero i.val (congrArg Subtype.val h)
  | injective => exact fun a b h => Subtype.ext (pa _ .injective a.val b.val (congrArg Subtype.val h))
  | predecessor =>
    intro i
    rcases pa _ .predecessor i.val with e | ⟨j,e⟩
    · exact Or.inl (Subtype.ext e)
    · change i.val = RawGuardedArithmetic.next M j at e
      exact Or.inr ⟨⟨j,(RawGuardedArithmetic.successorAccessible pa members classes j).mp (e ▸ i.property)⟩,Subtype.ext e⟩
  | addZero => exact fun i => Subtype.ext (pa _ .addZero i.val)
  | addSucc => exact fun a b => Subtype.ext (pa _ .addSucc a.val b.val)
  | mulZero => exact fun i => Subtype.ext (pa _ .mulZero i.val)
  | mulSucc => exact fun a b => Subtype.ext (pa _ .mulSucc a.val b.val)
  | induction p _ _ =>
    apply close
    intro η
    rintro ⟨base,step⟩ n
    apply (open_spec η p n).mp
    apply iterate pa members classes η (@Formula.openBoundTop language _ Kind.num p) _ _ n
    · exact (open_spec ..).mpr ((Formula.satisfies_instantiateTop ..).mp base)
    · intro i hi
      apply (open_spec ..).mpr
      have advance := (Formula.satisfies_substitute (η.pushBound i) shift p).mp (step i ((open_spec η p i).mp hi))
      have same : (@Env.pushBound language W [] _ Kind.num η i).pullback shift =
          η.pushBound (sort := Kind.num) (RawGuardedArithmetic.next W i) := by
        apply Env.ext
        · intro _ v; cases v with | here => rfl | there v => cases v
        · intro _ v; rfl
      exact same ▸ advance

theorem models : Theory.Models W (WithComprehension ScopeArithmetic.PA) := by
  intro s ax
  cases ax with
  | number h _ => exact paModel pa members classes s h
  | classOf p => exact comprehension pa members classes p

end LaverWA0.RawNumericalCutLanguage

/-! Localize the hereditary slice of each arithmetic graph at the same
cutoff as the arguments. The witness test binds the original graph so its
only parameter is numerical. -/
namespace LaverWA0.RawGuardedBinary
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawAccessibleNames (Accessible)
open RawGuardedArithmetic (Members name)
open RawRecursionGraphs (Double Ordered Good Operation value)
open RawNumericalCutAbsoluteness (accessibleCut)

theorem doubleAccessible {M : Model} {T} (classes : Theory.Models M (WithComprehension T)) {x y p}
    (pair : Double M x y p) : Accessible M p ↔ Accessible M x ∧ Accessible M y := by
  constructor
  · intro h
    have child := (RawAccessibleNames.unfoldGuard classes p).mp h
    exact ⟨child x ((pair x).mpr (.inl rfl)),child y ((pair y).mpr (.inr rfl))⟩
  · rintro ⟨hx,hy⟩
    apply RawAccessibleNames.introAccessible
    intro z hz
    rcases (pair z).mp hz with rfl | rfl
    · exact hx
    · exact hy

theorem orderedAccessible {M : Model} {T} (classes : Theory.Models M (WithComprehension T)) {x y p}
    (h : Ordered M x y p) : Accessible M p ↔ Accessible M x ∧ Accessible M y := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  rw [doubleAccessible classes hp,doubleAccessible classes hs,doubleAccessible classes ht]
  tauto

def Filtered {M : Model} (op : Operation) (a : M.Carrier .num) (h : M.Carrier .raw) :=
  ∃ g, Good M op a g ∧ ∀ p, CutoffReflection.mem M p h ↔ CutoffReflection.mem M p g ∧ Accessible M p

private def keepArgs : VariableRenaming [Kind.raw,Kind.num] [Kind.raw,Kind.raw,Kind.num] :=
  fun i => by cases i with | here => exact .here | there j => exact .there (.there j)
private abbrev raw0 {F} : Raw (.raw::F) := .fvar .here
private abbrev raw1 {F} : Raw (.raw::.raw::F) := .fvar (.there .here)
private abbrev raw2 {F} : Raw (.raw::.raw::.raw::F) := .fvar (.there (.there .here))

def filtered (op : Operation) : Form [.raw,.num] :=
  (((RawRecursionGraphs.graphTest op).renameFree keepArgs).conj
    (((member raw0 raw2).iff ((member raw0 raw1).conj (RawAccessibleNames.guard raw0))).forallFreeTop Kind.raw)).existsFreeTop Kind.raw

theorem filtered_spec {M : Model} (η : Env M [] [.raw,.num]) (op : Operation) :
    (filtered op).satisfies η ↔ Filtered op (η.freeVal (.there .here)) (η.freeVal .here) := by
  apply (Formula.satisfies_existsFreeTop ..).trans
  apply exists_congr; intro g
  apply and_congr
  · apply (Formula.satisfies_rename (η.pushFree (sort := Kind.raw) g) (.free (σ := language) keepArgs) (RawRecursionGraphs.graphTest op)).trans
    exact RawRecursionGraphs.graphSpec _ _ _ _
  · apply (Formula.satisfies_forallFreeTop ..).trans
    apply forall_congr'; intro p
    exact iff_congr Iff.rfl (and_congr Iff.rfl (RawAccessibleNames.guard_spec ..))

private def obtainGraph (op : Operation) : RawTerminalPull.Numerical [] :=
  .number (.test (filtered op) (by cases op <;> decide +kernel))

def atNode {F} (c : Raw F) (op : Operation) : Form F :=
  let ρ : Actual [.raw,.num] (.raw::.num::F) := VariableSubstitution.cons raw0
    (VariableSubstitution.cons (.fvar (.there .here)) VariableSubstitution.empty)
  ((below raw0 (c.weakenFree Kind.num |>.weakenFree Kind.raw)).conj (inst (filtered op) ρ)
    |>.existsFreeTop Kind.raw).forallFreeTop Kind.num

theorem atNode_spec {M F} (η : Env M [] F) (c : Raw F) (op : Operation) :
    (atNode c op).satisfies η ↔ ∀ a, ∃ h, CutoffReflection.below M h (c.eval η) ∧ Filtered op a h := by
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro a
  apply (Formula.satisfies_existsFreeTop ..).trans
  apply exists_congr; intro h
  apply and_congr
  · change CutoffReflection.below M h ((c.weakenFree Kind.num |>.weakenFree Kind.raw).eval _) ↔ _
    rw [FirstOrder.Term.eval_weakenFree,FirstOrder.Term.eval_weakenFree]
  · exact (Formula.satisfies_substituteFree ..).trans (filtered_spec ..)

/-- The slice supplied by local separation can be one cutoff higher.
Localize its entire specification, including its bound graph, at the first
cutoff before certifying the chosen small representative. -/
noncomputable def graphAtFirst (w : RawRequest.Setup) (N : Nat) (op : Operation) :
    ScopeCalculus.Proof RawSharedPath.theory (w.pathBook N) []
      (atNode (RawRememberPath.pt N 0) op) := by
  apply ScopeCalculus.Proof.impE (a := RawLiteralRestriction.atNode w N (0 : Fin (N+1)))
  apply Proof.impE (a := RawRecursionGraphs.atFirst w N op)
  apply Proof.impE (a := RawTerminalPull.atNode w N (obtainGraph op) (Γ := []) 0)
  apply Proof.kernel
  apply ScopeCollection.logicOver
  intro M classes η pulling graphs slicing
  let s := RawRequest.Setup.names N
  let Q := s.model M η.freeVal
  have pt := RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η
  have smallGraph := (RawRecursionGraphs.atCutSpec η _ _).mp graphs
  rw [pt] at smallGraph
  have slice := (PathSeparation.smallClass_spec Q 0).mp ((s.sentence_spec ..).mp slicing)
  have localized := ((obtainGraph op).spec _ _ _).mp ((Formula.satisfies_substituteFree ..).mp pulling)
  obtain ⟨C,cLaw⟩ := classOfFormula (RawAccessibleNames.guard (raw0 (F := []))) (classes _ (.classOf _)) Env.empty
  have readC (z : M.Carrier .raw) : PathSeparation.belongs M z C ↔ Accessible M z :=
    (cLaw z).trans (RawAccessibleNames.guard_spec ..)
  apply (atNode_spec η _ _).mpr
  intro a
  obtain ⟨g,hg,good⟩ := smallGraph a
  obtain ⟨b,_,atB⟩ := slice g hg C
  have filteredB : Filtered op a b := ⟨g,good,fun x => (atB x).trans (and_congr Iff.rfl (readC x))⟩
  obtain ⟨h,small,chosen⟩ := localized a ⟨b,(filtered_spec ..).mpr filteredB⟩
  exact ⟨h,pt ▸ small,(filtered_spec ..).mp chosen⟩

/-- The localized witness is accessible and satisfies exactly the
original Good predicate with its indices ranging over the eligible cut. -/
theorem cutGraph {M : Model} (classes : Theory.Models M RawSharedPath.theory)
    (pa : Theory.Models M ScopeArithmetic.PA) (members : Members M) (op : Operation)
    (a : (accessibleCut pa members classes).model.Carrier .num) (h : M.Carrier .raw)
    (graph : Filtered op a.val h) :
    Accessible M h ∧ Good (accessibleCut pa members classes).model op a h := by
  obtain ⟨g,good,law⟩ := graph
  refine ⟨RawAccessibleNames.introAccessible M h (fun p hp => ((law p).mp hp).2),?_,?_⟩
  · intro p hp
    obtain ⟨pg,ph⟩ := (law p).mp hp
    obtain ⟨i,ord⟩ := good.1 p pg
    have hi := ((orderedAccessible classes ord).mp ph).1
    refine ⟨⟨i,hi⟩,?_⟩
    cases op <;> exact ord
  · intro i
    obtain ⟨p,pg,ord⟩ := good.2 i.val
    have hv : Accessible M (name M (value M op a.val i.val)) := by
      cases op with
      | add => exact RawGuardedArithmetic.addClosed pa members classes a.property i.property
      | mul => exact RawGuardedArithmetic.mulClosed pa members classes a.property i.property
    refine ⟨p,(law p).mpr ⟨pg,(orderedAccessible classes ord).mpr ⟨i.property,hv⟩⟩,?_⟩
    cases op <;> exact ord

/-- Literal pairing at c is enough for local pairs in the smaller domain.
Both old arguments are accessible, so the new pair is too. -/
theorem guardedPairs {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    {c : M.Carrier .raw} (pairs : RawRecursionQuotient.SmallPairs M (fun x => CutoffReflection.below M x c)) :
    RawRecursionQuotient.SmallPairs M (fun x => Accessible M x ∧ CutoffReflection.below M x c) := by
  intro x hx y hy
  obtain ⟨p,small,pair⟩ := pairs x hx.2 y hy.2
  exact ⟨p,⟨(doubleAccessible classes pair).mpr ⟨hx.1,hy.1⟩,small⟩,pair⟩

/-- Literal numeral membership restricted to the initial numerical sort.
The smaller index obtained by inspecting a member remains in the cut. -/
theorem guardedMembers {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
    (members : Members M) (c : RawNumericalCutAbsoluteness.InitialCut M) : Members c.model := by
  intro x n
  change CutoffReflection.mem M x (name M n.val) ↔ _
  constructor
  · intro h
    obtain ⟨i,same,lt⟩ := (members _ _).mp h
    let k : Subtype c.carrier := ⟨i,c.downward lt n.property⟩
    exact ⟨k,same,(RawNumericalCutAbsoluteness.less_iff pa c k n).mpr lt⟩
  · rintro ⟨k,same,lt⟩
    exact (members x n.val).mpr ⟨k.val,same,(RawNumericalCutAbsoluteness.less_iff pa c k n).mp lt⟩

end LaverWA0.RawGuardedBinary

/-! Read both binary graph calculations back at the shared first cutoff.
The semantic calculation can work solely on accessible literal-small
names. A possibly different representative of its output is recovered
before the result is read as a scoped arithmetic axiom. -/
namespace LaverWA0.RawGuardedBinaryInputs
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawAccessibleNames (Accessible Eqv Mem)
open RawRecursionGraphs (Operation value)
open RawGuardedArithmetic (Members name)
open RawBisimulation (Codes read)
open CutoffReflection (Eval cut point)
open SetArithmetic (three)
open RawEventualStage (relation)

abbrev Literal (M : Model) (c x : M.Carrier .raw) := Accessible M x ∧ CutoffReflection.below M x c

def symbol : Operation → HF.Formula 3
  | .add => ArithmeticPath.canonical.add
  | .mul => ArithmeticPath.canonical.mul

def law : Operation → Sentence language
  | .add => RawGuardedNumeralLaws.onNumberInputs (ArithmeticPath.lawSentence (ArithmeticPath.Law.add (s := ArithmeticPath.canonical)))
  | .mul => RawGuardedNumeralLaws.onNumberInputs (ArithmeticPath.lawSentence (ArithmeticPath.Law.mul (s := ArithmeticPath.canonical)))

def Calibrates (M : Model) (c : M.Carrier .raw) := ∀ op i j v,
  Accessible M (name M i) → Accessible M (name M j) → Literal M c v →
  (Eval (Eqv M) (Mem M) (Literal M c) (symbol op) (three (name M i) (name M j) v) ↔
    Eqv M v (name M (value M op i j)))

structure Inputs (M : Model) (c : M.Carrier .raw) : Prop where
  codes : Codes (CutoffReflection.mem M) (read M relation)
  members : Members M
  numFit : ∀ n, CutoffReflection.below M (name M n) c
  down : ∀ x a, CutoffReflection.below M a c → CutoffReflection.mem M x a → CutoffReflection.below M x c
  pairs : RawRecursionQuotient.SmallPairs M (fun x => CutoffReflection.below M x c)
  graphs : ∀ op a, ∃ h, CutoffReflection.below M h c ∧ RawGuardedBinary.Filtered op a h

theorem law_spec (M : Model) (op : Operation) :
    (law op).TrueIn M ↔ ∀ i, cut M 0 (name M i) → ∀ j, cut M 0 (name M j) → ∀ z, cut M 0 z →
      (Eval (CutoffReflection.eqv M) (CutoffReflection.mem M) (cut M 0) (symbol op) (three (name M i) (name M j) z) ↔
        CutoffReflection.eqv M z (name M (value M op i j))) := by
  cases op <;>
    simp only [law,ArithmeticPath.lawSentence,ArithmeticPath.binaryLaw,
      RawGuardedNumeralLaws.onNumberInputs] <;>
    apply forall_congr' <;> intro i <;> apply imp_congr_right <;> intro _ <;>
    apply forall_congr' <;> intro j <;> apply imp_congr_right <;> intro _ <;>
    apply forall_congr' <;> intro z <;> apply imp_congr_right <;> intro _ <;> apply iff_congr _ Iff.rfl
  all_goals
    exact ArithmeticPath.law_three _ _ _ _
      ((((Env.empty (M := M)).pushBound (sort := Kind.num) i).pushBound (sort := Kind.num) j).pushBound (sort := Kind.raw) z)

private abbrev represented (M : Model) (c : M.Carrier .raw) (x : M.Carrier .raw) :=
  Accessible M x ∧ RawCutTransitivity.representedCut (CutoffReflection.mem M) (read M relation)
    (fun y => CutoffReflection.below M y c) x

theorem representedLaw {M : Model} (classes : Theory.Models M RawSharedPath.theory) {c}
    (codes : Codes (CutoffReflection.mem M) (read M relation)) (literal : Calibrates M c)
    (op i j z) (hi : Accessible M (name M i)) (hj : Accessible M (name M j)) (hz : represented M c z) :
    Eval (Eqv M) (Mem M) (represented M c) (symbol op) (three (name M i) (name M j) z) ↔
      Eqv M z (name M (value M op i j)) := by
  obtain ⟨az,v,small,zv⟩ := hz
  let e := RawBisimulation.equal_equivalence codes
  have atV := (RawAccessibleNames.invariant classes codes zv).mp az
  let args (w : M.Carrier .raw) := three (name M i) (name M j) w
  have same (k : Fin 3) : Eqv M (args v k) (args z k) :=
    Fin.cases (e.refl _) (fun l => Fin.cases (e.refl _) (fun _ => e.symm zv) l) k
  have readback := RawGuardedFoundation.pure (D := fun x => CutoffReflection.below M x c)
    codes (fun {x y} xy => RawAccessibleNames.invariant classes codes xy) (symbol op) (args v) (args z) same
  have swap : (fun x => CutoffReflection.below M x c ∧ Accessible M x) = Literal M c :=
    funext fun _ => propext and_comm
  rw [swap] at readback
  exact readback.symm.trans ((literal op i j v hi hj ⟨atV,small⟩).trans
    ⟨fun same => e.trans zv same,fun same => e.trans (e.symm zv) same⟩)

abbrev At := RawGuardedNumeralLaws.At

noncomputable def withInputs (w : Setup) (N : Nat)
    (finish : ∀ (M : Model), Theory.Models M RawSharedPath.theory → ∀ η : Env M [] (splitScope [.raw,.raw] (N+1)),
      let Q := (Setup.names N).model M η.freeVal
      let W := RawHereditaryTranslation.model Q
      Inputs M (point Q 0) → ArithmeticPath.cutDomain.TrueIn W →
      RawEventualCalibration.zero.TrueIn W → RawGuardedNumeralLaws.successor.TrueIn W → Calibrates M (point Q 0)) :
    At w N (law .add) × At w N (law .mul) := by
  let s := Setup.names N
  let result (op) := s.formula (RawHereditaryTranslation.formula (law op))
  have both : Proof RawSharedPath.theory (w.pathBook N) [] ((result .add).conj (result .mul)) := by
    apply Proof.impE (a := RawNaturalEquivalence.atFirst w N)
    apply Proof.impE (a := RawGuardedArithmetic.zeroAt w N)
    apply Proof.impE (a := RawGuardedNumeralLaws.successorAt w N)
    apply Proof.impE (a := RawGuardedBinary.graphAtFirst w N .add)
    apply Proof.impE (a := RawGuardedBinary.graphAtFirst w N .mul)
    apply Proof.impE (a := RawLiteralDownward.atNode w N 0)
    apply Proof.impE (a := RawMarkedPairing.atFirst (T := RawSharedPath.theory) w N)
    apply Proof.impE (a := w.numeralInside N)
    apply Proof.impE (a := RawEventualStage.numeralProof)
    apply RawRelationCodes.withCodesOver
    intro M classes η codes nums inside smallPairs downward mulGraph addGraph suc emp dom
    let Q := s.model M η.freeVal
    let W := RawHereditaryTranslation.model Q
    let c := point Q 0
    let first := ScopePath.node (.fvar (.there .here) : Raw [.raw,.raw]) N (0 : Fin (N+2))
    have oldPt := RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η
    have pairs : RawRecursionQuotient.SmallPairs M (fun x => CutoffReflection.below M x c) := by
      have got := (Formula.satisfies_substituteFree ..).mp smallPairs
      change ∀ x, CutoffReflection.below M x (first.eval η) → ∀ y, CutoffReflection.below M y (first.eval η) → ∃ p,
        CutoffReflection.below M p (first.eval η) ∧ RawRecursionGraphs.Double M x y p at got
      rw [oldPt] at got
      exact got
    have decode (p : Sentence language) : (s.formula (RawHereditaryTranslation.formula p)).satisfies η ↔ p.TrueIn W :=
      (s.sentence_spec ..).trans (RawHereditaryTranslation.sentence_spec ..)
    have all := finish M classes η {
      codes := codes
      members := (RawEventualStage.numeralSpec η).mp nums
      numFit := (s.sentence_spec η _).mp inside
      down := (s.sentence_spec η _).mp downward
      pairs := pairs
      graphs := by
        intro op
        cases op with
        | add => exact (RawGuardedBinary.atNode_spec η _ _).mp addGraph
        | mul => exact (RawGuardedBinary.atNode_spec η _ _).mp mulGraph }
      ((decode _).mp dom) ((decode _).mp emp) ((decode _).mp suc)
    have he : CutoffReflection.eqv W = Eqv M := RawFiniteSetOperations.eqRead s η
    have hm : CutoffReflection.mem W = Mem M := RawFiniteSetOperations.memRead s η
    have hc : cut W 0 = represented M c := by
      funext x
      apply propext
      apply (RawHereditaryTranslation.cut_spec Q 0 x).trans
      exact and_congr Iff.rfl (exists_congr (fun y => and_congr Iff.rfl (congrFun (congrFun he x) y).to_iff))
    have holds (op) : (result op).satisfies η := by
      apply (decode _).mpr
      apply (law_spec W op).mpr
      intro i hi j hj z hz
      rw [hc,hm,he] at *
      exact representedLaw classes codes all op i j z hi.1 hj.1 hz
    exact ⟨holds .add,holds .mul⟩
  exact ⟨.andL both,.andR both⟩

end LaverWA0.RawGuardedBinaryInputs

/-! The recursion-graph argument uses literal smallness on accessible
names and a restricted number sort. Its quotient has the same pure set
truth as the represented first cutoff for all equivalent assignments. -/
namespace LaverWA0.RawGuardedBinaryQuotient
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
open CutoffReflection (cut mem eqv point Eval)
open RawNumericalCutAbsoluteness (InitialCut accessibleCut)
open RawNumericalCutLanguage (literalModel)
open RawAccessibleNames (Eqv Mem Accessible)
open RawGuardedArithmetic (name Members)
open RawEventualStage (relation)
open RawCutNumericalLaws (zeroLaw)

def located (U : Model) (c : U.Carrier .raw) : Model :=
  { RawBisimulation.model U relation with funcInterp := fun f a => match f, a with
    | .cutoff _, .nil => c
    | f, a => U.funcInterp f a }

abbrev here {F M} (I : InitialCut M) (s : RawRequest.PathNames F) (η : Env M [] F) :=
  located (literalModel I) (point (s.model M η.freeVal) 0)
abbrev represented {F M} (s : RawRequest.PathNames F) (η : Env M [] F) :=
  RawHereditaryTranslation.model (s.model M η.freeVal)

theorem localEq {M F} (I : InitialCut M) (s : RawRequest.PathNames F) (η : Env M [] F) :
    eqv (here I s η) = Eqv M := by
  change RawBisimulation.Equal (mem M) (RawBisimulation.read (literalModel I) relation) = _
  rw [RawNumericalCutLanguage.readSame]; rfl

theorem localMem {M F} (I : InitialCut M) (s : RawRequest.PathNames F) (η : Env M [] F) :
    mem (here I s η) = Mem M := by
  change RawBisimulation.Contains (mem M) (RawBisimulation.read (literalModel I) relation) = _
  rw [RawNumericalCutLanguage.readSame]; rfl

theorem representedEq {M F} (s : RawRequest.PathNames F) (η : Env M [] F) :
    eqv (represented s η) = Eqv M := RawFiniteSetOperations.eqRead s η

theorem representedMem {M F} (s : RawRequest.PathNames F) (η : Env M [] F) :
    mem (represented s η) = Mem M := RawFiniteSetOperations.memRead s η

private abbrev Codes (M : Model) := RawBisimulation.Codes (mem M) (RawBisimulation.read M relation)

theorem representedCut {M F} (s : RawRequest.PathNames F) (η : Env M [] F) :
    cut (represented s η) 0 = fun x => Accessible M x ∧ ∃ y, cut (s.model M η.freeVal) 0 y ∧ Eqv M x y := by
  funext x; apply propext
  exact (RawHereditaryTranslation.cut_spec _ _ _).trans (by
    apply and_congr Iff.rfl
    apply exists_congr; intro y
    exact and_congr Iff.rfl ((congrFun (congrFun (representedEq s η) x) y).to_iff))

theorem enter {M F} (I : InitialCut M) (s : RawRequest.PathNames F) (η : Env M [] F) (codes : Codes M)
    {a : M.Carrier .raw} (h : cut (here I s η) 0 a) : cut (represented s η) 0 a := by
  rw [representedCut]
  exact ⟨h.1,a,h.2,(RawBisimulation.equal_equivalence codes).refl a⟩

/-- Transport all bound set quantifiers between the two first-cut
models. Free parameters may be represented by different, bisimilar names. -/
theorem pure {M F T n} (cls : Theory.Models M (ScopeCalculus.WithComprehension T)) (codes : Codes M)
    (I : InitialCut M) (s : RawRequest.PathNames F) (η : Env M [] F)
    (p : HF.Formula n) (ρ σ : Fin n → M.Carrier .raw) (same : ∀ k, Eqv M (ρ k) (σ k)) :
    Eval (eqv (here I s η)) (mem (here I s η)) (cut (here I s η) 0) p ρ ↔
      Eval (eqv (represented s η)) (mem (represented s η)) (cut (represented s η) 0) p σ := by
  rw [localEq,localMem,representedEq,representedMem,representedCut]
  have cutLit : cut (here I s η) 0 = fun x => cut (s.model M η.freeVal) 0 x ∧ Accessible M x :=
    funext fun _ => propext and_comm
  rw [cutLit]
  exact RawGuardedFoundation.pure codes (fun xy => RawAccessibleNames.invariant cls codes xy) p ρ σ same

private abbrev domainLaw := ArithmeticPath.lawSentence (ArithmeticPath.Law.domain (s := ArithmeticPath.canonical))
private abbrev stepLaw := ArithmeticPath.lawSentence (ArithmeticPath.Law.succ (s := ArithmeticPath.canonical))

private theorem stepReading {V : Type} (E m : V → V → Prop) (D : V → Prop) (x a : V) :
    Eval E m D ArithmeticPath.canonical.succ (SetArithmetic.two x a) ↔
      ∀ z, D z → (m z a ↔ m z x ∨ E z x) := by
  apply forall_congr'; intro z
  apply imp_congr_right; intro _
  change ¬ ((m z a → (¬m z x → E z x)) → ¬ ((¬m z x → E z x) → m z a)) ↔ _
  tauto

/-- The ambient domain axiom returns the guard for the actual numerical
witness. Its index is therefore an element of the smaller number sort.
The zero and successor predicates pass through the same pure comparison. -/
theorem unary {M F} (cls : Theory.Models M RawSharedPath.theory) (pa : Theory.Models M ScopeArithmetic.PA)
    (members : Members M) (codes : Codes M) (s : RawRequest.PathNames F) (η : Env M [] F)
    (rawFit : ∀ n, cut (s.model M η.freeVal) 0 (name M n))
    (domain : ArithmeticPath.cutDomain.TrueIn (represented s η))
    (zero : zeroLaw.TrueIn (represented s η))
    (step : RawGuardedNumeralLaws.successor.TrueIn (represented s η)) :
    let U := here (accessibleCut pa members cls) s η
    domainLaw.TrueIn U ∧ zeroLaw.TrueIn U ∧ stepLaw.TrueIn U := by
  let I := accessibleCut pa members cls
  let L := here I s η
  let W := represented s η
  have e := RawBisimulation.equal_equivalence codes
  have eqRead : eqv L = eqv W := (localEq I s η).trans (representedEq s η).symm
  have fit (i : L.Carrier .num) : cut L 0 (name L i) := ⟨i.property,rawFit i.val⟩
  constructor
  · apply (ArithmeticPath.domainAt_spec L).mpr
    intro x hx
    have comp := pure cls codes I s η ArithmeticPath.canonical.domain (fun _ => x) (fun _ => x) (fun _ => e.refl x)
    apply comp.trans
    apply ((ArithmeticPath.cutDomain_spec W).mp domain x (enter I s η codes hx)).trans
    rw [eqRead]
    exact ⟨fun ⟨i,hi,same⟩ => ⟨⟨i,hi.1⟩,same⟩,fun ⟨i,same⟩ => ⟨i.val,enter I s η codes (fit i),same⟩⟩
  constructor
  · apply (ArithmeticPath.zero_spec L).mpr
    intro x hx
    have comp := pure cls codes I s η ArithmeticPath.canonical.zero (fun _ => x) (fun _ => x) (fun _ => e.refl x)
    apply comp.trans
    have z := (ArithmeticPath.zero_spec W).mp zero x (enter I s η codes hx)
    rw [eqRead]
    exact z
  · apply (ArithmeticPath.successor_spec L).mpr
    intro i x hx
    have comp := pure cls codes I s η ArithmeticPath.canonical.succ (SetArithmetic.two (name L i) x)
      (SetArithmetic.two (name L i) x) (fun k => e.refl _)
    apply (stepReading _ _ _ _ _).symm.trans
    apply comp.trans
    apply (stepReading _ _ _ _ _).trans
    rw [eqRead]
    exact (RawGuardedNumeralLaws.successor_spec W).mp step i.val (enter I s η codes (fit i)) x (enter I s η codes hx)

end LaverWA0.RawGuardedBinaryQuotient

/-! Compute the set-theoretic sum and product in the quotient of the
literal hereditary cut, then read them at the represented cut of the
actual shared path. -/
namespace LaverWA0.RawGuardedBinaryCalibration
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (cut point eqv mem Eval)
open RawAccessibleNames (Eqv Mem)
open RawGuardedArithmetic (name)
open RawNumericalCutAbsoluteness (accessibleCut)
open RawNumericalCutLanguage (literalModel)
open RawEventualStage (relation)

set_option maxHeartbeats 1500000 in
noncomputable def atFirst (w : RawRequest.Setup) (N : Nat) :
    RawHereditaryCutStage.At w N RawCutNumericalLaws.addition ×
    RawHereditaryCutStage.At w N RawCutNumericalLaws.multiplication := by
  apply RawGuardedBinaryInputs.withInputs
  intro M classes η
  dsimp only
  intro fields domain zero succ
  let s := RawRequest.Setup.names N
  let c := point (s.model M η.freeVal) 0
  have pa : Theory.Models M ScopeArithmetic.PA := fun a ha => classes a (ScopeArithmetic.numberLeaf ha)
  let I := accessibleCut pa fields.members classes
  let U := literalModel I
  let V := RawGuardedBinaryQuotient.located U c
  have read : RawBisimulation.read U relation = RawBisimulation.read M relation := RawNumericalCutLanguage.readSame M I
  have codes : RawRecursionQuotient.Rules U relation := by
    change RawBisimulation.Codes (mem M) (RawBisimulation.read U relation)
    rw [read]; exact fields.codes
  let laws : HereditaryUnion.NameLaws V := ⟨RawBisimulation.equal_equivalence codes,RawBisimulation.contains_congr codes⟩
  have fit (i : U.Carrier .num) : cut V 0 (name U i) := ⟨i.property,fields.numFit i.val⟩
  have inj (i j : U.Carrier .num) (same : RawBisimulation.Equal (mem U) (RawBisimulation.read U relation)
      (name U i) (name U j)) : i = j := by
    rw [read] at same
    exact Subtype.ext (RawGuardedArithmetic.numeralReflects pa fields.members classes fields.codes i.property same)
  have pairs : RawRecursionQuotient.SmallPairs U (RawRecursionArithmetic.D (M := U) c) :=
    RawGuardedBinary.guardedPairs classes fields.pairs
  have graphs (op : RawRecursionGraphs.Operation) (a : U.Carrier .num) :
      ∃ g, CutoffReflection.below U g c ∧ RawRecursionGraphs.Good U op a g := by
    obtain ⟨g,hg,filtered⟩ := fields.graphs op a.val
    obtain ⟨guard,good⟩ := RawGuardedBinary.cutGraph classes pa fields.members op a g filtered
    exact ⟨g,⟨guard,hg⟩,good⟩
  have members : RawGuardedArithmetic.Members U := RawGuardedBinary.guardedMembers pa fields.members I
  have all := RawGuardedBinaryQuotient.unary classes pa fields.members fields.codes s η fields.numFit domain zero succ
  have initial := ArithmeticPath.unaryQuotient (M := V) laws fit all.1 all.2.1 all.2.2
  have binary := RawRecursionArithmetic.calibrated (M := U) (r := relation) codes
    (RawNumericalCutLanguage.models pa fields.members classes) inj
    (RawNumericalCutLanguage.induction pa fields.members classes (Env.empty (M := U))) c pairs fit graphs members
    initial.1 initial.2.1 initial.2.2
  have checked := ArithmeticPath.binaryOfQuotient (M := V) laws fit binary
  have he : eqv V = Eqv M := by change RawBisimulation.Equal (mem M) (RawBisimulation.read U relation) = _; rw [read]; rfl
  have hm : mem V = Mem M := by change RawBisimulation.Contains (mem M) (RawBisimulation.read U relation) = _; rw [read]; rfl
  intro op i j v hi hj hv
  let a : U.Carrier .num := ⟨i,hi⟩
  let b : U.Carrier .num := ⟨j,hj⟩
  have dv : cut V 0 v := hv
  cases op with
  | add =>
    have step : Eval (eqv V) (mem V) (cut V 0) ArithmeticPath.canonical.add
        (SetArithmetic.three (name V a) (name V b) v) ↔ eqv V v (name V (V.funcInterp .add (.cons a (.cons b .nil)))) :=
      (ArithmeticPath.law_three _ _ _ _ _).symm.trans (checked.1 a b v dv)
    rw [he,hm] at step
    exact step
  | mul =>
    have step : Eval (eqv V) (mem V) (cut V 0) ArithmeticPath.canonical.mul
        (SetArithmetic.three (name V a) (name V b) v) ↔ eqv V v (name V (V.funcInterp .mul (.cons a (.cons b .nil)))) :=
      (ArithmeticPath.law_three _ _ _ _ _).symm.trans (checked.2 a b v dv)
    rw [he,hm] at step
    exact step

end LaverWA0.RawGuardedBinaryCalibration
