import WA0Beeper.Compiler.Commands

/-! Substitution preserves the rank and arithmetic test of a delayed
formula. The test uses the pulled back numerical assignment. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)
open NumericalEndpoint (standardModel)
open private LaverWA0.ScopeArithmetic.substArith from WA0Beeper.Compiler.Calculus
open private LaverWA0.MoveLive.testNumber from WA0Beeper.Compiler.Types

variable {B C F G : Ctx} {m : Nat} {i : Kind}
    {β : Tuple m C} {σ : Tuple m G} {β' : Tuple m B} {σ' : Tuple m F}

theorem formulaRank_subst (p : Formula language B F) (ρ : Substitution language B F C G) :
    formulaRank (p.substitute ρ) = formulaRank p := by
  cases ρ with
  | id => rfl
  | map b f =>
    change formulaRank (p.substituteMapped b f) = _
    induction p generalizing C G <;>
      simp_all only [Formula.substituteMapped,formulaRank]
    case rel r _ => cases r <;> rfl

theorem arithmetic_subst (p : Formula language B F) (ρ : Substitution language B F C G) :
    Arithmetic (p.substitute ρ) ↔ Arithmetic p := by
  cases ρ with
  | id => exact Iff.rfl
  | map b f => exact LaverWA0.ScopeArithmetic.substArith p b f

theorem arithmetic_rename (p : Formula language B F) (ρ : Renaming language B F C G) :
    Arithmetic (p.rename ρ) ↔ Arithmetic p := by
  cases ρ with
  | id => exact Iff.rfl
  | map b f =>
    change Arithmetic (p.renameMapped b f) ↔ _
    induction p generalizing C G with
    | truth | falsum | rel | equal => exact Iff.rfl
    | neg _ ih => exact ih _ _
    | imp _ _ ih jh | iff _ _ ih jh | conj _ _ ih jh | disj _ _ ih jh =>
      exact and_congr (ih _ _) (jh _ _)
    | forallE _ _ ih | existsE _ _ ih => exact and_congr Iff.rfl (ih _ _)

/-- A substitution can put a numeral name into a raw slot. Its raw
projection need not agree with the auxiliary model's interpretation
of that name. Only the number slots enter an arithmetic test. -/
structure NumAgree (η θ : Env standardModel B F) : Prop where
  bound : ∀ j : Variable B .num, η.boundVal j = θ.boundVal j
  free : ∀ j : Variable F .num, η.freeVal j = θ.freeVal j

namespace NumAgree

variable {η θ : Env standardModel B F}

private theorem push (h : NumAgree η θ) (n : Nat) :
    NumAgree (@Env.pushBound language standardModel B F Kind.num η n)
      (@Env.pushBound language standardModel B F Kind.num θ n) where
  bound j := by cases j with | here => rfl | there k => exact h.bound k
  free := h.free

private def SameAt : (s : Kind) → standardModel.Carrier s → standardModel.Carrier s → Prop
  | .num, x, y => x = y
  | .raw, _, _ | .cls, _, _ => True

private theorem term (h : NumAgree η θ) {i : Kind} (t : FirstOrder.Term language B F i) :
    SameAt i (t.eval η) (t.eval θ) := by
  match t with
  | .bvar j => cases i with | num => exact h.bound j | raw | cls => trivial
  | .fvar j => cases i with | num => exact h.free j | raw | cls => trivial
  | .app CutoffCompactness.Func.zero .nil => rfl
  | .app CutoffCompactness.Func.succ (.cons x .nil) => exact congrArg (·+1) (term h x)
  | .app CutoffCompactness.Func.add (.cons x (.cons y .nil)) =>
    exact congrArg₂ Nat.add (term h x) (term h y)
  | .app CutoffCompactness.Func.mul (.cons x (.cons y .nil)) =>
    exact congrArg₂ Nat.mul (term h x) (term h y)
  | .app CutoffCompactness.Func.numeralName (.cons _ .nil)
  | .app (CutoffCompactness.Func.cutoff _) .nil | .app CutoffCompactness.Func.graph .nil => trivial
termination_by t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem satisfies (h : NumAgree η θ) {p : Formula language B F} (ar : Arithmetic p) :
    p.satisfies η ↔ p.satisfies θ := by
  induction p with
  | truth | falsum => rfl
  | rel => exact ar.elim
  | @equal B F s x y =>
    cases (show s = Kind.num from ar)
    change x.eval η = y.eval η ↔ x.eval θ = y.eval θ
    rw [show x.eval η = x.eval θ from h.term x,show y.eval η = y.eval θ from h.term y]
  | neg _ ih => exact not_congr (ih h ar)
  | conj _ _ ih jh => exact and_congr (ih h ar.1) (jh h ar.2)
  | disj _ _ ih jh => exact or_congr (ih h ar.1) (jh h ar.2)
  | imp _ _ ih jh => exact imp_congr (ih h ar.1) (jh h ar.2)
  | iff _ _ ih jh => exact iff_congr (ih h ar.1) (jh h ar.2)
  | forallE _ _ ih =>
    obtain ⟨rfl,child⟩ := ar
    exact forall_congr' fun n => ih (h.push n) child
  | existsE _ _ ih =>
    obtain ⟨rfl,child⟩ := ar
    exact exists_congr fun n => ih (h.push n) child

end NumAgree

theorem numAgree_pullback (ρ : Substitution language B F C G)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    NumAgree ((numericalEnv β σ).pullback ρ) (numericalEnv β' σ') := by
  have same (t : FirstOrder.Term language B F .num) :
      t.eval ((numericalEnv β σ).pullback ρ) = t.eval (numericalEnv β' σ') := by
    apply MoveEntryOwner.Value.number.inj (m := m)
    rw [← FirstOrder.Term.eval_substitute,← number_eval,← number_eval,
      FirstOrder.Term.eval_substitute,eq]
  exact ⟨fun j => same (.bvar j),fun j => same (.fvar j)⟩

theorem verdict_subst (p : Formula language B F) (ρ : Substitution language B F C G)
    (eq : NumAgree ((numericalEnv β σ).pullback ρ) (numericalEnv β' σ')) :
    verdict (.suspended (p.substitute ρ) β σ) = verdict (.suspended p β' σ') := by
  by_cases ar : Arithmetic p
  · simp only [verdict,LaverWA0.MoveLive.testNumber,if_pos ((arithmetic_subst p ρ).mpr ar),if_pos ar,
      Formula.satisfies_substitute,eq.satisfies ar]
  · simp only [verdict,LaverWA0.MoveLive.testNumber,if_neg (mt (arithmetic_subst p ρ).mp ar),if_neg ar]

theorem verdict_all_subst (p : Formula language (i::B) F) (ρ : Substitution language B F C G)
    (eq : NumAgree ((numericalEnv β σ).pullback ρ) (numericalEnv β' σ')) :
    verdict (.all i (p.substitute (ρ.liftBound i)) β σ) = verdict (.all i p β' σ') := by
  have h := verdict_subst (.forallE i p) ρ eq
  cases ρ <;> exact h

theorem verdict_someValue_subst (p : Formula language (i::B) F) (ρ : Substitution language B F C G)
    (eq : NumAgree ((numericalEnv β σ).pullback ρ) (numericalEnv β' σ')) :
    verdict (.someValue i (p.substitute (ρ.liftBound i)) β σ) = verdict (.someValue i p β' σ') := by
  have h := verdict_subst (.existsE i p) ρ eq
  cases ρ <;> exact h

end LaverWA0.MoveLive

/-! Substitution preserves the values of all live slots, including
the closed defaults used for auxiliary constants. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Tuple env rename)
open private LaverWA0.MoveLive.slot from WA0Beeper.Compiler.Types

variable {m : Nat} {B C F G : Ctx} {i : language.SortSymbol}

def Clear (ρ : Substitution language B F C G) : Prop :=
  match ρ with
  | .id => True
  | .map b f =>
    (∀ {s} (j : Variable B s), valueTerm (b j) = true) ∧
    (∀ {s} (j : Variable F s), valueTerm (f j) = true)

private theorem number_clear :
    {s : Kind} → (t : FirstOrder.Term language B F s) → s = Kind.num → transparentTerm t = true
  | _, .bvar _, _ | _, .fvar _, _ | _, .app CutoffCompactness.Func.zero .nil, _ => rfl
  | _, .app CutoffCompactness.Func.succ (.cons u .nil), _ => by
    simp [transparentTerm,transparentArgs,number_clear u rfl]
  | _, .app CutoffCompactness.Func.add (.cons u (.cons v .nil)), _
  | _, .app CutoffCompactness.Func.mul (.cons u (.cons v .nil)), _ => by
    simp [transparentTerm,transparentArgs,number_clear u rfl,number_clear v rfl]
  | _, .app CutoffCompactness.Func.graph _, h
  | _, .app CutoffCompactness.Func.numeralName _, h
  | _, .app (CutoffCompactness.Func.cutoff _) _, h => by contradiction
termination_by _ t _ => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem valueTerm_all (t : FirstOrder.Term language B F i) : valueTerm t = true := by
  match t with
  | .bvar _ | .fvar _ | .app CutoffCompactness.Func.graph _ |
    .app (CutoffCompactness.Func.cutoff _) _ => rfl
  | .app CutoffCompactness.Func.numeralName (.cons u .nil) =>
    simp [valueTerm,transparentTerm,transparentArgs,number_clear u rfl]
  | .app CutoffCompactness.Func.zero _ | .app CutoffCompactness.Func.succ _ |
    .app CutoffCompactness.Func.add _ | .app CutoffCompactness.Func.mul _ =>
    exact number_clear _ rfl

theorem clear_all (ρ : Substitution language B F C G) : Clear ρ := by
  cases ρ with
  | id => trivial
  | map b f => exact ⟨fun _ => valueTerm_all _,fun _ => valueTerm_all _⟩

theorem Clear.lift {ρ : Substitution language B F C G} (_h : Clear ρ) (i : Kind) :
    Clear (ρ.liftBound i) := clear_all _

theorem Clear.term {ρ : Substitution language B F C G} (_h : Clear ρ)
    (t : FirstOrder.Term language B F i) :
    valueTerm (t.substitute ρ) = valueTerm t := (valueTerm_all _).trans (valueTerm_all _).symm

variable {β : Tuple m C} {σ : Tuple m G} {β' : Tuple m B} {σ' : Tuple m F}

theorem slot_subst (t : FirstOrder.Term language B F i) (ρ : Substitution language B F C G)
    (_h : Clear ρ) (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    LaverWA0.MoveLive.slot β σ (t.substitute ρ) = LaverWA0.MoveLive.slot β' σ' t := by
  rw [slot_eval _ _ _ (valueTerm_all _),slot_eval _ _ _ (valueTerm_all _),
    FirstOrder.Term.eval_substitute,eq]

theorem data_pull (ρ : Substitution language B F C G) (h : Clear ρ)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') (A : BinaryFamily) (fs : List Nat) :
    (dataEnv ((env A m C).act fs β) ((env A m G).act fs σ)).pullback ρ =
      dataEnv ((env A m B).act fs β') ((env A m F).act fs σ') := by
  apply Env.ext
  · intro _ j
    refine Eq.trans ?_ (congrArg (fun e => rename A fs (e.boundVal j)) eq)
    cases ρ with
    | id => rfl
    | map b f => exact data_map A fs β σ (b j) (h.1 j)
  · intro _ j
    refine Eq.trans ?_ (congrArg (fun e => rename A fs (e.freeVal j)) eq)
    cases ρ with
    | id => rfl
    | map b f => exact data_map A fs β σ (f j) (h.2 j)

end LaverWA0.MoveLive

/-! Substitution is a conversion at every future invocation. In the
binder case the common argument is appended to the two transported
tuples. There is no preimage condition on that argument. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple)
open WA0Beeper.FiniteTable (BinaryFamily)
open private LaverWA0.MoveLive.binary from WA0Beeper.Compiler.Types

variable {B C F G : Ctx} {m : Nat} {i : Kind} {A : BinaryFamily}
    {β : Tuple m C} {σ : Tuple m G} {β' : Tuple m B} {σ' : Tuple m F}

theorem slots_subst {I : Ctx} (ts : Arguments language B F I) (ρ : Substitution language B F C G)
    (h : Clear ρ) (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    slots β σ (ts.substitute ρ) = slots β' σ' ts := by
  cases ts with
  | nil => cases ρ <;> rfl
  | cons t ts =>
    have ih := slots_subst ts ρ h eq
    have step := slot_subst t ρ h eq
    cases ρ <;> exact congrArg₂ List.cons (congrArg (Sigma.mk _) step) ih

theorem leaf_subst (p : Formula language B F) (ρ : Substitution language B F C G)
    (h : Clear ρ) (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    leaf (p.substitute ρ) β σ = leaf p β' σ' := by
  cases p with
  | equal t u =>
    have x := slot_subst t ρ h eq
    have y := slot_subst u ρ h eq
    cases ρ <;> exact congrArg some (congrArg₂ Leaf.equal x y)
  | rel r ts =>
    have k := slots_subst ts ρ h eq
    cases ρ <;> exact congrArg some (congrArg (Leaf.rel r) k)
  | _ => cases ρ <;> rfl

private theorem dormant (A : BinaryFamily) (p : Formula language B F)
    (ρ : Substitution language B F C G) (h : Clear ρ)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    Conv A (.suspended (p.substitute ρ) β σ) (.suspended p β' σ') :=
  .suspended (formulaRank_subst p ρ) (verdict_subst p ρ (numAgree_pullback ρ eq))
    (fun fs => leaf_subst p ρ h (data_pull ρ h eq A fs))

private theorem binary_conv {u v u' v' : Option (MoveEntryOwner.Obj m)} {S T : Ty m}
    (b : Bool) (e : u = u') (f : v = v') (h : Conv A S T) :
    Conv A (LaverWA0.MoveLive.binary b u v S) (LaverWA0.MoveLive.binary b u' v' T) := by
  subst u' v'
  cases u <;> cases v <;> first | exact h | exact .same

private theorem rel_conv (A : BinaryFamily) (r : Rel) (ts : Arguments language B F (language.relDomain r))
    (ρ : Substitution language B F C G) (h : Clear ρ)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    Conv A (read ((Formula.rel r ts).substitute ρ) β σ) (read (.rel r ts) β' σ') := by
  have rest := dormant A (.rel r ts) ρ h eq
  cases r with
  | belongs =>
    match ts with
    | .cons u (.cons v .nil) =>
      have l := slot_subst u ρ h eq
      have k := slot_subst v ρ h eq
      have conv {a a' : Option (Value m .raw)} {b b' : Option (Value m .cls)}
          {S T : Ty m} (x : a = a') (y : b = b') (same : Conv A S T) :
          Conv A (classBinary a b S) (classBinary a' b' T) := by
        subst a' b'
        cases a <;> cases b <;> first | exact same | exact .same
      cases ρ <;> exact conv l k rest
  | member | below =>
    match ts with
    | .cons u (.cons v .nil) =>
      have l := slot_subst u ρ h eq
      have k := slot_subst v ρ h eq
      cases ρ <;> first | exact binary_conv true l k rest | exact binary_conv false l k rest
  | _ => cases ρ <;> exact rest

private theorem pull_at (ρ : Substitution language B F C G)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') (y : Value m i) :
    (dataEnv (cons y β) σ).pullback (ρ.liftBound i) = dataEnv (cons y β') σ' := by
  have added {B F : Ctx} (b : Tuple m B) (f : Tuple m F) :
      dataEnv (cons y b) f = (dataEnv b f).pushBound (sort := i) (show (dataModel m).Carrier i from y) := by
    apply Env.ext
    · intro _ j; cases j <;> rfl
    · intro _ j; rfl
  rw [added,added,Env.pullback_liftBound,eq]

theorem read_subst (A : BinaryFamily) (p : Formula language B F)
    (ρ : Substitution language B F C G) (h : Clear ρ)
    (eq : (dataEnv β σ).pullback ρ = dataEnv β' σ') :
    Conv A (read (p.substitute ρ) β σ) (read p β' σ') := by
  induction p generalizing C G with
  | truth => cases ρ <;> exact dormant A .truth _ h eq
  | falsum => cases ρ <;> exact dormant A .falsum _ h eq
  | equal t u => cases ρ <;> exact dormant A (.equal t u) _ h eq
  | rel r ts => exact rel_conv A r ts ρ h eq
  | neg _ ih =>
    have v := ih ρ h eq
    cases ρ <;> exact Conv.kont v
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    have l := ih ρ h eq
    have k := jh ρ h eq
    cases ρ <;> first
      | exact Conv.pair l k
      | exact Conv.arr l k
      | exact Conv.either l k
      | exact Conv.pair (.arr l k) (.arr k l)
  | forallE i p ih | existsE i p ih =>
    have body (fs : List Nat) (y : Value m i) :=
      ih (ρ.liftBound i) (h.lift i) (pull_at ρ (data_pull ρ h eq A fs) y)
    have rank := formulaRank_subst p (ρ.liftBound i)
    have ar := numAgree_pullback ρ eq
    have va := verdict_all_subst p ρ ar
    have ve := verdict_someValue_subst p ρ ar
    cases ρ <;> first | exact Conv.all rank va body | exact Conv.someValue rank ve body

end LaverWA0.MoveLive

/-! The four slot changes used by the scoped rules. They preserve the
whole type of a binder, including its instances at later calls. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple)
open WA0Beeper.FiniteTable (BinaryFamily)

variable {B F : Ctx} {m : Nat} {i : Kind}

theorem read_lift (A : BinaryFamily) (p : Formula language B F) (β : Tuple m B)
    (σ : Tuple m F) (x : Value m i) :
    Conv A (read (p.weakenFree i) β (cons x σ)) (read p β σ) := by
  have e : p.weakenFree i = p.substitute (.map VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken i))) :=
    (@Formula.substituteMapped_of_renaming language B F (i::F) (fun j => .there j) p).symm
  rw [e]
  apply read_subst
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact Env.ext (fun _ => rfl) (fun _ => rfl)

theorem read_abstract (A : BinaryFamily) (p : Formula language B (i::F))
    (β : Tuple m B) (σ : Tuple m F) (x : Value m i) :
    Conv A (read p.abstractFreeTop (cons x β) σ) (read p β (cons x σ)) := by
  apply read_subst A p .abstractFreeTop
  · exact ⟨fun _ => rfl,fun j => by cases j <;> rfl⟩
  · exact Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)

theorem read_instance (A : BinaryFamily) (p : Formula language B (i::F))
    (β : Tuple m B) (σ : Tuple m F) (t : FirstOrder.Term language B F i)
    (ok : valueTerm t = true) :
    Conv A (read (p.instantiateFreeTop t) β σ)
      (read p β (cons (t.eval (dataEnv β σ)) σ)) := by
  apply read_subst A p (.instantiateFreeTop t)
  · exact ⟨fun _ => rfl,fun j => by cases j with | here => exact ok | there => rfl⟩
  · exact Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)

theorem read_plug (A : BinaryFamily) (D : Desc F) (σ : Tuple m F) (t : Raw F)
    (ok : valueTerm t = true) :
    Conv A (read (applyAt D t) (empty m) σ)
      (payload D σ (t.eval (dataEnv (empty m) σ))) := by
  apply read_subst A D (.instantiateTop t)
  · exact ⟨fun j => by cases j with | here => exact ok | there => rfl,fun _ => rfl⟩
  · exact Env.ext (fun j => by cases j <;> rfl) (fun _ => rfl)

end LaverWA0.MoveLive

/-! Compilation of the scoped quantifier rules. Lifting a book must
preserve its facts when a fresh live variable is supplied. Hypothesis
cells keep their exact contents throughout the change of variables. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value)
open MoveEntryReserve (idle)
open MoveFundedCutRows (budget)
open MovePullFunding (Base)

variable {F : Ctx} {M : Meaning} {i : Kind} {K : Book F} {Γ : Assumptions F}
  {p : Form (i::F)} {q : Form F} {m V : Nat}

local notation "tab" => WA0Beeper.tables

def Lift (M : Meaning) : Prop :=
  ∀ {F : Ctx} {i : Kind} {K : Book F} {m V : Nat} {x : Tuple m F} {s : Base m V}
    (y : Value m i), (space m F).live x s → Live s y →
    (M.context K m V).holds x s →
    (M.context (liftBook i K) m V).holds (cons y x) s ∧
      ∀ fs, (M.context K m V).permit x fs → (M.context (liftBook i K) m V).permit (cons y x) fs

def base (m : Nat) (F : Ctx) : Sub (space m F) (space m []) :=
  ⟨fun _ => empty m, (fun _ _ => by funext s j; cases j),fun {_ _ _} _ {_} j => nomatch j⟩

def ident (m : Nat) (F : Ctx) : Sub (space m F) (space m F) :=
  ⟨id,fun _ _ => rfl,fun h => h⟩

def arg (m : Nat) (u : Expr F i) (ok : valueTerm u = true) :
    Sub (space m F) (valueSpace tab m i) where
  run x := u.eval (dataEnv (empty m) x)
  commute fs x := by
    have h := data_map tab fs (empty m) x u ok
    have same : Eq (α := Tuple m []) ((space m []).act fs (empty m)) (empty m) := by
      funext _ j; cases j
    refine Eq.trans ?_ h
    exact congrArg (fun b : Tuple m [] => u.eval (dataEnv b ((space m F).act fs x))) same.symm
  live h := data_live (β := empty m) u ok (fun j => nomatch j) h

theorem extendLive {x : Tuple m F} {s : Base m V} {y : Value m i}
    (old : (space m F).live x s) (fresh : Live s y) :
    (space m (i::F)).live (cons y x) s := by
  intro j a
  cases a with
  | here => exact fresh
  | there k => exact old k

theorem liftFrame {E : Evidence m V} {s : Base m V} {vs : List Cell}
    (keep : Keeps tab E) (x : Tuple m F) (y : Value m i)
    (old : Frame E s (types (X := space m F) x (stack m Γ)) vs) :
    Frame E s (types (X := space m (i::F)) (cons y x) (stack m (liftHyps i Γ))) vs := by
  induction Γ generalizing vs with
  | nil => exact old
  | cons a tail ih =>
    obtain ⟨v,rest,rfl,value,frame⟩ := old.uncons
    exact .cons (keep.convert value (read_lift tab a (empty m) x y).symm) (ih frame)

theorem universalIn (lift : Lift M) (h : Open M (liftBook i K) (liftHyps i Γ) p) :
    Open M K Γ (p.forallFreeTop i) := by
  obtain ⟨r,L,d,producer⟩ := h
  refine ⟨max r (formulaRank p.abstractFreeTop + 2),budget idle L,
    .alloc (.shuffle [0] 2 d) (List.range (Γ.length + 1)) (.call 1 [0]),?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply allI (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := M.context K m V) (by omega)
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  change Frame E s (types (X := (space m F).prod (valueSpace tab m i)) (x,y)
    ((stack m Γ).map fun z => z.reindex (.fst _ _))) rest at old
  erw [types_reindex (stack m Γ) (.fst (space m F) (valueSpace tab m i)) (x,y)] at old
  obtain ⟨book,pay⟩ := lift (K := K) (x := x) y live good ctx
  exact producer m V (by omega) (cons y x) s E (k::rest) keep
    (extendLive (s := s) (x := x) live good) (money.change pay) book
    (.cons (keep.convert caller (.kont (read_abstract tab p (empty m) x y)))
      (liftFrame (Γ := Γ) keep x y old))

theorem universalOut (h : Open M K Γ (p.forallFreeTop i))
    (u : Expr F i) (ok : valueTerm u = true) : Open M K Γ (p.instantiateFreeTop u) := by
  obtain ⟨r,L,d,producer⟩ := h
  refine ⟨max r (formulaRank p.abstractFreeTop + 3),budget L idle,
    .alloc (.call 0 [1]) (List.range (Γ.length + 1)) (skip d),?_⟩
  intro m V wide
  let S := Family.instanceAt i p.abstractFreeTop (base m F) (ident m F) (arg m u ok)
  have out := allE (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := M.context K m V) (by omega) (arg m u ok)
    ((producer m V (by omega)).weaken S.kont)
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  intro x s E vs keep live money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  have a := keep.convert caller (.kont (read_instance tab p (empty m) x u ok))
  have b := keep.convert a (.kont (read_abstract tab p (empty m) x ((arg m u ok).run x)).symm)
  exact out x s E (k::rest) keep live money ctx (.cons b old)

theorem witnessIn (u : Expr F i) (ok : valueTerm u = true)
    (h : Open M K Γ (p.instantiateFreeTop u)) : Open M K Γ (p.existsFreeTop i) := by
  obtain ⟨r,L,d,producer⟩ := h
  refine ⟨max r (formulaRank p.abstractFreeTop + 1),budget L idle,
    .alloc (.wrap (.call 1 [0])) (List.range (Γ.length + 1)) (skip d),?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply existsI (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := M.context K m V) (by omega) (arg m u ok)
  apply Build.weaken
  intro x s E vs keep live money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  have a := keep.convert caller (.kont (read_abstract tab p (empty m) x ((arg m u ok).run x)))
  have b := keep.convert a (.kont (read_instance tab p (empty m) x u ok).symm)
  exact producer m V (by omega) x s E (k::rest) keep live money ctx (.cons b old)

theorem witnessOut (lift : Lift M) (h : Open M K Γ (p.existsFreeTop i))
    (child : Open M (liftBook i K) (p :: liftHyps i Γ) (q.weakenFree i)) :
    Open M K Γ q := by
  obtain ⟨r,L,d,producer⟩ := h
  obtain ⟨t,R,e,body⟩ := child
  refine ⟨max (max r t) (max (sortRank i) (formulaRank p.abstractFreeTop) + 1),budget L R,
    .alloc (.openWitness (.shuffle [1,0] 2 e)) (List.range (Γ.length + 1)) (skip d),?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply existsE (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := M.context K m V) (T := atForm m q) (by omega)
    ((producer m V (by omega)).weaken _)
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money ctx frame
  obtain ⟨k,tail,rfl,caller,both⟩ := frame.uncons
  obtain ⟨v,rest,rfl,value,old⟩ := both.uncons
  change Frame E s (types (X := (space m F).prod (valueSpace tab m i)) (x,y)
    ((stack m Γ).map fun z => z.reindex (.fst _ _))) rest at old
  erw [types_reindex (stack m Γ) (.fst (space m F) (valueSpace tab m i)) (x,y)] at old
  obtain ⟨book,pay⟩ := lift (K := K) (x := x) y live good ctx
  exact body m V (by omega) (cons y x) s E (k::v::rest) keep
    (extendLive (s := s) (x := x) live good) (money.change pay) book
    (.cons (keep.convert caller (.kont (read_lift tab q (empty m) x y).symm))
      (.cons (keep.convert value (read_abstract tab p (empty m) x y))
        (liftFrame (Γ := Γ) keep x y old)))

end LaverWA0.MoveLive.Source
