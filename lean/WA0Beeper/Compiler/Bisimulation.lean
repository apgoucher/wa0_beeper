import WA0Beeper.Compiler.Calibration
import WA0Beeper.Compiler.Calculus

/-! Discharging a finite path proof inside the scope of its own graph and
cutoffs.  Rebinding the constants preserves the numerical reduct, including
the interpretation of the primitive numerical-name function. -/
namespace LaverWA0.RawRequest

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

structure PathNames (F : Ctx) where
  graph : Variable F Kind.cls
  point : Nat → Variable F Kind.raw

namespace PathNames
variable {F : Ctx} (s : PathNames F)

/-- Replace the hypothetical path constants by local eigenvariables. -/
def term {B : Ctx} {t : Kind} : FirstOrder.Term language B [] t → FirstOrder.Term language B F t
  | .bvar i => .bvar i
  | .fvar i => nomatch i
  | .app CutoffCompactness.Func.zero .nil => .app (σ := language) .zero .nil
  | .app CutoffCompactness.Func.succ (.cons a .nil) => .app (σ := language) .succ (.cons (term a) .nil)
  | .app CutoffCompactness.Func.add (.cons a (.cons b .nil)) => .app (σ := language) .add (.cons (term a) (.cons (term b) .nil))
  | .app CutoffCompactness.Func.mul (.cons a (.cons b .nil)) => .app (σ := language) .mul (.cons (term a) (.cons (term b) .nil))
  | .app CutoffCompactness.Func.numeralName (.cons a .nil) => .app (σ := language) .numeralName (.cons (term a) .nil)
  | .app CutoffCompactness.Func.graph .nil => .fvar s.graph
  | .app (CutoffCompactness.Func.cutoff n) .nil => .fvar (s.point n)
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

def args {B : Ctx} {ts : List Kind} : Arguments language B [] ts → Arguments language B F ts
  | .nil => .nil
  | .cons a as => .cons (s.term a) (args as)

def formula {B : Ctx} : Formula language B [] → Formula language B F
  | .falsum => .falsum
  | .truth => .truth
  | .rel r as => .rel r (s.args as)
  | .equal a b => .equal (s.term a) (s.term b)
  | .neg a => .neg (formula a)
  | .imp a b => .imp (formula a) (formula b)
  | .conj a b => .conj (formula a) (formula b)
  | .disj a b => .disj (formula a) (formula b)
  | .iff a b => .iff (formula a) (formula b)
  | .forallE t p => .forallE t (formula p)
  | .existsE t p => .existsE t (formula p)

def model (M : Model) (ρ : Assignment M F) : Model where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp
    | .graph, .nil => ρ s.graph
    | .cutoff i, .nil => ρ (s.point i)
    | .numeralName, a => M.funcInterp .numeralName a
    | .zero, a => M.funcInterp .zero a
    | .succ, a => M.funcInterp .succ a
    | .add, a => M.funcInterp .add a
    | .mul, a => M.funcInterp .mul a
  relInterp := M.relInterp

private def env {M : Model} {B : Ctx} (η : Env M B F) :
    Env (s.model M η.freeVal) B [] := ⟨η.boundVal,fun i => nomatch i⟩

private theorem term_eval {M : Model} {B : Ctx} (η : Env M B F) {t : Kind}
    (a : FirstOrder.Term language B [] t) : (s.term a).eval η = a.eval (s.env η) := by
  match a with
  | .bvar _ | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil | .app (CutoffCompactness.Func.cutoff _) .nil => rw [term]; rfl
  | .fvar i => exact nomatch i
  | .app CutoffCompactness.Func.succ (.cons a .nil) | .app CutoffCompactness.Func.numeralName (.cons a .nil) =>
    rw [term]; simp only [FirstOrder.Term.eval,Arguments.eval,term_eval η a]; rfl
  | .app CutoffCompactness.Func.add (.cons a (.cons b .nil)) | .app CutoffCompactness.Func.mul (.cons a (.cons b .nil)) =>
    rw [term]; simp only [FirstOrder.Term.eval,Arguments.eval,term_eval η a,term_eval η b]; rfl
termination_by a.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private theorem args_eval {M : Model} {B : Ctx} (η : Env M B F) {ts}
    (as : Arguments language B [] ts) : (s.args as).eval η = as.eval (s.env η) := by
  match as with
  | .nil => rfl
  | .cons a rest => simp only [args,Arguments.eval,s.term_eval η a,args_eval η rest]; rfl

theorem formula_spec {M : Model} {B : Ctx} (η : Env M B F) (a : Formula language B []) :
    (s.formula a).satisfies η ↔ a.satisfies (s.env η) := by
  match a with
  | .falsum | .truth => rw [formula]; rfl
  | .rel r as => simp only [formula,Formula.satisfies,s.args_eval η as]; rfl
  | .equal a b => simp only [formula,Formula.satisfies,s.term_eval]; rfl
  | .neg a => rw [formula]; exact not_congr (formula_spec η a)
  | .imp a b => rw [formula]; exact imp_congr (formula_spec η a) (formula_spec η b)
  | .conj a b => rw [formula]; exact and_congr (formula_spec η a) (formula_spec η b)
  | .disj a b => rw [formula]; exact or_congr (formula_spec η a) (formula_spec η b)
  | .iff a b => rw [formula]; exact iff_congr (formula_spec η a) (formula_spec η b)
  | .forallE t a => rw [formula]; exact forall_congr' (fun x => formula_spec (η.pushBound x) a)
  | .existsE t a => rw [formula]; exact exists_congr (fun x => formula_spec (η.pushBound x) a)

theorem sentence_spec {M : Model} (η : Env M [] F) (a : Sentence language) :
    (s.formula a).satisfies η ↔ a.TrueIn (s.model M η.freeVal) := by
  have he : s.env η = Env.empty := Env.ext (fun i => nomatch i) (fun i => nomatch i)
  simpa only [Formula.TrueIn,he] using s.formula_spec η a

/-- Interpret a list of leaves in the single assignment to all path symbols. -/
def premises (L : List (Sentence language)) : Form F :=
  L.foldr (fun a rest => (s.formula a).conj rest) .truth

theorem premises_spec {M : Model} (η : Env M [] F) (L : List (Sentence language)) :
    (s.premises L).satisfies η ↔ Theory.Models (s.model M η.freeVal) (FiniteProofSupport.listed L) := by
  induction L with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => trivial⟩
  | cons a as ih =>
    change ((s.formula a).satisfies η ∧ (s.premises as).satisfies η) ↔ _
    rw [s.sentence_spec,ih]
    exact ⟨fun h t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h.1) (h.2 t),
      fun h => ⟨h a (.head _),fun t ht => h t (.tail _ ht)⟩⟩

open NumericalEndpoint (translate reduct)

/-- Replaying the finite Hilbert derivation is a logical implication
independent of which scope rules proved the individual premises. -/
noncomputable def dischargeImp {T} (L : List (Sentence language)) (e : Sentence Item1SchemaChallenge.sig)
    (d : HilbertDerivation (FiniteProofSupport.listed L) [] (translate e))
    (q : Form F) (target : ∀ (M : Model) (η : Env M [] F), (translate e).TrueIn M → q.satisfies η) :
    HilbertDerivation T F ((s.premises L).imp q) := by
  apply ScopeCollection.logic
  intro M η h
  have hm := (s.premises_spec η L).mp h
  have h' := (NumericalEndpoint.sentence_spec e _).mp (d.sound hm Env.empty)
  have same : reduct (s.model M η.freeVal) = reduct M := by
    unfold reduct
    congr 1
    · funext f x
      match f, x with
      | .zero, .nil | .succ, .cons _ .nil | .mul, .cons _ (.cons _ .nil)
        | .add, .cons _ (.cons _ .nil) => rfl
    · funext f x
      match f, x with
      | (), .cons _ (.cons _ .nil) => rfl
  rw [same] at h'
  exact target M η ((NumericalEndpoint.sentence_spec e M).mpr h')

end PathNames

private abbrev top {F : Ctx} : Raw (.raw::F) := .fvar .here

/-- Descriptors and collection registrations can be chosen by the
translator after inspecting the finite support and before later witnesses. -/
structure Setup where
  anchor : Raw []
  lower : Desc []
  upper : Desc [.raw]
  lowerRelations : List (BinaryDesc [])
  upperRelations : List (BinaryDesc [.raw])

namespace Setup
variable (w : Setup)

def firstBook : Book [.raw] :=
  Record.outer top :: declare [] w.anchor w.lower w.lowerRelations

def secondBook : Book [.raw,.raw] :=
  Record.outer top :: declare w.firstBook top w.upper w.upperRelations

private abbrev terminal : Raw [.raw,.raw] := .fvar (.there .here)

def pathBook (n : Nat) := splitBook w.secondBook terminal n

/-- The finite path ends at the original lower declaration. Constants
beyond this prefix can be read at its terminal node in the auxiliary
model. No part of the proof concerns an infinite sequence of raw names. -/
def names (n : Nat) : PathNames (splitScope [.raw,.raw] (n+1)) where
  graph := graphRef _ _
  point i := if h : i < n+1 then cutRef _ _ ⟨i,h⟩ else oldRef _ (.there .here)

private abbrev pathPoint (n i : Nat) : Raw (splitScope [Kind.raw,Kind.raw] (n+1)) :=
  .fvar ((names n).point i)

private theorem point_node (n : Nat) (i : Fin (n+2)) :
    pathPoint n i = ScopePath.node terminal n i := by
  by_cases h : i.val < n+1 <;> simp only [pathPoint,names,ScopePath.node,h,dif_pos]
  rfl

/-- The two conjuncts of a path-link leaf are entries of the one split
book. The last link has the original s as its target. -/
def linkProof {T} (n : Nat) (i : Fin (n+1)) {Γ : Assumptions (splitScope [Kind.raw,Kind.raw] (n+1))} :
    Proof T (w.pathBook n) Γ ((names n).formula (link i)) := by
  have graph := ScopePath.recorded w.secondBook terminal n i
  have small : Record.small (ScopePath.node terminal n i.castSucc)
      (ScopePath.node terminal n i.succ) ∈ w.pathBook n := by
    simp only [pathBook,splitBook,List.mem_cons,List.mem_append,List.mem_ofFn]
    simp only [ScopePath.node, Fin.val_castSucc, Fin.val_succ, dif_pos i.isLt]
    tauto
  rw [← point_node,← point_node] at graph small
  let g : Cls (splitScope [Kind.raw,Kind.raw] (n+1)) := .fvar ((names n).graph)
  have out : Proof T (w.pathBook n) Γ ((below (pathPoint n i) (pathPoint n (i+1))).conj
      (edge g (pathPoint n i) (pathPoint n (i+1)))) := .andI (.small small) (.graph graph)
  simpa only [link,PathNames.formula,PathNames.args,PathNames.term,cutoff,CutoffCompactness.graph,
    below,edge,pathPoint,g] using out

/-- The first arithmetic calibration axiom in the hypothetical path language. -/
def firstNumeral : Sentence language := .forallE .num (.rel .below
  (.cons (.app (σ := language) .numeralName (.cons (.bvar .here) .nil))
    (.cons (.app (σ := language) (.cutoff 0) .nil) .nil)))

/-- The exact first arithmetic calibration leaf, including its quantifier
over nonstandard numerical inputs in a Henkin model. -/
noncomputable def numeralInside {T} (n : Nat) {Γ : Assumptions (splitScope [Kind.raw,Kind.raw] (n+1))} :
    Proof T (w.pathBook n) Γ ((names n).formula firstNumeral) := by
  have path : Record.pathCut (pathPoint n 0) ∈ w.pathBook n := by
    simp only [pathBook,splitBook,List.mem_cons,List.mem_append,List.mem_ofFn,pathPoint,names]
    simp only [Nat.zero_lt_succ,dif_pos]
    exact .inl (.inl (.inl (.inr (.inr ⟨0,rfl⟩))))
  let newest : Expr (.num :: splitScope [Kind.raw,Kind.raw] (n+1)) .num := .fvar .here
  let first := (pathPoint n 0).weakenFree Kind.num
  have active : ActiveCut (liftBook .num (w.pathBook n)) first :=
    .path (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.num)) path)
  have body : Proof T (liftBook .num (w.pathBook n)) (liftHyps .num Γ) (below (nu newest) first) :=
    .withNuSmall active newest (.small (.head _))
  have allNums := Proof.allI body
  apply Proof.impE (a := allNums)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η allTheNumbers
  simp only [firstNumeral,PathNames.formula,PathNames.args,PathNames.term,Formula.satisfies]
  intro x
  have h := (Formula.satisfies_forallFreeTop η _).mp allTheNumbers x
  change M.relInterp .below (.cons (M.funcInterp .numeralName (.cons x .nil))
    (.cons ((pathPoint n 0).weakenFree Kind.num |>.eval (η.pushFree x)) .nil)) at h
  rw [Term.eval_weakenFree] at h
  exact h

def goal (n : Nat) (p : Sentence language) : Form (splitScope [.raw,.raw] (n+1)) :=
  ((p.weakenFree Kind.raw).weakenFree Kind.raw).renameFree (oldRef _)

theorem goal_spec (n) (p : Sentence language) (M : Model)
    (η : Env M [] (splitScope [.raw,.raw] (n+1))) : p.TrueIn M → (goal n p).satisfies η := by
  intro h
  unfold goal Formula.renameFree Formula.weakenFree
  apply (Formula.satisfies_rename η _ _).mpr
  apply (Formula.satisfies_rename _ _ _).mpr
  apply (Formula.satisfies_rename _ _ _).mpr
  have same : ∀ e : Env M [] [], e = Env.empty :=
    fun _ => Env.ext (fun i => nomatch i) (fun i => nomatch i)
  simpa only [same, Formula.TrueIn] using h

end Setup

end LaverWA0.RawRequest

/-! An extensional reading of both atoms of the hereditary set language.
A code represents a binary relation on raw names. Four closure conditions
on these codes suffice even in a Henkin model. -/
namespace LaverWA0.RawBisimulation

variable {V C : Type}
abbrev Bin (V : Type) := V → V → Prop

def Matches (m R : Bin V) (x y : V) :=
  (∀ u, m u x → ∃ v, m v y ∧ R u v) ∧ (∀ v, m v y → ∃ u, m u x ∧ R u v)

def Bisim (m R : Bin V) := ∀ x y, R x y → Matches m R x y

def Equal (m : Bin V) (read : C → Bin V) (x y : V) :=
  ∃ c, Bisim m (read c) ∧ read c x y

def Contains (m : Bin V) (read : C → Bin V) (x a : V) :=
  ∃ u, m u a ∧ Equal m read x u

def Represents (read : C → Bin V) (R : Bin V) := ∃ c, ∀ x y, read c x y ↔ R x y

/-- Only the last closure uses the impredicative predicate Equal. -/
structure Codes (m : Bin V) (read : C → Bin V) : Prop where
  diag : Represents read (· = ·)
  flip (c : C) : Represents read (fun x y => read c y x)
  comp (c d : C) : Represents read (fun x z => ∃ y, read c x y ∧ read d y z)
  extend (a b : V) : Represents read (fun x y => Equal m read x y ∨ x = a ∧ y = b)

private theorem matches_mono {m P Q : Bin V} {x y : V} (h : Matches m P x y)
    (inc : ∀ a b, P a b → Q a b) : Matches m Q x y := by
  constructor
  · intro u hu
    obtain ⟨v,hv,hp⟩ := h.1 u hu
    exact ⟨v,hv,inc _ _ hp⟩
  · intro v hv
    obtain ⟨u,hu,hp⟩ := h.2 v hv
    exact ⟨u,hu,inc _ _ hp⟩

private theorem witnessed {m : Bin V} {read : C → Bin V} {P : Bin V} {x y : V}
    (codes : Represents read P) (ok : Bisim m P) (hit : P x y) : Equal m read x y := by
  obtain ⟨c,h⟩ := codes
  exact ⟨c,fun u v uv => matches_mono (ok u v ((h u v).mp uv)) (fun i j => (h i j).mpr),
    (h x y).mpr hit⟩

theorem equal_equivalence {m : Bin V} {read : C → Bin V} (c : Codes m read) :
    Equivalence (Equal m read) := by
  constructor
  · intro x
    apply witnessed c.diag _ (rfl : x = x)
    rintro u v rfl
    exact ⟨fun z h => ⟨z,h,rfl⟩,fun z h => ⟨z,h,rfl⟩⟩
  · rintro x y ⟨i,ok,h⟩
    apply witnessed (c.flip i) _ h
    intro u v uv
    exact ⟨(ok v u uv).2,(ok v u uv).1⟩
  · rintro x y z ⟨i,fi,xy⟩ ⟨j,fj,yz⟩
    apply witnessed (c.comp i j) _ ⟨y,xy,yz⟩
    rintro a d ⟨b,ab,bd⟩
    constructor
    · intro u hu
      obtain ⟨v,hv,uv⟩ := (fi _ _ ab).1 _ hu
      obtain ⟨w,hw,vw⟩ := (fj _ _ bd).1 _ hv
      exact ⟨w,hw,v,uv,vw⟩
    · intro w hw
      obtain ⟨v,hv,vw⟩ := (fj _ _ bd).2 _ hw
      obtain ⟨u,hu,uv⟩ := (fi _ _ ab).2 _ hv
      exact ⟨u,hu,v,uv,vw⟩

theorem equal_matches {m : Bin V} {read : C → Bin V} : Bisim m (Equal m read) := by
  rintro x y ⟨c,ok,hit⟩
  exact matches_mono (ok _ _ hit) fun a b h => ⟨c,ok,h⟩

theorem equal_of_matches {m : Bin V} {read : C → Bin V} (c : Codes m read)
    {x y : V} (h : Matches m (Equal m read) x y) : Equal m read x y := by
  apply witnessed (c.extend x y) _ (Or.inr ⟨rfl,rfl⟩)
  rintro a b (eqv | ⟨rfl,rfl⟩)
  · exact matches_mono (equal_matches _ _ eqv) (fun _ _ => Or.inl)
  · exact matches_mono h (fun _ _ => Or.inl)

theorem contains_congr {m : Bin V} {read : C → Bin V} (c : Codes m read)
    {x x' a a' : V} (xx : Equal m read x x') (aa : Equal m read a a') :
    Contains m read x a ↔ Contains m read x' a' := by
  have eqv := equal_equivalence c
  have mt := equal_matches _ _ aa
  constructor
  · rintro ⟨u,hu,xu⟩
    obtain ⟨v,hv,uv⟩ := mt.1 _ hu
    exact ⟨v,hv,eqv.trans (eqv.symm xx) (eqv.trans xu uv)⟩
  · rintro ⟨v,hv,xv⟩
    obtain ⟨u,hu,uv⟩ := mt.2 _ hv
    exact ⟨u,hu,eqv.trans xx (eqv.trans xv (eqv.symm uv))⟩

/-- Extensionality holds inside any cutoff closed downwards under actual
raw membership. No global extensionality of raw names is needed. -/
theorem at_cut {m : Bin V} {read : C → Bin V} (c : Codes m read)
    (D : V → Prop) (down : ∀ {x a}, D a → m x a → D x) :
    PureZFCore.Law (Equal m read) (Contains m read) D .extensionality := by
  intro x hx y hy same
  have e := equal_equivalence c
  apply equal_of_matches c
  constructor
  · intro u hu
    exact (same u (down hx hu)).mp ⟨u,hu,e.refl u⟩
  · intro v hv
    obtain ⟨u,hu,vu⟩ := (same v (down hy hv)).mpr ⟨v,hv,e.refl v⟩
    exact ⟨u,hu,e.symm vu⟩

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

abbrev Pattern := Formula language [.raw,.raw] []
abbrev PairTest := Formula language [.raw,.raw,.cls] []
private abbrev RTerm (B : Ctx) := FirstOrder.Term language B [] .raw
private abbrev CTerm (B : Ctx) := FirstOrder.Term language B [] .cls
private abbrev Fml (B : Ctx) := Formula language B []
private abbrev top {B : Ctx} {s : Kind} : FirstOrder.Term language (s::B) [] s := .bvar .here
private abbrev wk {B : Ctx} {s : Kind} (t : Kind) (x : FirstOrder.Term language B [] s) := x.weakenBound t
private def rawMem {B} (x y : RTerm B) : Fml B := .rel .member (.cons x (.cons y .nil))

/-- In a pattern, the newest bound variable is the left operand. -/
def binary {B} (p : Pattern) (x y : RTerm B) : Fml B :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty))
    VariableSubstitution.empty)

def binaryValue (M : Model) (p : Pattern) (x y : CutoffReflection.Raw M) :=
  p.satisfies (((Env.empty (M := M)).pushBound (sort := Kind.raw) y).pushBound (sort := Kind.raw) x)

theorem binary_spec {M : Model} {B} (p : Pattern) (x y : RTerm B) (η : Env M B []) :
    (binary p x y).satisfies η ↔ binaryValue M p (x.eval η) (y.eval η) := by
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro _ i; cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there k => cases k
  · intro _ i; cases i

def incidence {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y
    (VariableSubstitution.cons c VariableSubstitution.empty))) VariableSubstitution.empty)

def read (M : Model) (p : PairTest) (c : M.Carrier .cls) (x y : CutoffReflection.Raw M) :=
  p.satisfies ((((Env.empty (M := M)).pushBound (sort := Kind.cls) c).pushBound
    (sort := Kind.raw) y).pushBound (sort := Kind.raw) x)

theorem incidence_spec {M : Model} {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) (η : Env M B []) :
    (incidence p c x y).satisfies η ↔ read M p (c.eval η) (x.eval η) (y.eval η) := by
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro _ i; cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with | here => rfl | there l => cases l
  · intro _ i; cases i

private def forward {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  .forallE .raw ((rawMem top (wk .raw x)).imp (.existsE .raw ((rawMem top (wk .raw (wk .raw y))).conj
    (incidence p (wk .raw (wk .raw c)) (wk .raw top) top))))
private def backward {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  .forallE .raw ((rawMem top (wk .raw y)).imp (.existsE .raw ((rawMem top (wk .raw (wk .raw x))).conj
    (incidence p (wk .raw (wk .raw c)) top (wk .raw top)))))
private def soundCode {B} (p : PairTest) (c : CTerm B) : Fml B :=
  .forallE .raw (.forallE .raw (
    let g := wk .raw (wk .raw c)
    let a : RTerm _ := wk .raw top
    (incidence p g a top).imp ((forward p g a top).conj (backward p g a top))))

private theorem soundCode_spec {M : Model} {B} (p : PairTest) (c : CTerm B) (η : Env M B []) :
    (soundCode p c).satisfies η ↔ Bisim (CutoffReflection.mem M) (read M p (c.eval η)) := by
  unfold Bisim
  apply forall_congr'; intro x
  apply forall_congr'; intro y
  change ((incidence p _ _ _).satisfies _ → (forward p _ _ _).satisfies _ ∧
    (backward p _ _ _).satisfies _) ↔ _
  simp only [incidence_spec, wk, Term.eval_weakenBound]
  change (read M p (c.eval η) x y → _) ↔ _
  apply imp_congr_right; intro _
  unfold forward backward Matches rawMem CutoffReflection.mem
  simp only [Formula.satisfies,incidence_spec,wk,Arguments.eval,Term.eval_weakenBound]
  rfl

/-- The class quantifier ranges over the ambient Henkin class sort. -/
def equalityPattern (p : PairTest) : Pattern :=
  .existsE .cls ((soundCode p top).conj (incidence p top (wk .cls top) (wk .cls (wk .raw top))))

theorem equalityPattern_spec (M : Model) (p : PairTest) (x y : CutoffReflection.Raw M) :
    binaryValue M (equalityPattern p) x y ↔ Equal (CutoffReflection.mem M) (read M p) x y := by
  unfold binaryValue equalityPattern Equal
  apply exists_congr; intro c
  change ((soundCode p _).satisfies _ ∧ (incidence p _ _ _).satisfies _) ↔ _
  rw [soundCode_spec,incidence_spec]; rfl

def membershipPattern (p : PairTest) : Pattern :=
  .existsE .raw ((rawMem top (wk .raw (wk .raw top))).conj
    (binary (equalityPattern p) (wk .raw top) top))

theorem membershipPattern_spec (M : Model) (p : PairTest) (x y : CutoffReflection.Raw M) :
    binaryValue M (membershipPattern p) x y ↔ Contains (CutoffReflection.mem M) (read M p) x y := by
  unfold binaryValue membershipPattern Contains
  apply exists_congr; intro u
  change (_ ∧ (binary (equalityPattern p) _ _).satisfies _) ↔ _
  rw [binary_spec,equalityPattern_spec]; rfl

/-- Interpret hereditary membership and equality together. All the raw
relations occurring inside the two interpreting formulas keep their old
meaning; the replacement is a single syntax traversal. -/
def hereditary (r : PairTest) {B : Ctx} : Fml B → Fml B
  | .rel .equivName (.cons x (.cons y .nil)) => binary (equalityPattern r) x y
  | .rel .member (.cons x (.cons y .nil)) => binary (membershipPattern r) x y
  | .rel .belongs as => .rel .belongs as
  | .rel .below as => .rel .below as
  | .rel .graphAt as => .rel .graphAt as
  | .equal x y => .equal x y
  | .falsum => .falsum
  | .truth => .truth
  | .neg p => .neg (hereditary r p)
  | .imp p q => .imp (hereditary r p) (hereditary r q)
  | .conj p q => .conj (hereditary r p) (hereditary r q)
  | .disj p q => .disj (hereditary r p) (hereditary r q)
  | .iff p q => .iff (hereditary r p) (hereditary r q)
  | .forallE t p => .forallE t (hereditary r p)
  | .existsE t p => .existsE t (hereditary r p)

def model (M : Model) (r : PairTest) : Model where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp := M.funcInterp
  relInterp
    | .member, .cons x (.cons a .nil) => Contains (CutoffReflection.mem M) (read M r) x a
    | .equivName, .cons x (.cons y .nil) => Equal (CutoffReflection.mem M) (read M r) x y
    | .belongs, a => M.relInterp .belongs a
    | .below, a => M.relInterp .below a
    | .graphAt, a => M.relInterp .graphAt a

private def sameEnv {M : Model} (r : PairTest) {B F : Ctx} (η : Env M B F) : Env (model M r) B F :=
  ⟨η.boundVal,η.freeVal⟩

private theorem termSame {M : Model} (r : PairTest) {B F : Ctx} (η : Env M B F) {s}
    (t : FirstOrder.Term language B F s) : t.eval (sameEnv r η) = t.eval η := by
  match t with
  | .bvar _ | .fvar _ | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil | .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.succ (.cons x .nil) =>
    exact congrArg (fun z => M.funcInterp .succ (.cons z .nil)) (termSame r η x)
  | .app CutoffCompactness.Func.numeralName (.cons x .nil) =>
    exact congrArg (fun z => M.funcInterp .numeralName (.cons z .nil)) (termSame r η x)
  | .app CutoffCompactness.Func.add (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun v w => M.funcInterp .add (.cons v (.cons w .nil))) (termSame r η x) (termSame r η y)
  | .app CutoffCompactness.Func.mul (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun v w => M.funcInterp .mul (.cons v (.cons w .nil))) (termSame r η x) (termSame r η y)
termination_by t.size
decreasing_by all_goals simp only [Term.size,Arguments.size]; omega

private theorem argsSame {M : Model} (r : PairTest) {B F : Ctx} (η : Env M B F) {S}
    (a : Arguments language B F S) : a.eval (sameEnv r η) = a.eval η := by
  match a with
  | .nil => rfl
  | .cons t rest => exact congrArg₂ Values.cons (termSame r η t) (argsSame r η rest)

theorem hereditary_spec {M : Model} (r : PairTest) {B} (φ : Fml B) (η : Env M B []) :
    (hereditary r φ).satisfies η ↔ φ.satisfies (sameEnv r η) := by
  match φ with
  | .falsum | .truth => rw [hereditary]; rfl
  | .rel .equivName (.cons x (.cons y .nil)) =>
    rw [hereditary,binary_spec,equalityPattern_spec]
    change _ ↔ Equal _ _ (x.eval (sameEnv r η)) (y.eval (sameEnv r η))
    rw [termSame,termSame]; rfl
  | .rel .member (.cons x (.cons y .nil)) =>
    rw [hereditary,binary_spec,membershipPattern_spec]
    change _ ↔ Contains _ _ (x.eval (sameEnv r η)) (y.eval (sameEnv r η))
    rw [termSame,termSame]; rfl
  | .rel .below as | .rel .graphAt as | .rel .belongs as =>
    rw [hereditary]; simp only [Formula.satisfies,argsSame]; rfl
  | .equal a b => rw [hereditary]; exact Iff.of_eq (congrArg₂ Eq (termSame r η a).symm (termSame r η b).symm)
  | .neg p => rw [hereditary]; exact not_congr (hereditary_spec r p η)
  | .imp p q => rw [hereditary]; exact imp_congr (hereditary_spec r p η) (hereditary_spec r q η)
  | .disj p q => rw [hereditary]; exact or_congr (hereditary_spec r p η) (hereditary_spec r q η)
  | .conj p q => rw [hereditary]; exact and_congr (hereditary_spec r p η) (hereditary_spec r q η)
  | .iff p q => rw [hereditary]; exact iff_congr (hereditary_spec r p η) (hereditary_spec r q η)
  | .forallE _ p => rw [hereditary]; exact forall_congr' fun x => hereditary_spec r p (η.pushBound x)
  | .existsE _ p => rw [hereditary]; exact exists_congr fun x => hereditary_spec r p (η.pushBound x)

theorem sentence_spec (M : Model) (r : PairTest) (φ : Sentence language) :
    (hereditary r φ).TrueIn M ↔ φ.TrueIn (model M r) :=
  hereditary_spec r φ Env.empty

private def lawOf {a} (_ : PathRequirements.BackgroundLaw a) := a

/-- These five *actual* leaves follow from the hereditary reading. -/
inductive Structural : Sentence language → Prop where
  | refl : Structural (lawOf .refl)
  | symm : Structural (lawOf .symm)
  | trans : Structural (lawOf .trans)
  | congr : Structural (lawOf .congr)
  | ext : Structural (HereditaryModel.atBase (PureZFCore.sentence .extensionality))

end LaverWA0.RawBisimulation

/-! A raw name can code an ordered pair even when two different names code the
same pair. It suffices that a code determines its two coordinates. Unary class
comprehension then codes every definable binary relation in a Henkin model. -/
namespace LaverWA0.RawRelationCodes

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation

abbrev Pairing := Formula language [.raw,.raw,.raw] []
private abbrev Fml (B : Ctx) := Formula language B []
private abbrev RT (B F : Ctx) := FirstOrder.Term language B F .raw
private abbrev top {s : Kind} {B : Ctx} : FirstOrder.Term language (s::B) [] s := .bvar .here
private abbrev wk {B : Ctx} {s : Kind} (t : Kind) (x : FirstOrder.Term language B [] s) := x.weakenBound t

/-- In this formula the three variables denote the first coordinate, second
coordinate and code, in that order. -/
def PairAt (M : Model) (p : Pairing) (x y z : M.Carrier .raw) :=
  p.satisfies ((((Env.empty (M := M)).pushBound (sort := Kind.raw) z).pushBound
    (sort := Kind.raw) y).pushBound (sort := Kind.raw) x)

private def place {B F} (p : Pairing) (x y z : RT B F) : Formula language B F :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y
    (VariableSubstitution.cons z VariableSubstitution.empty))) VariableSubstitution.empty)

private theorem place_spec {M B F} (p : Pairing) (x y z : RT B F) (η : Env M B F) :
    (place p x y z).satisfies η ↔ PairAt M p (x.eval η) (y.eval η) (z.eval η) := by
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro _ i; cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with | here => rfl | there l => cases l
  · intro _ i; cases i

def classPairs (p : Pairing) : PairTest :=
  .existsE .raw ((place p (wk .raw top) (wk .raw (wk .raw top)) top).conj
    (.rel .belongs (.cons top (.cons (wk .raw (wk .raw (wk .raw top))) .nil))))

theorem read_spec (M : Model) (p : Pairing) (c : M.Carrier .cls) (x y : M.Carrier .raw) :
    read M (classPairs p) c x y ↔
      ∃ z, PairAt M p x y z ∧ M.relInterp .belongs (.cons z (.cons c .nil)) := by
  apply exists_congr; intro z
  change ((place p _ _ _).satisfies _ ∧ _) ↔ _
  rw [place_spec]; rfl

structure PairLaws (M : Model) (p : Pairing) : Prop where
  total (x y : M.Carrier .raw) : ∃ z, PairAt M p x y z
  decode {x y x' y' z : M.Carrier .raw} :
    PairAt M p x y z → PairAt M p x' y' z → x = x' ∧ y = y'

private def unaryImage {F : Ctx} (p : Pairing) (φ : Fml (.raw::.raw::F)) : Form (.raw::F) :=
  let x : RT [.raw,.raw] (.raw::F) := .bvar .here
  let y : RT [.raw,.raw] (.raw::F) := .bvar (.there .here)
  .existsE .raw (.existsE .raw ((place p x y (.fvar .here)).conj
    (φ.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y
      (fun i => .fvar (.there i)))) VariableSubstitution.empty))))

private def asBound {M : Model} {F : Ctx} (η : Env M [] F) : Env M F [] :=
  ⟨η.freeVal,η.boundVal⟩

private def RelAt {M F} (φ : Fml (.raw::.raw::F)) (η : Env M [] F) (x y : M.Carrier .raw) :=
  φ.satisfies (((asBound η).pushBound (sort := Kind.raw) y).pushBound (sort := Kind.raw) x)

private theorem image_spec {M F} (p : Pairing) (φ : Fml (.raw::.raw::F))
    (η : Env M [] F) (z : M.Carrier .raw) :
    (unaryImage p φ).satisfies (η.pushFree z) ↔ ∃ y x, PairAt M p x y z ∧ RelAt φ η x y := by
  apply exists_congr; intro y
  apply exists_congr; intro x
  change ((place p _ _ _).satisfies _ ∧ _) ↔ _
  rw [place_spec]; apply and_congr_right; intro _
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun e => φ.satisfies e)
  apply Env.ext
  · intro _ i; cases i with
    | here => rfl
    | there j => cases j <;> rfl
  · intro _ i; cases i

/-- A single unary comprehension instance suffices for each binary formula,
including formulas quantifying over the Henkin class sort. -/
theorem represents_formula {M F} (p : Pairing) (law : PairLaws M p)
    (φ : Fml (.raw::.raw::F)) (η : Env M [] F)
    (schema : (comprehension (unaryImage p φ)).TrueIn M) :
    Represents (read M (classPairs p)) (RelAt φ η) := by
  obtain ⟨c,hc⟩ := classOfFormula _ schema η
  refine ⟨c, fun x y => ?_⟩
  rw [read_spec]
  constructor
  · rintro ⟨z,hz,member⟩
    obtain ⟨v,u,hp,h⟩ := (image_spec p φ η z).mp ((hc z).mp member)
    obtain ⟨rfl,rfl⟩ := law.decode hz hp
    exact h
  · intro h
    obtain ⟨z,hz⟩ := law.total x y
    exact ⟨z,hz,(hc z).mpr ((image_spec p φ η z).mpr ⟨y,x,hz,h⟩)⟩

private def diag : Fml [.raw,.raw] := .equal top (wk .raw top)
private def flip (r : PairTest) : Fml [.raw,.raw,.cls] := incidence r (wk .raw (wk .raw top)) (wk .raw top) top
private def compose (r : PairTest) : Fml [.raw,.raw,.cls,.cls] := .existsE .raw
  ((incidence r (wk .raw (wk .raw (wk .raw top))) (wk .raw top) top).conj
    (incidence r (wk .raw (wk .raw (wk .raw (wk .cls top)))) top (wk .raw (wk .raw top))))
private def extend (r : PairTest) : Fml [.raw,.raw,.raw,.raw] :=
  (binary (equalityPattern r) top (wk .raw top)).disj
    ((.equal top (wk .raw (wk .raw top)) : Fml _).conj (.equal (wk .raw top) (wk .raw (wk .raw (wk .raw top)))))

private def schema {F} (p : Pairing) (φ : Fml (.raw::.raw::F)) := comprehension (unaryImage p φ)
private def four {F : Ctx} (p : Pairing) : Form F :=
  let r := classPairs p
  (Formula.fromSentence (schema p diag)).conj
    ((Formula.fromSentence (schema p (flip r))).conj
      ((Formula.fromSentence (schema p (compose r))).conj (Formula.fromSentence (schema p (extend r)))))

private def fourProof {T F} (p : Pairing) {K : Book F} {Γ} : Judgment T K Γ (four p) :=
  .andI (.kernel (.theory_axiom (.classOf _))) (.andI (.kernel (.theory_axiom (.classOf _)))
    (.andI (.kernel (.theory_axiom (.classOf _))) (.kernel (.theory_axiom (.classOf _)))))

/-- The four bisimulation operations use the same class membership and the
same definable pairing. The primitive graph relation has no role here. -/
private theorem codes_of_four {M F} (p : Pairing) (law : PairLaws M p)
    (η : Env M [] F) (h : (four p).satisfies η) :
    Codes (CutoffReflection.mem M) (read M (classPairs p)) := by
  let r := classPairs p
  obtain ⟨dg,fl,cp,ex⟩ := h
  constructor
  · exact represents_formula p law diag Env.empty ((Formula.satisfies_fromSentence ..).mp dg)
  · intro c
    obtain ⟨d,hd⟩ := represents_formula p law (flip r) ((Env.empty (M := M)).pushFree (sort := Kind.cls) c)
      ((Formula.satisfies_fromSentence ..).mp fl)
    exact ⟨d,fun x y => (hd x y).trans (incidence_spec ..)⟩
  · intro c d
    obtain ⟨a,ha⟩ := represents_formula p law (compose r)
      (((Env.empty (M := M)).pushFree (sort := Kind.cls) d).pushFree (sort := Kind.cls) c)
      ((Formula.satisfies_fromSentence ..).mp cp)
    refine ⟨a, fun x z => (ha x z).trans ?_⟩
    apply exists_congr; intro y
    exact and_congr (incidence_spec ..) (incidence_spec ..)
  · intro a b
    obtain ⟨d,hd⟩ := represents_formula p law (extend r)
      (((Env.empty (M := M)).pushFree (sort := Kind.raw) b).pushFree (sort := Kind.raw) a)
      ((Formula.satisfies_fromSentence ..).mp ex)
    refine ⟨d,fun x y => (hd x y).trans (or_congr ?_ Iff.rfl)⟩
    exact (binary_spec ..).trans (equalityPattern_spec M r x y)

private def mem {B F} (x y : RT B F) : Formula language B F := .rel .member (.cons x (.cons y .nil))

private def pairMembers {F : Ctx} : Form (.raw::.raw::.raw::.raw::F) :=
  (member (.fvar .here) (.fvar (.there .here))).iff
    ((Formula.equal (.fvar .here) (.fvar (.there (.there .here))) : Form _).disj
      (.equal (.fvar .here) (.fvar (.there (.there (.there .here))))))

def unorderedIn (F : Ctx) : Form F :=
  ((((pairMembers.forallFreeTop Kind.raw).existsFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw)

abbrev unorderedPairs := unorderedIn []

/-- Registering the constant witness relation v=y at the declaration of c
makes the second coordinate small for the same c as the first. -/
noncomputable def scopedPairs {T F} {oldBook : Book F} {Γ} : Proof T oldBook Γ (unorderedIn F) := by
  let x : Raw (.raw::.raw::F) := .fvar .here
  let D : Desc (.raw::.raw::F) := (Formula.equal (.bvar .here) (.fvar .here)).disj
    (.equal (.bvar .here) (.fvar (.there .here)))
  let B : BinaryDesc (.raw::.raw::F) := .equal (.bvar .here) (.fvar (.there .here))
  apply Proof.allI
  apply Proof.allI
  apply Proof.outer x D [B]
  apply existsNewest
  apply Proof.allI
  let K := liftBook Kind.raw (.outer (.fvar .here) :: declare (liftBook .raw (liftBook .raw oldBook)) x D [B])
  let u : Raw (.raw::.raw::.raw::.raw::F) := .fvar .here
  let x' : Raw (.raw::.raw::.raw::.raw::F) := .fvar (.there (.there .here))
  let c : Raw (.raw::.raw::.raw::.raw::F) := .fvar (.there .here)
  let y' : Raw (.raw::.raw::.raw::.raw::F) := .fvar (.there (.there (.there .here)))
  let B' := (B.weakenFree Kind.raw).weakenFree Kind.raw
  let D' := (D.weakenFree Kind.raw).weakenFree Kind.raw
  have old : Record.outer c ∈ K := .head _
  have named : Record.declaration c D' ∈ K := .tail _ (.head _)
  have small : Record.small x' c ∈ K := .tail _ (.tail _ (.head _))
  have reg : Record.registered c B' ∈ K := .tail _ (.tail _ (.tail _ (.head _)))
  apply Proof.impE (a := Proof.descriptor named u)
  apply Proof.impE (a := Proof.collect old reg x')
  apply Proof.impE (a := Proof.small small)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η hx collect desc
  have existsY : (someWitness B' x').satisfies η :=
    (Formula.satisfies_existsFreeTop η _).mpr ⟨y'.eval η,rfl⟩
  obtain ⟨v,hv,eq⟩ := (Formula.satisfies_existsFreeTop η _).mp (collect ⟨hx,existsY⟩)
  change v = y'.eval η at eq
  change CutoffReflection.below M v (c.eval η) at hv
  change CutoffReflection.below M (x'.eval η) (c.eval η) at hx
  change CutoffReflection.mem M (u.eval η) (c.eval η) ↔
    CutoffReflection.below M (u.eval η) (c.eval η) ∧ (u.eval η = x'.eval η ∨ u.eval η = y'.eval η) at desc
  apply desc.trans
  exact ⟨And.right, fun h => ⟨h.elim (fun e => e ▸ hx) (fun e => e ▸ eq ▸ hv),h⟩⟩

theorem unordered_spec {M F} (η : Env M [] F) : (unorderedIn F).satisfies η ↔
    ∀ x y : M.Carrier .raw, ∃ c, ∀ u, CutoffReflection.mem M u c ↔ u = x ∨ u = y := by
  unfold unorderedIn
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro x
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro y
  apply (Formula.satisfies_existsFreeTop ..).trans
  apply exists_congr; intro c
  apply (Formula.satisfies_forallFreeTop ..).trans
  exact forall_congr' fun u => iff_congr Iff.rfl or_comm

/-- Decode the first coordinate as the unique member common to all members of
the code. The union of those members consists of the two coordinates. -/
def coordinates : Pairing :=
  let u : RT [.raw,.raw,.raw,.raw] [] := top
  let x := wk .raw (top (s := Kind.raw) (B := [Kind.raw,Kind.raw]))
  let y := wk .raw (wk .raw (top (s := Kind.raw) (B := [Kind.raw])))
  let z := wk .raw (wk .raw (wk .raw (top (s := Kind.raw) (B := []))))
  .forallE .raw ((.iff (.forallE .raw ((mem top (wk .raw z)).imp (mem (wk .raw u) top))) (.equal u x) : Fml _).conj
    (.iff (.existsE .raw ((mem top (wk .raw z)).conj (mem (wk .raw u) top))) ((.equal u x : Fml _).disj (.equal u y))))

private theorem coords_spec (M : Model) (x y z : M.Carrier .raw) : PairAt M coordinates x y z ↔
    ∀ u, ((∀ a, CutoffReflection.mem M a z → CutoffReflection.mem M u a) ↔ u = x) ∧
      ((∃ a, CutoffReflection.mem M a z ∧ CutoffReflection.mem M u a) ↔ u = x ∨ u = y) := Iff.rfl

theorem pairLaws_of_unordered {M : Model} (existsPair : unorderedPairs.TrueIn M) : PairLaws M coordinates := by
  have pairs := (unordered_spec Env.empty).mp existsPair
  constructor
  · intro x y
    obtain ⟨s,hs⟩ := pairs x x
    obtain ⟨t,ht⟩ := pairs x y
    obtain ⟨z,hz⟩ := pairs s t
    refine ⟨z,(coords_spec M x y z).mpr (fun u => ⟨?_,?_⟩)⟩
    · refine ⟨fun h => ((hs u).mp (h s ((hz s).mpr (Or.inl rfl)))).elim id id,?_⟩
      rintro rfl a ha
      rcases (hz a).mp ha with rfl | rfl
      · exact (hs _).mpr (.inl rfl)
      · exact (ht _).mpr (.inl rfl)
    · constructor
      · rintro ⟨a,ha,hu⟩
        rcases (hz a).mp ha with rfl | rfl
        · exact Or.inl (((hs _).mp hu).elim id id)
        · exact (ht _).mp hu
      · exact fun h => ⟨t,(hz _).mpr (.inr rfl),(ht _).mpr h⟩
  · intro x y x' y' z a b
    have h := (coords_spec M x y z).mp a
    have k := (coords_spec M x' y' z).mp b
    have xx := (k x).1.mp ((h x).1.mpr rfl)
    subst x'
    refine ⟨rfl,?_⟩
    have yy := (k y).2.mp ((h y).2.mpr (.inr rfl))
    have yy' := (h y').2.mp ((k y').2.mpr (.inr rfl))
    rcases yy with rfl | e
    · exact (yy'.elim id id).symm
    · exact e

/-- Eliminate the locally constructed binary codes under the actual free
assignment. Rebinding path constants preserves the coding operations since
their definitions use only raw membership, equality and class incidence. -/
noncomputable def withCodesOver {T F} {K : Book F} {Γ : Assumptions F} (s : Form F)
    (valid : ∀ (M : Model), Theory.Models M (WithComprehension T) → ∀ η : Env M [] F,
      Codes (CutoffReflection.mem M) (read M (classPairs coordinates)) → s.satisfies η) :
    Judgment T K Γ s := by
  apply Proof.impE (a := Proof.andI scopedPairs (fourProof coordinates))
  apply Proof.kernel
  apply ScopeCollection.logicOver
  intro M model η ⟨pairs,classes⟩
  have closed := (unordered_spec (Env.empty (M := M))).mpr ((unordered_spec η).mp pairs)
  exact valid M model η (codes_of_four coordinates (pairLaws_of_unordered closed) η classes)

noncomputable def withCodes {T F} {K : Book F} {Γ : Assumptions F} (s : Form F)
    (valid : ∀ (M : Model) (η : Env M [] F),
      Codes (CutoffReflection.mem M) (read M (classPairs coordinates)) → s.satisfies η) :
    Judgment T K Γ s :=
  withCodesOver s fun M _ η => valid M η

end LaverWA0.RawRelationCodes

/-! The nested declaration for all numerical names, followed by transfer of
its existence from the terminal cutoff to each node of an actual split. -/
namespace LaverWA0.ScopeInfinity

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
private abbrev znum (M : Model) := M.funcInterp .zero .nil
private abbrev snum (M : Model) (n : M.Carrier .num) := M.funcInterp .succ (.cons n .nil)
private abbrev plus (M : Model) (m n : M.Carrier .num) := M.funcInterp .add (.cons m (.cons n .nil))

/-- Only the predecessor and defining arithmetic axioms are needed here,
including when the number sort comes from a nonstandard Henkin model. -/
theorem lessZero {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (k : M.Carrier .num) :
    ¬ScopeNumerals.Less M k (znum M) := by
  rintro ⟨j,h⟩
  change plus M k (snum M j) = znum M at h
  have eq : plus M k (snum M j) = snum M (plus M k j) := pa _ .addSucc k j
  exact pa _ .nonzero (plus M k j) (eq.symm.trans h)

theorem lessSucc {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
    (k n : M.Carrier .num) :
    ScopeNumerals.Less M k (snum M n) ↔ ScopeNumerals.Less M k n ∨ k = n := by
  have addSucc (j l) : plus M j (snum M l) = snum M (plus M j l) := pa _ .addSucc j l
  have addZero (j) : plus M j (znum M) = j := pa _ .addZero j
  constructor
  · rintro ⟨j,hj⟩
    have h : plus M k j = n := pa _ .injective _ _ ((addSucc k j).symm.trans hj)
    rcases (pa _ .predecessor j) with hz | ⟨l,hl⟩
    · change j = znum M at hz
      exact Or.inr ((addZero k).symm.trans (hz ▸ h))
    · change j = snum M l at hl
      exact Or.inl ⟨l,(congrArg (plus M k) hl.symm).trans h⟩
  · rintro (⟨j,hj⟩ | rfl)
    · exact ⟨snum M j, (addSucc k _).trans (congrArg (snum M) hj)⟩
    · exact ⟨znum M, (addSucc k _).trans (congrArg (snum M) (addZero k))⟩

end LaverWA0.ScopeInfinity

/-! Power Set with hereditary membership. A subset delivered after the
outer declaration can be represented by a subset of the original raw
members of a, formed using nested separation. -/
namespace LaverWA0.RawPowerSet
open RawBisimulation

variable {V C : Type} {m : Bin V} {read : C → Bin V}

def Subset (m : Bin V) (read : C → Bin V) (z a : V) :=
  ∀ x, Contains m read x z → Contains m read x a

/-- The subset test only needs actual members of z as probes. In a
downward-closed cutoff these probes already belong to the cutoff. -/
theorem subsetAt (codes : Codes m read) (D : V → Prop)
    (down : ∀ {x z}, D z → m x z → D x) {z a : V} (inside : D z) :
    (∀ x, D x → Contains m read x z → Contains m read x a) ↔ Subset m read z a := by
  refine ⟨?_,fun sub x _ => sub x⟩
  intro locally x hx
  obtain ⟨v,vz,xv⟩ := hx
  have e := equal_equivalence codes
  have va := locally v (down inside vz) ⟨v,vz,e.refl v⟩
  exact (contains_congr codes xv (e.refl a)).mpr va

/-- Pull may transport a single global powerset witness below the cutoff:
its only raw parameter is a. No occurrence of D is needed in that witness
property. It implies the exact relativised Power Set axiom. -/
theorem at_cut (codes : Codes m read) (D : V → Prop)
    (down : ∀ {x z}, D z → m x z → D x)
    (below : ∀ a, D a → ∃ p, D p ∧ ∀ z, Contains m read z p ↔ Subset m read z a) :
    PureZFCore.Law (Equal m read) (Contains m read) D .powerSet := by
  intro a ha
  obtain ⟨p,fit,rep⟩ := below a ha
  exact ⟨p,fit,fun z hz => (rep z).trans (subsetAt codes D down hz).symm⟩

end LaverWA0.RawPowerSet
