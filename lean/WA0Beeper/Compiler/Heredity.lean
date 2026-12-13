import WA0Beeper.Compiler.Representatives

/-! The well-founded part defined inside an arbitrary Henkin class model.
A name belongs to this part when it belongs to every class progressive
for literal membership. Bisimulation transports accessibility when passing
to the quotient. The guarded Foundation proof therefore requires no externally
well-founded presentation of the model's raw names. -/
namespace LaverWA0.RawAccessibleNames

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawMemberRepresentative (quotientMember quotientMember_spec)
open RawEventualHeredity (relation)

private abbrev top {F s} : Expr (s :: F) s := .fvar .here
private abbrev wk {F s} (t : Kind) (x : Expr F s) := x.weakenFree t
private abbrev belongs {F} (x : Raw F) (C : Cls F) : Form F := .rel .belongs (.cons x (.cons C .nil))

abbrev Mem (M : Model) := RawBisimulation.Contains (CutoffReflection.mem M) (RawBisimulation.read M relation)
abbrev Eqv (M : Model) := RawBisimulation.Equal (CutoffReflection.mem M) (RawBisimulation.read M relation)
abbrev InClass (M : Model) (C : M.Carrier .cls) (x : M.Carrier .raw) := PathSeparation.belongs M x C
def Progressive {M : Model} (P : M.Carrier .raw → Prop) := ∀ t, (∀ z, CutoffReflection.mem M z t → P z) → P t
def Accessible (M : Model) (x : M.Carrier .raw) := ∀ C, Progressive (M := M) (InClass M C) → InClass M C x

private def progressive {F} (C : Cls F) : Form F :=
  ((((member top (wk .raw (top (F := F)))).imp
     (belongs top (wk .raw (wk .raw C)))).forallFreeTop Kind.raw).imp
        (belongs top (wk .raw C))).forallFreeTop Kind.raw

def guard {F} (x : Raw F) : Form F :=
  ((progressive top).imp (belongs (wk .cls x) top)).forallFreeTop Kind.cls

private theorem progressive_spec {F M} (η : Env M [] F) (C : Cls F) :
    (progressive C).satisfies η ↔ Progressive (InClass M (C.eval η)) := by
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro t
  apply imp_congr _ _
  · apply (Formula.satisfies_forallFreeTop ..).trans
    apply forall_congr'; intro z
    apply imp_congr Iff.rfl _
    change InClass M ((wk .raw (wk .raw C)).eval _) z ↔ _
    simp only [wk,Term.eval_weakenFree]
  · change InClass M ((wk .raw C).eval _) t ↔ _
    rw [Term.eval_weakenFree]

theorem guard_spec {F M} (η : Env M [] F) (x : Raw F) :
    (guard x).satisfies η ↔ Accessible M (x.eval η) := by
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro C
  apply imp_congr (progressive_spec ..) _
  change InClass M C ((wk .cls x).eval _) ↔ _
  rw [Term.eval_weakenFree]

theorem introAccessible (M : Model) : Progressive (Accessible M) := by
  intro t h C prog
  exact prog t (fun z member => h z member C prog)

private def children {F} (x : Raw F) : Form F :=
  ((member top (wk .raw x)).imp (guard top)).forallFreeTop Kind.raw

private theorem children_spec {F M} (η : Env M [] F) (x : Raw F) :
    (children x).satisfies η ↔ ∀ z, CutoffReflection.mem M z (x.eval η) → Accessible M z := by
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro z
  apply imp_congr _ (guard_spec ..)
  change CutoffReflection.mem M z ((wk .raw x).eval _) ↔ _
  rw [Term.eval_weakenFree]

/-- Comprehension forms the class of names whose members are accessible.
It is progressive, so every accessible name has accessible members. -/
theorem unfoldGuard {M : Model} {T} (classes : Theory.Models M (WithComprehension T)) (x : M.Carrier .raw) :
    Accessible M x ↔ ∀ z, CutoffReflection.mem M z x → Accessible M z := by
  obtain ⟨C,law⟩ := classOfFormula (children (top (F := []))) (classes _ (.classOf _)) Env.empty
  have atC (t : M.Carrier .raw) := (law t).trans (children_spec ..)
  constructor
  · intro yes
    apply (atC x).mp
    apply yes C
    intro t prev
    apply (atC t).mpr
    intro z zt
    exact introAccessible M z ((atC z).mp (prev z zt))
  · exact introAccessible M x

private def allEquivalent {F} (x : Raw F) : Form F :=
  ((RawEventualHeredity.nameEquality (wk .raw x) top).imp (guard top)).forallFreeTop Kind.raw

private theorem allEquivalent_spec {M F} (η : Env M [] F) (x : Raw F) :
    (allEquivalent x).satisfies η ↔ ∀ v, Eqv M (x.eval η) v → Accessible M v := by
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro v
  apply imp_congr _ (guard_spec ..)
  apply (RawEventualHeredity.nameEquality_spec ..).trans
  rw [Term.eval_weakenFree]; rfl

/-- The class of names all of whose bisimilar copies are accessible is
progressive for literal membership. To prove it at b, match each literal
member of a bisimilar copy with a literal member of b. -/
theorem invariant {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation))
    {u v : M.Carrier .raw} (uv : Eqv M u v) : Accessible M u ↔ Accessible M v := by
  obtain ⟨C,law⟩ := classOfFormula (allEquivalent (top (F := []))) (classes _ (.classOf _)) Env.empty
  have spec (t : M.Carrier .raw) : InClass M C t ↔ ∀ y, Eqv M t y → Accessible M y :=
    (law t).trans (allEquivalent_spec ..)
  have progressiveC : Progressive (InClass M C) := by
    intro t child
    apply (spec t).mpr
    intro y ty
    apply introAccessible
    intro z zy
    obtain ⟨w,wt,wz⟩ := (RawBisimulation.equal_matches _ _ ty).2 z zy
    exact (spec w).mp (child w wt) z wz
  exact ⟨fun h => (spec u).mp (h C progressiveC) v uv,
    fun h => (spec v).mp (h C progressiveC) u ((RawBisimulation.equal_equivalence codes).symm uv)⟩

theorem unfoldQuotient {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation)) (a : M.Carrier .raw) :
    Accessible M a ↔ ∀ z, Mem M z a → Accessible M z := by
  constructor
  · intro ha z memberZ
    obtain ⟨v,va,zv⟩ := memberZ
    exact (invariant classes codes zv).mpr ((unfoldGuard classes a).mp ha v va)
  · intro all
    exact introAccessible M a (fun z za => all z ⟨z,za,(RawBisimulation.equal_equivalence codes).refl z⟩)

/-- The exact separation instance used by the minimal-member argument
is the complement of the extensional members of the parameter a. -/
theorem minimum {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation))
    {a u : M.Carrier .raw} (known : Accessible M u) (inside : Mem M u a) :
    ∃ y, Mem M y a ∧ ∀ z, Mem M z a → ¬ Mem M z y := by
  let p : Form [.raw,.raw] := (quotientMember top (.fvar (.there .here))).neg
  obtain ⟨C,hC⟩ := classOfFormula p (classes _ (.classOf _)) ((Env.empty (M := M)).pushFree (sort := Kind.raw) a)
  have pred (x : M.Carrier .raw) : InClass M C x ↔ ¬Mem M x a := (hC x).trans (not_congr (quotientMember_spec ..))
  by_contra none
  apply (pred u).mp (known C ?_) inside
  intro y prev
  apply (pred y).mpr
  intro inY
  apply none
  refine ⟨y,inY,?_⟩
  intro z za seen
  obtain ⟨v,vy,zv⟩ := seen
  exact (pred v).mp (prev v vy) ((RawBisimulation.contains_congr codes zv
    ((RawBisimulation.equal_equivalence codes).refl a)).mp za)

/-- Foundation holds on the intersection of the literal cut with the
internally accessible names. Its minimum is a literal member of a. -/
theorem foundation {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation))
    (D : M.Carrier .raw → Prop) (down : ∀ {z a}, D a → CutoffReflection.mem M z a → D z) :
    PureZFCore.Law (Eqv M) (Mem M) (fun x => D x ∧ Accessible M x) .foundation := by
  intro a ha ⟨u,hu,ua⟩
  obtain ⟨y,⟨v,va,yv⟩,least⟩ := minimum classes codes hu.2 ua
  have e := RawBisimulation.equal_equivalence codes
  have atV : Mem M v a := ⟨v,va,e.refl v⟩
  refine ⟨v,⟨down ha.1 va,(unfoldGuard classes a).mp ha.2 v va⟩,atV,?_⟩
  intro z _ za zv
  exact least z za ((RawBisimulation.contains_congr codes (e.refl z) yv).mpr zv)

/-- Interpret a pure set formula in the accessible portion of one literal
cut. All additional binders, including the bound class in guard, belong to
the object language. -/
def formula {n : Nat} (p : HF.Formula n) {F : Ctx} (c : Raw F) (ρ : Fin n → Raw F) : Form F :=
  match p with
  | .bot => .falsum
  | .eq i j => RawEventualHeredity.nameEquality (ρ i) (ρ j)
  | .mem i j => quotientMember (ρ i) (ρ j)
  | .imp P Q => (formula P c ρ).imp (formula Q c ρ)
  | .all P =>
    (((below top (wk .raw c)).conj (guard top)).imp
      (formula P (wk .raw c) (Fin.cases top fun j => wk .raw (ρ j)))).forallFreeTop Kind.raw

theorem formula_spec {n M} (p : HF.Formula n) {F : Ctx} (η : Env M [] F) (c : Raw F)
    (ρ : Fin n → Raw F) : (formula p c ρ).satisfies η ↔
    CutoffReflection.Eval (Eqv M) (Mem M) (fun z => CutoffReflection.below M z (c.eval η) ∧ Accessible M z)
      p (fun i => (ρ i).eval η) := by
  induction p generalizing F with
  | bot => rfl
  | eq => exact RawEventualHeredity.nameEquality_spec ..
  | mem => exact quotientMember_spec ..
  | imp P Q h g => exact imp_congr (h ..) (g ..)
  | all P ih =>
    apply (Formula.satisfies_forallFreeTop ..).trans
    apply forall_congr'; intro z
    apply imp_congr _ _
    · change (CutoffReflection.below M z ((wk .raw c).eval _) ∧ _) ↔ _
      rw [Term.eval_weakenFree]
      exact and_congr Iff.rfl (guard_spec ..)
    · apply (ih ..).trans
      rw [Term.eval_weakenFree]
      apply Iff.of_eq
      apply congrArg (CutoffReflection.Eval _ _ _ P)
      funext j; refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · simp only [Fin.cases_succ,wk,Term.eval_weakenFree]

/-- An unconditional source proof at the first node of the named path for
the interpretation guarded by accessibility. -/
noncomputable def guardedAt (w : RawRequest.Setup) (N : Nat) :
    Proof RawSharedPath.theory (w.pathBook N) []
      (formula (PureZFCore.sentence .foundation) (RawRememberPath.pt N 0) Fin.elim0) := by
  apply Proof.impE (a := RawLiteralDownward.atNode w N 0)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes literal
  apply (formula_spec ..).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  apply foundation classes codes
  intro z a ac za
  exact (RawRequest.PathNames.sentence_spec ..).mp literal z a ac za

/-- If a belongs to itself extensionally, the complement of its
bisimilarity class is progressive for literal membership. -/
theorem noSelf {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation))
    {a : M.Carrier .raw} (h : Accessible M a) : ¬Mem M a a := by
  let complement : Form [.raw,.raw] := (RawEventualHeredity.nameEquality top (.fvar (.there .here))).neg
  obtain ⟨C,law⟩ := classOfFormula complement (classes _ (.classOf _)) ((Env.empty (M := M)).pushFree (sort := Kind.raw) a)
  have excluded (x : M.Carrier .raw) : InClass M C x ↔ ¬Eqv M x a :=
    (law x).trans (not_congr (RawEventualHeredity.nameEquality_spec ..))
  have e := RawBisimulation.equal_equivalence codes
  intro aa
  apply (excluded a).mp (h C ?_) (e.refl a)
  intro t prev
  apply (excluded t).mpr
  intro ta
  have atT : Mem M a t := (RawBisimulation.contains_congr codes (e.refl a) ta).mpr aa
  obtain ⟨z,zt,az⟩ := atT
  exact (excluded z).mp (prev z zt) (e.symm az)

/-- The accessible code for a region contains exactly the objects with a
small representative in the guarded cut. The queried representative may
itself lie outside the literal cutoff. -/
theorem regionMembers {M : Model} {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M relation))
    {b c : M.Carrier .raw} (slice : ∀ z, CutoffReflection.mem M z b ↔ CutoffReflection.below M z c ∧ Accessible M z)
    (x : M.Carrier .raw) :
    Mem M x b ↔ (∃ z, CutoffReflection.below M z c ∧ Eqv M x z) ∧ Accessible M x := by
  constructor
  · rintro ⟨z,memberZ,xz⟩
    have hz := (slice z).mp memberZ
    exact ⟨⟨z,hz.1,xz⟩,(invariant classes codes xz).mpr hz.2⟩
  · rintro ⟨⟨z,small,xz⟩,hx⟩
    exact ⟨z,(slice z).mpr ⟨small,(invariant classes codes xz).mp hx⟩,xz⟩

end LaverWA0.RawAccessibleNames

/-! The finite path language already bounds each set quantifier by a
cutoff. Interpreting this domain as H intersected with represented
smallness guards all set quantifiers. Raw witnesses introduced to define
bisimilarity, H, and the path itself still range over the raw sort. -/
namespace LaverWA0.RawHereditaryTranslation
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawAccessibleNames (Accessible)
open RawEventualStage (relation)

abbrev ambient (M : Model) := RawRepresentedPath.model (RawBisimulation.model M relation)
private abbrev atom {B} (p : Formula language B []) :=
  RawBisimulation.hereditary relation (RawRepresentedPath.formula p)

private def guardAt {B} (u : FirstOrder.Term language B [] .raw) : Formula language B [] :=
  (RawAccessibleNames.guard (.fvar (.here : Variable [Kind.raw] Kind.raw))).substitute
    (.map VariableSubstitution.empty (VariableSubstitution.cons u VariableSubstitution.empty))

private theorem guardAt_spec {M B} (η : Env M B []) (u : FirstOrder.Term language B [] .raw) :
    (guardAt u).satisfies η ↔ Accessible M (u.eval η) :=
  (Formula.satisfies_substitute ..).trans (RawAccessibleNames.guard_spec ..)

def formula {B} : Formula language B [] → Formula language B []
  | .rel .below (.cons u (.cons c .nil)) =>
      (guardAt u).conj (atom (.rel .below (.cons u (.cons c .nil))))
  | .rel .member a => atom (.rel .member a)
  | .rel .equivName a => atom (.rel .equivName a)
  | .rel .graphAt a => atom (.rel .graphAt a)
  | .rel .belongs a => .rel .belongs a
  | .equal x y => .equal x y
  | .truth => .truth
  | .falsum => .falsum
  | .neg p => .neg (formula p)
  | .imp p q => .imp (formula p) (formula q)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .forallE s p => .forallE s (formula p)
  | .existsE s p => .existsE s (formula p)

def model (M : Model) : Model :=
  { ambient M with relInterp := fun r a => match r, a with
    | .below, .cons x (.cons c .nil) => Accessible M x ∧ CutoffReflection.below (ambient M) x c
    | r, a => (ambient M).relInterp r a }

private def env {M : Model} {B F} (η : Env M B F) : Env (model M) B F := ⟨η.boundVal,η.freeVal⟩
private def oldEnv {M : Model} {B F} (η : Env M B F) : Env (ambient M) B F := ⟨η.boundVal,η.freeVal⟩

private theorem old_spec {M B} (η : Env M B []) (p : Formula language B []) :
    (atom p).satisfies η ↔ p.satisfies (oldEnv η) :=
  (RawBisimulation.hereditary_spec ..).trans (RawRepresentedPath.formula_spec ..)

private theorem term_same {M B F s} (η : Env M B F) (t : FirstOrder.Term language B F s) :
    t.eval (env η) = t.eval η ∧ t.eval (oldEnv η) = t.eval η := by
  match t with
  | .bvar _ | .fvar _ | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil |
      .app (CutoffCompactness.Func.cutoff _) .nil => exact ⟨rfl,rfl⟩
  | .app CutoffCompactness.Func.succ (.cons x .nil) =>
    exact ⟨congrArg (fun a => M.funcInterp .succ (.cons a .nil)) (term_same η x).1,
      congrArg (fun a => M.funcInterp .succ (.cons a .nil)) (term_same η x).2⟩
  | .app CutoffCompactness.Func.numeralName (.cons x .nil) =>
    exact ⟨congrArg (fun a => M.funcInterp .numeralName (.cons a .nil)) (term_same η x).1,
      congrArg (fun a => M.funcInterp .numeralName (.cons a .nil)) (term_same η x).2⟩
  | .app CutoffCompactness.Func.add (.cons x (.cons y .nil)) =>
    exact ⟨congrArg₂ (fun a b => M.funcInterp .add (.cons a (.cons b .nil))) (term_same η x).1 (term_same η y).1,
      congrArg₂ (fun a b => M.funcInterp .add (.cons a (.cons b .nil))) (term_same η x).2 (term_same η y).2⟩
  | .app CutoffCompactness.Func.mul (.cons x (.cons y .nil)) =>
    exact ⟨congrArg₂ (fun a b => M.funcInterp .mul (.cons a (.cons b .nil))) (term_same η x).1 (term_same η y).1,
      congrArg₂ (fun a b => M.funcInterp .mul (.cons a (.cons b .nil))) (term_same η x).2 (term_same η y).2⟩
termination_by t.size
decreasing_by all_goals simp only [Term.size,Arguments.size]; omega

private theorem args_same {M B F S} (η : Env M B F) (a : Arguments language B F S) :
    a.eval (env η) = a.eval η ∧ a.eval (oldEnv η) = a.eval η := by
  match a with
  | .nil => exact ⟨rfl,rfl⟩
  | .cons t ts => exact ⟨congrArg₂ Values.cons (term_same η t).1 (args_same η ts).1,
      congrArg₂ Values.cons (term_same η t).2 (args_same η ts).2⟩

theorem formula_spec {M B} (p : Formula language B []) (η : Env M B []) :
    (formula p).satisfies η ↔ p.satisfies (env η) := by
  match p with
  | .rel .below (.cons x (.cons c .nil)) =>
    rw [formula]; apply and_congr
    · exact (guardAt_spec η x).trans (by rw [(term_same η x).1])
    · apply (old_spec ..).trans
      change CutoffReflection.below _ _ _ ↔ CutoffReflection.below _ _ _
      rw [(term_same η x).1,(term_same η c).1,(term_same η x).2,(term_same η c).2]
  | .rel .member a | .rel .graphAt a | .rel .equivName a =>
    rw [formula]; apply (old_spec ..).trans
    simp only [Formula.satisfies,(args_same η a).1,(args_same η a).2]
    rfl
  | .rel .belongs a => rw [formula]; simp only [Formula.satisfies,(args_same η a).1]; rfl
  | .equal x y => rw [formula]; exact Iff.of_eq (congrArg₂ Eq (term_same η x).1.symm (term_same η y).1.symm)
  | .falsum | .truth => rw [formula]; rfl
  | .neg p => rw [formula]; exact not_congr (formula_spec p η)
  | .imp p q => rw [formula]; exact imp_congr (formula_spec p η) (formula_spec q η)
  | .conj p q => rw [formula]; exact and_congr (formula_spec p η) (formula_spec q η)
  | .disj p q => rw [formula]; exact or_congr (formula_spec p η) (formula_spec q η)
  | .iff p q => rw [formula]; exact iff_congr (formula_spec p η) (formula_spec q η)
  | .forallE s p => rw [formula]; exact forall_congr' fun x => formula_spec p (η.pushBound x)
  | .existsE s p => rw [formula]; exact exists_congr fun x => formula_spec p (η.pushBound x)

theorem sentence_spec (M : Model) (p : Sentence language) : (formula p).TrueIn M ↔ p.TrueIn (model M) :=
  formula_spec p Env.empty

theorem cut_spec (M : Model) (i : Nat) (x : CutoffReflection.Raw M) :
    CutoffReflection.cut (model M) i x ↔ Accessible M x ∧
      ∃ y, CutoffReflection.cut M i y ∧ RawAccessibleNames.Eqv M x y := Iff.rfl

/-- The bound of each pure set quantifier in the stage proof is exactly
the represented hereditary cut. This also covers existentials defined
from negation and universal quantification. -/
theorem pure_spec (M : Model) (p : HF.Formula 0) :
    (formula (HereditaryModel.atBase p)).TrueIn M ↔
    CutoffReflection.Eval (RawAccessibleNames.Eqv M) (RawAccessibleNames.Mem M)
      (fun x => Accessible M x ∧ ∃ y, CutoffReflection.cut M 0 y ∧ RawAccessibleNames.Eqv M x y)
      p Fin.elim0 :=
  (sentence_spec ..).trans (HereditaryModel.atBase_spec ..)

private theorem reduct_eq (M : Model) : NumericalEndpoint.reduct (model M) = NumericalEndpoint.reduct M := by
  unfold NumericalEndpoint.reduct
  congr 1
  · funext f a
    match f,a with
    | .zero,.nil | .succ,.cons _ .nil | .add,.cons _ (.cons _ .nil) | .mul,.cons _ (.cons _ .nil) => rfl
  · funext r a; cases r; cases a with | cons x t => cases t with | cons y t => cases t; rfl

noncomputable def mappedProof (L : List (Sentence language)) (e : Sentence Item1SchemaChallenge.sig)
    (d : HilbertDerivation (FiniteProofSupport.listed L) [] (NumericalEndpoint.translate e)) :
    HilbertDerivation (FiniteProofSupport.listed (L.map formula)) [] (NumericalEndpoint.translate e) := by
  apply CutoffCompactness.derive
  intro M h
  have h' : Theory.Models (model M) (FiniteProofSupport.listed L) :=
    fun a ha => (sentence_spec M a).mp (h _ (List.mem_map_of_mem ha))
  have holds := (NumericalEndpoint.sentence_spec e _).mp (d.sound h' Env.empty)
  exact (NumericalEndpoint.sentence_spec e M).mpr (reduct_eq M ▸ holds)

/-- Replay the finite numerical derivation with the guarded interpretation
at every use of a stage leaf. -/
noncomputable def replay (w : RawRequest.Setup) (n : Nat) (L : List (Sentence language))
    (e : Sentence Item1SchemaChallenge.sig)
    (d : HilbertDerivation (FiniteProofSupport.listed L) [] (NumericalEndpoint.translate e))
    (realise : ∀ a ∈ L, ∃ b ≥ n, ∀ N ≥ b, Nonempty (ScopeCalculus.Proof RawSharedPath.theory
      (w.pathBook N) [] ((RawRequest.Setup.names N).formula (formula a)))) :=
  RawTakeEdgeReplay.replayMapped w n L formula e (mappedProof L e d) realise

end LaverWA0.RawHereditaryTranslation

/-! A lower declaration whose descriptor is literal hereditary
accessibility. Its membership law and its own accessibility hold at every
node of its path. -/
namespace LaverWA0.RawHereditaryCut

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawAccessibleNames (guard guard_spec Accessible)
open RawRequest (Setup)

private abbrev top {F} : Raw (.raw :: F) := .fvar .here
private abbrev wk {F} (c : Raw F) := c.weakenFree Kind.raw
private abbrev terminal : Raw [.raw,.raw] := .fvar (.there .here)
private abbrev node (N : Nat) (i : Fin (N+2)) := ScopePath.node terminal N i
private abbrev renameEmpty {F : Ctx} : VariableRenaming [] F := fun i => nomatch i

/-- The free candidate of H becomes the single descriptor argument. -/
def descriptor : Desc [] := (guard (top (F := []))).abstractFreeTop

/-- The original four collection registrations can be used at this
declaration without changing their predicates. -/
def canonical : Setup := { RawTakeEdgeReplay.canonical with lower := descriptor }

theorem descriptor_spec (M : Model) (x : M.Carrier Kind.raw) :
    descriptor.satisfies ((Env.empty (M := M)).pushBound (sort := Kind.raw) x) ↔ Accessible M x :=
  (Formula.satisfies_abstractFreeTop ..).trans (guard_spec ..)

/-- Keep the transported sentence unary by binding its tested member. -/
def law : Form [.raw] := ((member top (wk top)).iff ((below top (wk top)).conj (guard top))).forallFreeTop Kind.raw

theorem law_spec {F M} (η : Env M [] F) (c : Raw F) : (ScopePath.atNode law c).satisfies η ↔
    ∀ z, CutoffReflection.mem M z (c.eval η) ↔ CutoffReflection.below M z (c.eval η) ∧ Accessible M z := by
  apply (Formula.satisfies_substituteFree ..).trans
  apply (Formula.satisfies_forallFreeTop ..).trans
  apply forall_congr'; intro z
  apply iff_congr _ (and_congr _ (guard_spec ..))
  · change CutoffReflection.mem M z ((wk top).eval _) ↔ _
    rw [Term.eval_weakenFree]; rfl
  · change CutoffReflection.below M z ((wk top).eval _) ↔ _
    rw [Term.eval_weakenFree]; rfl

private theorem renamed_spec {M F} (η : Env M [Kind.raw] F) :
    (descriptor.renameFree renameEmpty).satisfies η ↔ Accessible M (η.boundVal .here) := by
  apply (Formula.satisfies_rename ..).trans
  have h : η.pullbackRenaming (.free renameEmpty) =
      (Env.empty (M := M)).pushBound (sort := Kind.raw) (η.boundVal .here) := by
    apply Env.ext
    · intro _ i; cases i with | here => rfl | there j => cases j
    · intro _ i; cases i
  rw [h]
  exact descriptor_spec ..

private theorem terminalDecl (w : Setup) (n : Nat) (chosen : w.lower = descriptor) :
    Record.declaration (terminal.renameFree (oldRef (n+1))) (descriptor.renameFree renameEmpty) ∈ w.pathBook n := by
  have first : Record.declaration top (descriptor.weakenFree Kind.raw) ∈ w.firstBook := by
    change _ ∈ _ :: Record.declaration _ (w.lower.weakenFree Kind.raw) :: _
    rw [chosen]
    exact .tail _ (.head _)
  have kept := List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) first
  have second : Record.declaration terminal (descriptor.renameFree renameEmpty) ∈ w.secondBook :=
    .tail _ (.tail _ (.tail _ (List.mem_append_right _ kept)))
  have finalDecl := List.mem_map_of_mem (f := Record.rename (oldRef (n+1))) second
  unfold Setup.pathBook splitBook
  simp only [List.mem_cons,List.mem_append]
  exact Or.inr finalDecl

private noncomputable def atDeclaration {T F} {K : Book F} {c : Raw F} {Γ}
    (decl : Record.declaration c (descriptor.renameFree renameEmpty) ∈ K) : Proof T K Γ (ScopePath.atNode law c) := by
  have kept := List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) decl
  apply Proof.impE (a := Proof.allI (Proof.descriptor (Γ := liftHyps Kind.raw Γ) kept top))
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η all
  apply (law_spec η c).mpr
  intro z
  have atZ := (Formula.satisfies_forallFreeTop η _).mp all z
  change CutoffReflection.mem M z ((wk c).eval (η.pushFree z)) ↔
    CutoffReflection.below M z ((wk c).eval (η.pushFree z)) ∧
    (applyAt (descriptor.renameFree renameEmpty) top).satisfies (η.pushFree z) at atZ
  simp only [wk,Term.eval_weakenFree] at atZ
  exact atZ.trans (and_congr Iff.rfl ((Formula.satisfies_instantiateTop ..).trans (renamed_spec ..)))

noncomputable def lawAt {T} (w : Setup) (chosen : w.lower = descriptor) (N : Nat) (i : Fin (N+2)) :
    Proof T (w.pathBook N) [] (ScopePath.atNode law (node N i)) :=
  ScopePath.transport w.secondBook terminal N law (by decide +kernel) (atDeclaration (terminalDecl w N chosen)) i

/-- Each node is accessible itself because every literal member satisfies
the descriptor H. The result is for the actual named node. -/
noncomputable def accessibleAt (w : Setup) (chosen : w.lower = descriptor) (N : Nat) (i : Fin (N+2)) :
    Proof RawSharedPath.theory (w.pathBook N) [] (guard (RawRememberPath.pt N i)) := by
  apply Proof.impE (a := lawAt w chosen N i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η lawH
  have literal := (law_spec η _).mp lawH
  rw [RawRussellCut.points i (n := i.val) rfl η] at literal
  apply (guard_spec ..).mpr
  apply RawAccessibleNames.introAccessible
  exact fun z hz => ((literal z).mp hz).2

noncomputable def lawAtNamed {T} (w : Setup) (chosen : w.lower = descriptor) (N : Nat) (i : Fin (N+2)) :
    Proof T (w.pathBook N) [] (ScopePath.atNode law (RawRememberPath.pt N i)) := by
  apply Proof.impE (a := lawAt w chosen N i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η old
  have kept := (law_spec η _).mp old
  rw [RawRussellCut.points i (n := i.val) rfl η] at kept
  exact (law_spec η _).mpr kept

end LaverWA0.RawHereditaryCut

/-! The named links, represented cut, and first movement in the guarded
translation itself. The witness for the represented cut is its actual
named node, which the hereditary descriptor makes accessible. -/
namespace LaverWA0.RawHereditaryCutStage
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open CutoffReflection (point mem)
open RawEventualStage (relation)
open RawAccessibleNames (guard_spec Accessible Mem)
open RawHereditaryCut (descriptor accessibleAt lawAtNamed law_spec)

abbrev At (w : Setup) (N : Nat) (a : Sentence language) := Proof RawSharedPath.theory
  (w.pathBook N) [] ((Setup.names N).formula (RawHereditaryTranslation.formula a))

private theorem namedCodes {M F} (s : RawRequest.PathNames F) (η : Env M [] F)
    (h : RawBisimulation.Codes (mem M) (RawBisimulation.read M relation)) :
    RawBisimulation.Codes (mem (s.model M η.freeVal)) (RawBisimulation.read (s.model M η.freeVal) relation) := by
  rw [RawEventualStage.readSame]
  exact h

private theorem meaning {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (a : Sentence language) :
    (s.formula (RawHereditaryTranslation.formula a)).satisfies η ↔
      a.TrueIn (RawHereditaryTranslation.model (s.model M η.freeVal)) :=
  (s.sentence_spec ..).trans (RawHereditaryTranslation.sentence_spec ..)

noncomputable def linkAt (w : Setup) (chosen : w.lower = descriptor) (N : Nat) (i : Fin (N+1)) :
    At w N (link i) := by
  apply Proof.impE (a := accessibleAt w chosen N i.castSucc)
  apply Proof.impE (a := w.linkProof N i)
  apply RawRelationCodes.withCodes
  intro M η codes incoming hc
  let s := Setup.names N
  let Q := s.model M η.freeVal
  have e := RawBisimulation.equal_equivalence (namedCodes s η codes)
  have acc := (guard_spec ..).mp hc
  obtain ⟨lt,edge⟩ := (link_true Q i).mp ((s.sentence_spec ..).mp incoming)
  apply (meaning s η _).mpr
  exact (link_true _ i).mpr ⟨⟨acc,point Q i,lt,e.refl _⟩,point Q i,point Q (i+1),edge,e.refl _,e.refl _⟩

noncomputable def regionAt (w : Setup) (chosen : w.lower = descriptor) (N : Nat) (i : Fin (N+1)) :
    At w N (RawFiniteSetOperations.region i) := by
  apply Proof.impE (a := accessibleAt w chosen N i.castSucc)
  apply Proof.impE (a := lawAtNamed w chosen N i.castSucc)
  apply Proof.impE (a := w.linkProof N i)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes linkH lawH hc
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let c := point Q i
  have e := RawBisimulation.equal_equivalence (namedCodes s η codes)
  have h := (guard_spec ..).mp hc
  have lt := ((link_true Q i).mp ((s.sentence_spec ..).mp linkH)).1
  have actual : ∀ z, mem M z c ↔ CutoffReflection.below M z c ∧ Accessible M z := (law_spec η _).mp lawH
  apply (meaning s η _).mpr
  refine ⟨c,⟨h,c,lt,e.refl c⟩,?_⟩
  intro z
  change RawBisimulation.Contains (mem M) (RawBisimulation.read Q relation) z c ↔ Accessible M z ∧
    ∃ y, CutoffReflection.below M y c ∧ RawBisimulation.Equal (mem M) (RawBisimulation.read Q relation) z y
  rw [RawEventualStage.readSame]
  exact (RawAccessibleNames.regionMembers classes codes actual z).trans and_comm

noncomputable def movesAt (w : Setup) (chosen : w.lower = descriptor) (N : Nat) :
    At w N RawRussellCut.moves := by
  let i : Fin (N+1) := 0
  apply Proof.impE (a := accessibleAt w chosen N i.castSucc)
  apply Proof.impE (a := lawAtNamed w chosen N i.succ)
  apply Proof.impE (a := w.linkProof N i)
  apply RawRelationCodes.withCodesOver
  intro M cls η codes linkH lawH hc
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let c := point Q 0
  let d := point Q 1
  have h : Accessible M c := (guard_spec ..).mp hc
  have lt := ((link_true Q i).mp ((s.sentence_spec ..).mp linkH)).1
  have actual : ∀ z, mem M z d ↔ CutoffReflection.below M z d ∧ Accessible M z := (law_spec η _).mp lawH
  have e := RawBisimulation.equal_equivalence codes
  have cd : Mem M c d := ⟨c,(actual c).mpr ⟨lt,h⟩,e.refl c⟩
  apply (meaning s η _).mpr
  change ¬RawBisimulation.Equal (mem M) (RawBisimulation.read Q relation) c d
  rw [RawEventualStage.readSame]
  intro eq
  exact RawAccessibleNames.noSelf cls codes h ((RawBisimulation.contains_congr codes (e.refl _) eq).mpr cd)

end LaverWA0.RawHereditaryCutStage

/-! A pure set formula has the same meaning on the accessible names in a
literal cut and on the accessible names with a representative in that cut.
The cutoff itself can be any raw name. -/
namespace LaverWA0.RawGuardedFoundation

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (Eval cut mem)
open RawAccessibleNames (Eqv Mem Accessible)
open RawBisimulation (Codes read)
open RawEventualStage (relation)
open RawCutTransitivity (representedCut)

private abbrev rep {M : Model} (D : M.Carrier .raw → Prop) :=
  representedCut (mem M) (read M relation) D

theorem accessibleRepresentative {M : Model} {D : M.Carrier .raw → Prop}
    (invariant : ∀ {x y}, Eqv M x y → (Accessible M x ↔ Accessible M y)) (x : M.Carrier .raw) :
    rep (fun y => D y ∧ Accessible M y) x ↔ Accessible M x ∧ rep D x := by
  constructor
  · rintro ⟨y,⟨hy,accessible⟩,same⟩
    exact ⟨(invariant same).mpr accessible,y,hy,same⟩
  · rintro ⟨accessible,y,hy,same⟩
    exact ⟨y,⟨hy,(invariant same).mp accessible⟩,same⟩

/-- Every binder of the pure input, including a binder inside a negation,
ranges over the indicated set domain. -/
theorem pure {M : Model} (codes : Codes (mem M) (read M relation)) {D : M.Carrier .raw → Prop}
    (invariant : ∀ {x y}, Eqv M x y → (Accessible M x ↔ Accessible M y))
    {n} (p : HF.Formula n) (ρ σ : Fin n → M.Carrier .raw) (same : ∀ j, Eqv M (ρ j) (σ j)) :
    Eval (Eqv M) (Mem M) (fun x => D x ∧ Accessible M x) p ρ ↔
    Eval (Eqv M) (Mem M) (fun x => Accessible M x ∧ rep D x) p σ := by
  apply (RawCutTransitivity.eval_represented codes (fun x => D x ∧ Accessible M x) p ρ σ same).trans
  have regions : rep (fun x => D x ∧ Accessible M x) =
      (fun x => Accessible M x ∧ rep D x) := funext fun x => propext (accessibleRepresentative invariant x)
  rw [← regions]

/-- The outer binder in atBase aliases the cutoff to a raw variable.
Only the set variables of p range over the accessible region. -/
theorem base_spec {M : Model} (codes : Codes (mem M) (read M relation))
    (invariant : ∀ {x y}, Eqv M x y → (Accessible M x ↔ Accessible M y))
    (p : HF.Formula 0) :
    (RawHereditaryTranslation.formula (HereditaryModel.atBase p)).TrueIn M ↔
      Eval (Eqv M) (Mem M) (fun x => cut M 0 x ∧ Accessible M x) p Fin.elim0 := by
  exact (RawHereditaryTranslation.pure_spec M p).trans
    (pure codes invariant p Fin.elim0 Fin.elim0 (fun i => i.elim0)).symm

/-- Reuse an open guarded proof with the actual path's interpretation of
the cutoff. This conversion works for every pure sentence. -/
noncomputable def liftBase (w : RawRequest.Setup) (N : Nat) (p : HF.Formula 0)
    (source : Proof RawSharedPath.theory (w.pathBook N) []
      (RawAccessibleNames.formula p (RawRememberPath.pt N 0) Fin.elim0)) :
    Proof RawSharedPath.theory (w.pathBook N) []
      ((RawRequest.Setup.names N).formula (RawHereditaryTranslation.formula (HereditaryModel.atBase p))) := by
  apply Proof.impE (a := source)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes prior
  let names := RawRequest.Setup.names N
  let Q := names.model M η.freeVal
  have eqn : Eqv Q = Eqv M := RawFiniteSetOperations.eqRead names η
  have both : Mem Q = Mem M := RawFiniteSetOperations.memRead names η
  have qCodes : Codes (mem Q) (read Q relation) := by
    change Codes (mem M) (read (names.model M η.freeVal) relation)
    rw [RawEventualStage.readSame]
    exact codes
  apply (names.sentence_spec η _).mpr
  apply (base_spec qCodes (fun {x y} xy => RawAccessibleNames.invariant classes codes (eqn ▸ xy)) p).mpr
  rw [eqn,both]
  have checked := (RawAccessibleNames.formula_spec p η (RawRememberPath.pt N 0) Fin.elim0).mp prior
  have empty : (fun i : Fin 0 => (Fin.elim0 i : Raw _).eval η) = Fin.elim0 := funext fun i => i.elim0
  rw [empty] at checked
  exact checked

/-- Foundation for the guarded translation, with no source hypothesis. -/
noncomputable def atFirst (w : RawRequest.Setup) (N : Nat) :
    Proof RawSharedPath.theory (w.pathBook N) []
      ((RawRequest.Setup.names N).formula (RawHereditaryTranslation.formula
        (HereditaryModel.atBase (PureZFCore.sentence .foundation)))) :=
  liftBase w N _ (RawAccessibleNames.guardedAt w N)

end LaverWA0.RawGuardedFoundation
