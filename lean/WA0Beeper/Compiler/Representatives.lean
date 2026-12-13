import WA0Beeper.Compiler.Edges

/-! Hereditary Union and Power Set from the finite path's transitivity,
represented regions and class restriction. Register their witness formulas
before splitting, so collection places the resulting global witnesses in
the first cutoff. -/
namespace LaverWA0.RawFiniteSetOperations

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawBisimulation (Pattern Contains Equal Codes read binary binaryValue)
open RawRequest (Setup)
open RawEventualStage (relation)
open CutoffReflection (cut mem)

private abbrev hmem {B} := @binary B (RawBisimulation.membershipPattern relation)
private abbrev var {B} (i : Variable B Kind.raw) : FirstOrder.Term language B [] .raw := .bvar i
private abbrev v0 {B} := var (.here : Variable (.raw::B) Kind.raw)
private abbrev v1 {B} := var (.there .here : Variable (.raw::.raw::B) Kind.raw)
private abbrev v2 {B} := var (.there (.there .here) : Variable (.raw::.raw::.raw::B) Kind.raw)

def unionTest : Pattern := .existsE .raw ((hmem v0 v2).conj (hmem v1 v0))
def powerTest : Pattern := .forallE .raw ((hmem v0 v1).imp (hmem v0 v2))

def witness (test : Pattern) : BinaryDesc [] :=
  .forallE .raw ((hmem v0 v1).iff (binary test v0 v2))

def unionWitness := witness unionTest
def powerWitness := witness powerTest

abbrev ContainsAt (M : Model) := Contains (mem M) (read M relation)
private theorem hmem_spec {M : Model} {B} (η : Env M B []) (x a : FirstOrder.Term language B [] .raw) :
    (hmem x a).satisfies η ↔ ContainsAt M (x.eval η) (a.eval η) :=
  (RawBisimulation.binary_spec ..).trans (RawBisimulation.membershipPattern_spec ..)

theorem unionTest_spec (M : Model) (x a : M.Carrier Kind.raw) :
    binaryValue M unionTest x a ↔ ∃ v, ContainsAt M v a ∧ ContainsAt M x v := by
  apply exists_congr; intro v
  exact and_congr (hmem_spec ..) (hmem_spec ..)

theorem powerTest_spec (M : Model) (z a : M.Carrier Kind.raw) :
    binaryValue M powerTest z a ↔ RawPowerSet.Subset (mem M) (read M relation) z a := by
  apply forall_congr'; intro x
  exact imp_congr (hmem_spec ..) (hmem_spec ..)

private theorem witness_spec (M : Model) (test : Pattern) (a b : M.Carrier Kind.raw) :
    (WitnessClosure.Registration.mk [] (witness test) (Env.empty (M := M))).Holds a b ↔
      ∀ x, ContainsAt M x b ↔ binaryValue M test x a := by
  apply forall_congr'; intro x
  exact iff_congr (hmem_spec ..) (RawBisimulation.binary_spec ..)

/-- Class comprehension for a hereditary binary test with one parameter. -/
theorem slice (M : Model) {T : Theory language} (model : Theory.Models M (WithComprehension T))
    (test : Pattern) (a : M.Carrier Kind.raw) :
    ∃ C : M.Carrier Kind.cls, ∀ x, PathSeparation.belongs M x C ↔ binaryValue M test x a := by
  let body : Form [.raw,.raw] := test.substitute (.map
    (VariableSubstitution.cons (.fvar .here) (VariableSubstitution.cons (.fvar (.there .here))
      VariableSubstitution.empty)) VariableSubstitution.empty)
  obtain ⟨C,cert⟩ := classOfFormula body (model _ (.classOf _)) ((Env.empty (M := M)).pushFree (sort := Kind.raw) a)
  refine ⟨C,fun x => (cert x).trans ?_⟩
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun η => test.satisfies η)
  exact Env.ext (fun i => by cases i with | here => rfl | there j => cases j with | here => rfl | there k => cases k)
    (fun i => nomatch i)

abbrev stage {i s} (_ : PathRequirements.StageLaw i s) := s
abbrev transitive (i : Nat) := stage (PathRequirements.StageLaw.transitive (i := i))
abbrev region (i : Nat) := stage (PathRequirements.StageLaw.region (i := i))
abbrev base (a : PureZFCore.Axiom) := HereditaryModel.atBase (PureZFCore.sentence a)

private abbrev terminal : Raw [.raw,.raw] := .fvar (.there .here)
private abbrev first (N : Nat) := ScopePath.node terminal N (0 : Fin (N+2))

theorem localize {M : Model} (N : Nat) (η : Env M [] (splitScope [.raw,.raw] (N+1)))
    (test : Pattern) (h : (ScopePath.atNode (RawTerminalCollection.law (witness test)) (first N)).satisfies η) :
    ∀ a : M.Carrier Kind.raw, cut ((Setup.names N).model M η.freeVal) 0 a → (∃ u, ∀ x, ContainsAt M x u ↔ binaryValue M test x a) →
      ∃ u, cut ((Setup.names N).model M η.freeVal) 0 u ∧ ∀ x, ContainsAt M x u ↔ binaryValue M test x a := by
  intro a ha hu
  have bound := (RawTerminalCollection.law_spec _ _ η).mp h
  rw [RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η] at bound
  obtain ⟨u,small,properties⟩ := bound a ⟨ha,hu.imp (fun u h => (witness_spec M test a u).mpr h)⟩
  exact ⟨u,small,(witness_spec M test a u).mp properties⟩

abbrev EqAt (M : Model) := Equal (mem M) (read M relation)

theorem memRead {M : Model} {F : Ctx} (names : RawRequest.PathNames F) (η : Env M [] F) :
    mem (RawBisimulation.model (names.model M η.freeVal) relation) = ContainsAt M := by
  change Contains (mem M) (read (names.model M η.freeVal) relation) = Contains (mem M) (read M relation)
  exact congrArg (Contains (mem M)) (RawEventualStage.readSame names M η.freeVal)

theorem eqRead {M : Model} {F : Ctx} (names : RawRequest.PathNames F) (η : Env M [] F) :
    CutoffReflection.eqv (RawBisimulation.model (names.model M η.freeVal) relation) = EqAt M := by
  change Equal (mem M) (read (names.model M η.freeVal) relation) = Equal (mem M) (read M relation)
  exact congrArg (Equal (mem M)) (RawEventualStage.readSame names M η.freeVal)

abbrev Filter (M : Model) (D : Nat → M.Carrier Kind.raw → Prop) (i : Nat) :=
  ∀ carrier, D i carrier → ∀ test a,
    (∀ x y, EqAt M x y → (binaryValue M test x a ↔ binaryValue M test y a)) →
    ∃ b, D (i+1) b ∧ ∀ x, ContainsAt M x b ↔ ContainsAt M x carrier ∧ binaryValue M test x a

abbrev Localizes (M : Model) (D : M.Carrier Kind.raw → Prop) (test : Pattern) :=
  ∀ a, D a → (∃ u, ∀ x, ContainsAt M x u ↔ binaryValue M test x a) →
    ∃ u, D u ∧ ∀ x, ContainsAt M x u ↔ binaryValue M test x a

theorem unionOf {M : Model} (codes : Codes (mem M) (read M relation)) (D : Nat → M.Carrier Kind.raw → Prop)
    (tr : ∀ x a, D 0 a → ContainsAt M x a → D 0 x)
    (region : ∃ r, D 1 r ∧ ∀ x, ContainsAt M x r ↔ D 0 x)
    (split : Filter M D 1) (close : Localizes M (D 0) unionTest) :
    PureZFCore.Law (EqAt M) (ContainsAt M) (D 0) .union := by
  have e := RawBisimulation.equal_equivalence codes
  obtain ⟨r,hr,els⟩ := region
  intro a ha
  have stable (x y : M.Carrier Kind.raw) (xy : EqAt M x y) :
      binaryValue M unionTest x a ↔ binaryValue M unionTest y a := by
    rw [unionTest_spec,unionTest_spec]
    exact exists_congr (fun v => and_congr Iff.rfl (RawBisimulation.contains_congr codes xy (e.refl v)))
  obtain ⟨u,_,filtered⟩ := split r hr unionTest a stable
  have uf (x) : ContainsAt M x u ↔ binaryValue M unionTest x a := by
    constructor
    · exact fun hit => ((filtered x).mp hit).2
    · intro hit
      obtain ⟨v,va,xv⟩ := (unionTest_spec M x a).mp hit
      exact (filtered x).mpr ⟨(els x).mpr (tr x v (tr v a ha va) xv),hit⟩
  obtain ⟨b,hb,law⟩ := close a ha ⟨u,uf⟩
  refine ⟨b,hb,fun x _ => ?_⟩
  apply ((law x).trans (unionTest_spec M x a)).trans
  exact ⟨fun ⟨v,va,xv⟩ => ⟨v,tr v a ha va,va,xv⟩,fun ⟨v,_,va,xv⟩ => ⟨v,va,xv⟩⟩

theorem powerOf {M : Model} (codes : Codes (mem M) (read M relation)) (D : Nat → M.Carrier Kind.raw → Prop)
    (tr : ∀ x a, D 0 a → ContainsAt M x a → D 0 x)
    (region : ∃ r, D 2 r ∧ ∀ x, ContainsAt M x r ↔ D 1 x)
    (sep0 : Filter M D 0) (sep2 : Filter M D 2) (close : Localizes M (D 0) powerTest) :
    PureZFCore.Law (EqAt M) (ContainsAt M) (D 0) .powerSet := by
  have e := RawBisimulation.equal_equivalence codes
  obtain ⟨r,hr,els⟩ := region
  apply RawPowerSet.at_cut codes (D 0)
    (fun {x z} hz xz => tr x z hz ⟨x,xz,e.refl x⟩)
  intro a ha
  have stable (x y : M.Carrier Kind.raw) (xy : EqAt M x y) :
      binaryValue M powerTest x a ↔ binaryValue M powerTest y a := by
    rw [powerTest_spec,powerTest_spec]
    exact forall_congr' (fun t => imp_congr (RawBisimulation.contains_congr codes (e.refl t) xy) Iff.rfl)
  obtain ⟨p,_,filtered⟩ := sep2 r hr powerTest a stable
  have pf (z) : ContainsAt M z p ↔ binaryValue M powerTest z a := by
    constructor
    · exact fun zp => ((filtered z).mp zp).2
    · intro test
      have subset := (powerTest_spec M z a).mp test
      let inZ := RawBisimulation.membershipPattern relation
      have bz (x) : binaryValue M inZ x z ↔ ContainsAt M x z := RawBisimulation.membershipPattern_spec ..
      obtain ⟨b,hb,selected⟩ := sep0 a ha inZ z
        (fun x y xy => (bz x).trans ((RawBisimulation.contains_congr codes xy (e.refl z)).trans (bz y).symm))
      have eq : EqAt M z b := by
        apply RawBisimulation.at_cut codes (fun _ => True) (fun _ _ => trivial) z trivial b trivial
        intro x _
        apply Iff.intro
        · intro xz
          exact (selected x).mpr ⟨subset x xz,(bz x).mpr xz⟩
        · exact fun xb => (bz x).mp ((selected x).mp xb).2
      exact (filtered z).mpr ⟨(RawBisimulation.contains_congr codes eq (e.refl r)).mpr ((els b).mpr hb),test⟩
  obtain ⟨b,hb,bs⟩ := close a ha ⟨p,pf⟩
  exact ⟨b,hb,fun x => (bs x).trans (powerTest_spec M x a)⟩

end LaverWA0.RawFiniteSetOperations

/-! Replay the finite proof in the calculus with graph-hypothesis elimination.
Ordinary scoped leaves, graph functionality, and finite tuple transfer use a
single chosen split and the same two outer declarations. -/
namespace LaverWA0.RawTakeEdgeReplay

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawRequest (Setup PathNames)
open RawSharedPath (theory)
open RawEventualStage (relation)

abbrev At (w : Setup) (N : Nat) (a : Sentence language) :=
  Proof theory (w.pathBook N) [] ((Setup.names N).formula (RawBisimulation.hereditary relation a))

noncomputable def premises {F K Γ} (s : PathNames F) (L : List (Sentence language))
    (given : ∀ a ∈ L, Proof theory K Γ (s.formula a)) :
    Proof theory K Γ (s.premises L) := by
  induction L with
  | nil => exact (.kernel (ScopeCollection.logic _ (fun _ _ => trivial)))
  | cons a as ih => exact .andI (given a (.head _)) (ih (fun t ht => given t (.tail _ ht)))

def closePath (w : Setup) (N : Nat) (p : Sentence language)
    (d : Proof theory (w.pathBook N) [] (Setup.goal N p)) : Proof theory [] [] p := by
  apply Proof.outer w.anchor w.lower w.lowerRelations
  apply Proof.outer (.fvar .here) w.upper w.upperRelations
  refine Proof.split (s := .fvar (.there .here)) (t := .fvar .here) ?_ (.head _) ?_ N d
  · exact .tail _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw))
        (show Record.outer (.fvar .here) ∈ w.firstBook from .head _)))
  · exact .tail _ (List.mem_append_left _ (.tail _ (.head _)))

/-- Close a shared path after instantiating the leaves of one mapped
finite proof. The caller chooses the interpretation of the stage atoms. -/
noncomputable def replayMapped (w : Setup) (n : Nat) (L : List (Sentence language))
    (interpret : Sentence language → Sentence language) (e : Sentence Item1SchemaChallenge.sig)
    (d : HilbertDerivation (FiniteProofSupport.listed (L.map interpret)) [] (NumericalEndpoint.translate e))
    (realise : ∀ a ∈ L, ∃ b ≥ n, ∀ N ≥ b, Nonempty (Proof theory (w.pathBook N) []
      ((Setup.names N).formula (interpret a)))) :
    (b : Nat) ×' (PLift (n ≤ b) × (∀ N ≥ b, Proof theory [] [] (NumericalEndpoint.translate e))) := by
  classical
  let family := RawEventualSupport.finiteThreshold L realise
  refine ⟨family.choose,⟨family.choose_spec.1⟩,fun N big => ?_⟩
  apply closePath w N
  apply Proof.impE (p := (Setup.names N).premises (L.map interpret))
  · exact (.kernel ((Setup.names N).dischargeImp (L.map interpret) e d _ (Setup.goal_spec N _)))
  · apply premises
    intro a mem
    apply Classical.choice
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact family.choose_spec.2 N big s hs

def canonical : Setup :=
  ⟨nu (.app (σ := language) .zero .nil),RawRussellCut.descriptor,.truth,
    [RawEventualCalibration.foreignMember,RawEventualHeredity.distinction,
     RawFiniteSetOperations.unionWitness,RawFiniteSetOperations.powerWitness],[]⟩

theorem unionRegistered : RawFiniteSetOperations.unionWitness ∈ canonical.lowerRelations :=
  .tail _ (.tail _ (.head _))
theorem powerRegistered : RawFiniteSetOperations.powerWitness ∈ canonical.lowerRelations :=
  .tail _ (.tail _ (.tail _ (.head _)))

end LaverWA0.RawTakeEdgeReplay

/-! Finite-proof extraction and numerical readback for the *same* extended
source type. Each missing leaf obligation concerns the actual finite
support extracted from the given proof. -/
namespace LaverWA0.RawTakeEdgeRequest

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness
open Item1SchemaChallenge (sig)

abbrev Closed (e : Sentence sig) :=
  ScopeCalculus.Proof RawSharedPath.theory [] [] (NumericalEndpoint.translate e)

end LaverWA0.RawTakeEdgeRequest

/-! Adjacent agreement as a finite sentence on the named path. -/
namespace LaverWA0.RawRepresentedGraph
open YesMetaZFC.Logic.FirstOrder CutoffCompactness CutoffReflection
private abbrev cutTerm (i : Nat) := CutoffCompactness.cutoff i
def agreementSentence {n} (i : Nat) (p : HF.Formula n) : Sentence language :=
  RawBisimulation.binary (CutoffReflection.agreementFormula p) (cutTerm i) (cutTerm (i+1))
theorem agreement_spec (M : Model) {n} (i : Nat) (p : HF.Formula n) :
    (agreementSentence i p).TrueIn M ↔ Agree M (point M i) (point M (i+1)) p :=
  (RawBisimulation.binary_spec ..).trans (CutoffReflection.agreement_spec ..)

end LaverWA0.RawRepresentedGraph

/-! Extract a finite numerical derivation using agreement only between
successive named cutoffs. This is the agreement used by the hereditary
union and by bounded Separation in the language with the embedding. -/
namespace LaverWA0.RawNamedStage
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness CutoffReflection HereditaryUnion
open RawRepresentedGraph (agreementSentence)
open PathRequirements (StageLaw)

/-- The quotient and arithmetic laws used in forming the Henkin model. -/
inductive BaseWith (numbers : Background) : Background where
  | structural {a} (h : RawBisimulation.Structural a) : BaseWith numbers a
  | functional : BaseWith numbers graphCongruence
  | moves : BaseWith numbers (Formula.neg (.rel .equivName (.cons (cutoff 0) (.cons (cutoff 1) .nil))))
  | classes {F} (p : OpenFormula language (.raw::F)) : BaseWith numbers (comprehension p)
  | sets (a : PureZFCore.Axiom) : BaseWith numbers (HereditaryModel.atBase (PureZFCore.sentence a))
  | numbers {a} (h : numbers a) : BaseWith numbers a

inductive Local (i : Nat) : Background where
  | stage {a} (h : StageLaw i a) : Local i a
  | restriction : Local i (PathSeparation.extensionalSmallClass i)
  | agreement {n} (p : HF.Formula n) : Local i (agreementSentence i p)

theorem nameLaws {numbers M} (path : PathModel (BaseWith numbers) Local M) : NameLaws M :=
  ⟨⟨path.background _ (.structural .refl),
    fun {x y} h => path.background _ (.structural .symm) y x h,
    fun {x y z} => path.background _ (.structural .trans) x y z⟩,
    fun {x x' y y'} => path.background _ (.structural .congr) x x' y y'⟩

/-- The Henkin quotient gives the set-theoretic reading at the first cut.
The proof of that reading uses no numerical calibration. -/
theorem setReading {numbers M} (path : PathModel (BaseWith numbers) Local M)
    (q : HF.Formula 0) (source : HilbertDerivation WholenessProof.ZFWA0 [] (WholenessProof.pureSentence q)) :
    (HereditaryModel.atBase q).TrueIn M := by
  let l := nameLaws path
  let g : GraphLaws M :=
    ⟨fun i => path.localAxioms i _ (.stage .total),
     fun {x x' y y'} => (graphCongruence_true M).mp (path.background _ .functional) x x' y y',
     fun p i => (PathRequirements.transfer_spec p i).mp (path.localAxioms i _ (.stage (.transfer p)))⟩
  have nest {i j : Nat} (ij : i ≤ j) : ∀ x, cut M i x → cut M j x := by
    induction ij with
    | refl => exact fun _ h => h
    | @step j _ ih => exact fun x h => path.localAxioms j _ (.stage .nested) x (ih x h)
  have agree (i : Nat) : Agreement M (cut M i) (cut M (i+1)) :=
    fun p => (RawRepresentedGraph.agreement_spec M i p).mp (path.localAxioms i _ (.agreement p))
  have regions : Regions M := {
    transitive := fun i {x a} => path.localAxioms i _ (.stage .transitive) x a
    represented := fun i => by
      obtain ⟨b,h,law⟩ := path.localAxioms i _ (.stage .region)
      exact ⟨⟨b,i+1,h⟩,fun x => law x.val⟩ }
  have classes {F} (p : OpenFormula language (.raw::F)) := path.background _ (.classes p)
  have restriction (i : Nat) := path.localAxioms i _ Local.restriction
  have baseTruth (p : HF.Formula 0) :
      (HereditaryModel.atBase p).TrueIn M ↔ Satisfies l p Fin.elim0 := by
    let ρ : Fin 0 → Name M := Fin.elim0
    have vals : (fun k => (ρ k).val) = Fin.elim0 := funext fun k => k.elim0
    have ids : obj l ∘ ρ = Fin.elim0 := funext fun k => k.elim0
    have h := quotient_truth l p ρ
    rw [vals,ids] at h
    exact (HereditaryModel.atBase_spec M p).trans ((union_agrees nest agree 0 p Fin.elim0
      (fun k => k.elim0)).trans h.symm)
  have sound : HereditaryModel.SatisfiesZFWA0 (member l) (j l g) :=
    ⟨fun a => (baseTruth _).mp (path.background _ (.sets a)),
     PathSeparation.pureSeparationExtensional l nest regions.transitive agree classes restriction,
     collection nest agree l regions,
     j_moves_cutoff l g path (path.background _ .moves),j_elementary nest agree l g,
     PathSeparation.boundedSeparationExtensional l g nest regions.transitive classes restriction⟩
  have inh : Nonempty (Object l) := ⟨obj l ⟨point M 0,1,(path.edges 0).1⟩⟩
  have pure := (WholenessProof.pureSentence_spec inh (member l) (j l g) _).mp
    (source.sound (WholenessProof.schemaSound inh _ _ sound) Env.empty)
  exact (baseTruth _).mpr pure

end LaverWA0.RawNamedStage

/-! Represent path domains and graph endpoints by equivalent names before
applying hereditary equality and membership. Both graph endpoints continue
to use the same graph key. -/
namespace LaverWA0.RawRepresentedPath

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawBisimulation (Pattern PairTest binary binaryValue read incidence)
open RawTakeEdgeReplay (At)
open RawRequest (Setup)
open RawEventualStage (relation)

private abbrev v {B : Ctx} {s : Kind} (i : Variable B s) : FirstOrder.Term language B [] s := .bvar i
private abbrev eqName {B} (x y : FirstOrder.Term language B [] .raw) : Formula language B [] :=
  .rel .equivName (.cons x (.cons y .nil))

/-- The cutoff remains the actual declared cutoff. The tested object can
use any one representative below it. -/
def smallPattern : Pattern := .existsE .raw (
  (Formula.rel .below (.cons (v .here) (.cons (v (.there (.there .here))) .nil)) : Formula language _ _).conj
    (eqName (v (.there .here)) (v .here)))

/-- Variables before binding the representatives are x, y, and the key. -/
def graphPattern : PairTest :=
  let v' := v (.here : Variable [Kind.raw,.raw,.raw,.raw,.cls] .raw)
  let u := v (.there .here : Variable [Kind.raw,.raw,.raw,.raw,.cls] .raw)
  let x := v (.there (.there .here) : Variable [Kind.raw,.raw,.raw,.raw,.cls] .raw)
  let y := v (.there (.there (.there .here)) : Variable [Kind.raw,.raw,.raw,.raw,.cls] .raw)
  let g := v (.there (.there (.there (.there .here))) : Variable [Kind.raw,.raw,.raw,.raw,.cls] .cls)
  .existsE .raw (.existsE .raw
    ((Formula.rel .graphAt (.cons g (.cons u (.cons v' .nil))) : Formula language _ _).conj
      ((eqName x u).conj (eqName y v'))))

def formula {B : Ctx} : Formula language B [] → Formula language B []
  | .rel .below (.cons x (.cons c .nil)) => binary smallPattern x c
  | .rel .graphAt (.cons g (.cons x (.cons y .nil))) => incidence graphPattern g x y
  | .rel .equivName a => .rel .equivName a
  | .rel .belongs a => .rel .belongs a
  | .rel .member a => .rel .member a
  | .equal x y => .equal x y
  | .falsum => .falsum
  | .truth => .truth
  | .neg p => .neg (formula p)
  | .imp p q => .imp (formula p) (formula q)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .forallE t p => .forallE t (formula p)
  | .existsE t p => .existsE t (formula p)

def model (M : Model) : Model where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp := M.funcInterp
  relInterp
    | .below, .cons x (.cons c .nil) => binaryValue M smallPattern x c
    | .graphAt, .cons g (.cons x (.cons y .nil)) => read M graphPattern g x y
    | .member, a => M.relInterp .member a
    | .equivName, a => M.relInterp .equivName a
    | .belongs, a => M.relInterp .belongs a

private def env {M : Model} {B F : Ctx} (η : Env M B F) : Env (model M) B F := ⟨η.boundVal,η.freeVal⟩

private theorem sameTerm {M : Model} {B F : Ctx} (η : Env M B F) {s} (t : FirstOrder.Term language B F s) :
    t.eval (env η) = t.eval η := by
  match t with
  | .bvar _ | .fvar _ | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil |
      .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.succ (.cons x .nil) =>
    exact congrArg (fun a => M.funcInterp .succ (.cons a .nil)) (sameTerm η x)
  | .app CutoffCompactness.Func.numeralName (.cons x .nil) =>
    exact congrArg (fun a => M.funcInterp .numeralName (.cons a .nil)) (sameTerm η x)
  | .app CutoffCompactness.Func.add (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun a b => M.funcInterp .add (.cons a (.cons b .nil))) (sameTerm η x) (sameTerm η y)
  | .app CutoffCompactness.Func.mul (.cons x (.cons y .nil)) =>
    exact congrArg₂ (fun a b => M.funcInterp .mul (.cons a (.cons b .nil))) (sameTerm η x) (sameTerm η y)
termination_by t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private theorem sameArgs {M : Model} {B F S : Ctx} (η : Env M B F) (args : Arguments language B F S) :
    args.eval (env η) = args.eval η := by
  match args with
  | .nil => rfl
  | .cons t ts => exact congrArg₂ Values.cons (sameTerm η t) (sameArgs η ts)

theorem formula_spec {M : Model} {B : Ctx} (p : Formula language B []) (η : Env M B []) :
    (formula p).satisfies η ↔ p.satisfies (env η) := by
  match p with
  | .rel .below (.cons x (.cons c .nil)) =>
    rw [formula,RawBisimulation.binary_spec]
    change _ ↔ binaryValue M smallPattern (x.eval (env η)) (c.eval (env η))
    rw [sameTerm,sameTerm]
  | .rel .graphAt (.cons g (.cons x (.cons y .nil))) =>
    rw [formula,RawBisimulation.incidence_spec]
    change _ ↔ read M graphPattern (g.eval (env η)) (x.eval (env η)) (y.eval (env η))
    rw [sameTerm,sameTerm,sameTerm]
  | .rel .equivName a | .rel .member a | .rel .belongs a =>
    rw [formula]; simp only [Formula.satisfies,sameArgs]; rfl
  | .equal x y => rw [formula]; exact Iff.of_eq (congrArg₂ Eq (sameTerm η x).symm (sameTerm η y).symm)
  | .truth | .falsum => rw [formula]; rfl
  | .neg p => rw [formula]; exact not_congr (formula_spec p η)
  | .imp p q => rw [formula]; exact imp_congr (formula_spec p η) (formula_spec q η)
  | .conj p q => rw [formula]; exact and_congr (formula_spec p η) (formula_spec q η)
  | .disj p q => rw [formula]; exact or_congr (formula_spec p η) (formula_spec q η)
  | .iff p q => rw [formula]; exact iff_congr (formula_spec p η) (formula_spec q η)
  | .forallE t p => rw [formula]; exact forall_congr' fun x => formula_spec p (η.pushBound x)
  | .existsE t p => rw [formula]; exact exists_congr fun x => formula_spec p (η.pushBound x)

theorem sentence_spec (M : Model) (p : Sentence language) : (formula p).TrueIn M ↔ p.TrueIn (model M) :=
  formula_spec p Env.empty

/-- The exact new hereditary leaf follows from literal downward closure at
the same stage. A newly declared empty name can use the numeral zero. -/
noncomputable def transitivityAt (w : Setup) (N i : Nat)
    (literal : Proof RawSharedPath.theory (w.pathBook N) [] ((Setup.names N).formula (RawFiniteSetOperations.transitive i))) :
    At w N (formula (RawFiniteSetOperations.transitive i)) := by
  apply Proof.impE (a := literal)
  apply RawRelationCodes.withCodes
  intro M η codes h
  let s := Setup.names N
  let Q := s.model M η.freeVal
  apply (s.sentence_spec ..).mpr
  apply (RawBisimulation.sentence_spec ..).mpr
  apply (sentence_spec ..).mpr
  exact RawCutTransitivity.representedCut_transitive (m := CutoffReflection.mem Q) (r := read Q relation)
    (D := CutoffReflection.cut Q i) codes ((s.sentence_spec η _).mp h)

end LaverWA0.RawRepresentedPath

/-! A graph edge in the quotient may use different representatives for
its two operands. Local totality and graph congruence align those choices
with the actual small names used to transport a formula. -/
namespace LaverWA0.RawRepresentedGraph
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (eqv mem cut graphAt)
open RawEventualStage (relation)
open RawRequest (Setup)
open RawTakeEdgeReplay (At)
open RawRepresentedPath (formula)
open HereditaryUnion (NameLaws)

abbrev Presented (w : Setup) (N : Nat) (p : Sentence language) := At w N (formula p)
private abbrev H (M : Model) := RawBisimulation.model M relation
private abbrev lifted (M : Model) := RawRepresentedPath.model M
private abbrev Codes (M : Model) := RawBisimulation.Codes (mem M) (RawBisimulation.read M relation)
private theorem laws (M : Model) (c : Codes M) : NameLaws (H M) :=
  ⟨RawBisimulation.equal_equivalence c,RawBisimulation.contains_congr c⟩

private theorem namedCodes {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (codes : Codes M) :
    Codes (s.model M η.freeVal) := by
  change RawBisimulation.Codes (mem M) (RawBisimulation.read (s.model M η.freeVal) relation)
  rw [RawEventualStage.readSame s M η.freeVal]
  exact codes

private theorem edgeRep (M : Model) (x y : M.Carrier Kind.raw) :
    graphAt (lifted M) x y ↔ ∃ u v, graphAt M u v ∧ eqv M x u ∧ eqv M y v := Iff.rfl
private theorem smallRep (M : Model) (i : Nat) (x : M.Carrier Kind.raw) :
    cut (lifted M) i x ↔ ∃ u, cut M i u ∧ eqv M x u := Iff.rfl

private theorem hereditary {F M} (s : RawRequest.PathNames F) (η : Env M [] F) (p : Sentence language) :
    (s.formula (RawBisimulation.hereditary relation p)).satisfies η ↔ p.TrueIn (H (s.model M η.freeVal)) :=
  (s.sentence_spec ..).trans (RawBisimulation.sentence_spec ..)
private theorem represented {F M} (s : RawRequest.PathNames F) (η : Env M [] F) (p : Sentence language) :
    (s.formula (RawBisimulation.hereditary relation (formula p))).satisfies η ↔ p.TrueIn (lifted (H (s.model M η.freeVal))) :=
  (hereditary ..).trans (RawRepresentedPath.sentence_spec ..)

noncomputable def structuralAt (w : Setup) (N : Nat) {a : Sentence language}
    (law : RawBisimulation.Structural a)
    (unbounded : a ≠ HereditaryModel.atBase (PureZFCore.sentence .extensionality)) : Presented w N a := by
  apply RawRelationCodes.withCodes
  intro M η codes
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let l := laws Q (namedCodes s η codes)
  apply (represented s η _).mpr
  cases law with
  | refl => exact l.equivalence.refl
  | symm =>
    change ∀ x y, eqv (H Q) y x → eqv (H Q) x y
    exact fun _ _ same => l.equivalence.symm same
  | trans =>
    change ∀ x y z, eqv (H Q) x y → eqv (H Q) y z → eqv (H Q) x z
    exact fun _ _ _ xy yz => l.equivalence.trans xy yz
  | congr =>
    change ∀ x x' y y', eqv (H Q) x x' → eqv (H Q) y y' → (mem (H Q) x y ↔ mem (H Q) x' y')
    exact fun _ _ _ _ xx yy => l.member xx yy
  | ext => exact False.elim (unbounded rfl)

noncomputable def nestingAt (w : Setup) (N : Nat) (i : Fin (N+1)) : Presented w N (RawRememberPath.nesting i) := by
  apply Proof.impE (a := RawRememberPath.nestingAt w N i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  let s := Setup.names N
  have old := (hereditary s η _).mp h
  apply (represented s η _).mpr
  rintro x ⟨u,small,same⟩
  exact ⟨u,old u small,same⟩

private abbrev Congruent (M : Model) := ∀ x y u v, eqv M x y → graphAt M x u → graphAt M y v → eqv M u v
private theorem align {M : Model} (l : NameLaws M) (functional : Congruent M) {x y u v}
    (edge : graphAt (lifted M) x y) (smallEdge : graphAt M u v) (same : eqv M x u) : eqv M y v := by
  obtain ⟨a,b,ab,xa,yb⟩ := (edgeRep ..).mp edge
  exact l.equivalence.trans yb (functional a u b v (l.equivalence.trans (l.equivalence.symm xa) same) ab smallEdge)

noncomputable def functionalityAt (w : Setup) (N : Nat) : Presented w N graphCongruence := by
  apply Proof.impE (a := RawTakeEdgeFunctionality.atPath w N)
  apply RawRelationCodes.withCodes
  intro M η codes h
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let l := laws Q (namedCodes s η codes)
  have f := (graphCongruence_true _).mp ((hereditary s η _).mp h)
  apply (represented s η _).mpr
  apply (graphCongruence_true _).mpr
  intro x y u v same first second
  change eqv (H Q) x y at same
  change eqv (H Q) u v
  obtain ⟨a,b,ab,ya,vb⟩ := (edgeRep (H Q) y v).mp second
  exact l.equivalence.trans (align l f first ab (l.equivalence.trans same ya)) (l.equivalence.symm vb)

noncomputable def fixesAt (w : Setup) (N : Nat) : Presented w N RawRememberPath.fixedness := by
  apply Proof.impE (a := RawRememberPath.fixesAt w N)
  apply Proof.impE (a := RawRememberPath.totalAt w N 0)
  apply Proof.impE (a := RawTakeEdgeFunctionality.atPath w N)
  apply RawRelationCodes.withCodes
  intro M η codes hf ht hx
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let l := laws Q (namedCodes s η codes)
  have f := (graphCongruence_true _).mp ((hereditary s η _).mp hf)
  have total := (hereditary s η _).mp ht
  have fix := (hereditary s η _).mp hx
  apply (represented s η _).mpr
  intro x y small edge
  obtain ⟨a,ha,xa⟩ := (smallRep ..).mp small
  obtain ⟨b,_,ab⟩ := total a ha
  exact l.equivalence.trans xa (l.equivalence.trans (fix a b ha ab) (l.equivalence.symm (align l f edge ab xa)))


end LaverWA0.RawRepresentedGraph

/-! Literal downward closure and class restriction at the first cutoff
propagate along the common finite path. At the reached cutoff, class
restriction operates on a small representative of its carrier. -/
namespace LaverWA0.RawRepresentedRestriction
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawRequest

abbrev Literal (w : Setup) (N : Nat) (p : Sentence language) :=
  Proof RawSharedPath.theory (w.pathBook N) [] ((Setup.names N).formula p)

/-- For a represented carrier a, first go to its literal representative u.
Use the same literal member z in both memberships at u and at the slice b.
Only the return to the caller changes carrier, using a ≈ u. -/
theorem sliceMember {V C : Type} {m : RawBisimulation.Bin V} {r : C → RawBisimulation.Bin V}
    (codes : RawBisimulation.Codes m r) (P : V → Prop) {a u b : V}
    (carrier : RawBisimulation.Equal m r a u)
    (literal : ∀ z, m z b ↔ m z u ∧ P z)
    (respects : ∀ x z, RawBisimulation.Contains m r x a → RawBisimulation.Contains m r z a →
      RawBisimulation.Equal m r x z → (P x ↔ P z)) (x : V) :
    RawBisimulation.Contains m r x b ↔ RawBisimulation.Contains m r x a ∧ P x := by
  let e := RawBisimulation.equal_equivalence codes
  have same (v) := RawBisimulation.contains_congr codes (e.refl v) carrier
  constructor
  · rintro ⟨z,zb,xz⟩
    obtain ⟨zu,pz⟩ := (literal z).mp zb
    have xa := (same x).mpr ⟨z,zu,xz⟩
    have za := (same z).mpr ⟨z,zu,e.refl z⟩
    exact ⟨xa,(respects x z xa za xz).mpr pz⟩
  · rintro ⟨xa,px⟩
    obtain ⟨z,zu,xz⟩ := (same x).mp xa
    have za := (same z).mpr ⟨z,zu,e.refl z⟩
    exact ⟨z,(literal z).mpr ⟨zu,(respects x z xa za xz).mp px⟩,xz⟩

end LaverWA0.RawRepresentedRestriction

/-! Literal descent inside a cutoff follows by composing the bound stored
with a membership proof and the bound of its carrier. -/
namespace LaverWA0.RawLiteralDownward

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawFiniteSetOperations (transitive)
open RawRepresentedRestriction (Literal)

def memberBelow {T F} {K : Book F} {Γ : Assumptions F} {u a c : Raw F}
    (mem : Proof T K Γ (member u a)) (small : Proof T K Γ (below a c)) :
    Proof T K Γ (below u c) :=
  .impE (.impE (.belowTrans u a c) (.impE (.rawSmall u a) mem)) small

private abbrev old {F} (x : Raw F) := x.weakenFree Kind.raw
private abbrev a {F} : Raw (.raw :: F) := .fvar .here
private abbrev u {F} : Raw (.raw :: .raw :: F) := .fvar (.there .here)
private abbrev law {F} (c : Raw F) : Form F :=
  (((below a (old (old c))).imp ((member u a).imp (below u (old (old c))))).forallFreeTop Kind.raw).forallFreeTop Kind.raw

private def anyCut {T F} {K : Book F} {Γ : Assumptions F} (c : Raw F) :
    Proof T K Γ (law c) := by
  apply Proof.allI
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  exact memberBelow ((.hypothesis (.head _))) ((.hypothesis (.tail _ (.head _))))

/-- The named literal stage follows for each projection of the current
path, including its first cutoff, in that very same scope. -/
noncomputable def atNode (w : Setup) (N i : Nat) : Literal w N (transitive i) := by
  let c := RawRememberPath.pt N i
  apply Proof.impE (a := anyCut (T := RawSharedPath.theory) (K := w.pathBook N) (Γ := []) c)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  apply ((Setup.names N).sentence_spec η _).mpr
  intro x y small mem
  have hxy := (Formula.satisfies_forallFreeTop _ _).mp ((Formula.satisfies_forallFreeTop η _).mp h x) y
  change CutoffReflection.below M y ((old (old c)).eval ((η.pushFree x).pushFree y)) →
    CutoffReflection.mem M x y → CutoffReflection.below M x ((old (old c)).eval ((η.pushFree x).pushFree y)) at hxy
  exact hxy small mem

end LaverWA0.RawLiteralDownward

/-! Eliminate hereditary membership at a small carrier by exposing its
actual member. The smallness mark issued to a child is for that member. -/
namespace LaverWA0.RawMemberRepresentative
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawBisimulation (Contains read)
open RawEventualHeredity (relation)

/-- The public membership formula itself, used on arbitrary free operands. -/
def quotientMember {F : Ctx} (u a : Raw F) : Form F :=
  (RawBisimulation.membershipPattern relation).substitute (.map
    (VariableSubstitution.cons u (VariableSubstitution.cons a VariableSubstitution.empty)) VariableSubstitution.empty)

theorem quotientMember_spec {F} {M : Model} (η : Env M [] F) (u a : Raw F) :
    (quotientMember u a).satisfies η ↔ Contains (CutoffReflection.mem M) (read M relation) (u.eval η) (a.eval η) := by
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.trans _ (RawBisimulation.membershipPattern_spec M relation (u.eval η) (a.eval η))
  apply Iff.of_eq
  apply congrArg (fun e => (RawBisimulation.membershipPattern relation).satisfies e)
  exact Env.ext (fun i => by cases i with | here => rfl | there j => cases j with | here => rfl | there k => cases k)
    (fun i => nomatch i)

end LaverWA0.RawMemberRepresentative

/-! Form a class slice of an arbitrary small carrier by nesting above
that carrier in the terminal declaration. The literal membership rule
removes the guard of the nested descriptor. Move the whole sentence,
including its bound class, to earlier adjacent pairs of the same path. -/
namespace LaverWA0.RawLiteralRestriction
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawRememberPath (pt)

private abbrev top {F : Ctx} : Raw (.raw::F) := .fvar .here
private abbrev wk {F s} (t : Expr F s) := t.weakenFree Kind.raw
private abbrev lastCut : Raw [.raw,.raw] := .fvar (.there .here)
private abbrev twice {F} (x : Raw F) := (wk x).weakenFree Kind.cls
private abbrev input {F : Ctx} : Raw (.cls::.raw::F) := .fvar (.there .here)
private abbrev group {F : Ctx} : Cls (.cls::.raw::F) := .fvar .here
private abbrev inClass {F} (x : Raw F) (C : Cls F) : Form F := .rel .belongs (.cons x (.cons C .nil))

private def desc {F : Ctx} : Desc (.cls::.raw::F) :=
  (Formula.rel .member (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil)) : Formula language _ _).conj
    (.rel .belongs (.cons (.bvar .here) (.cons (.fvar .here) .nil)))

private def result {F : Ctx} (hi : Raw F) : Form (.cls::.raw::F) :=
  ((below top (wk (twice hi))).conj
    (((member top (wk top)).iff ((member top (wk (wk input))).conj (inClass top (wk (wk group))))).forallFreeTop Kind.raw)).existsFreeTop Kind.raw

private theorem result_spec {M : Model} {F : Ctx} (η : Env M [] (.cls::.raw::F)) (hi : Raw F) :
    (result hi).satisfies η ↔ ∃ b, CutoffReflection.below M b ((twice hi).eval η) ∧ ∀ z,
      CutoffReflection.mem M z b ↔ CutoffReflection.mem M z (input.eval η) ∧ PathSeparation.belongs M z (group.eval η) := by
  apply (Formula.satisfies_existsFreeTop ..).trans
  apply exists_congr; intro b
  apply and_congr
  · change CutoffReflection.below M b ((wk (twice hi)).eval _) ↔ _
    rw [Term.eval_weakenFree]
  · apply (Formula.satisfies_forallFreeTop ..).trans
    apply forall_congr'; intro z
    change (CutoffReflection.mem M z ((wk top).eval _) ↔ CutoffReflection.mem M z ((wk (wk input)).eval _) ∧
      PathSeparation.belongs M z ((wk (wk group)).eval _)) ↔ _
    simp only [wk,Term.eval_weakenFree]
    rfl

private noncomputable def slice {T F} {K : Book (.cls::.raw::F)} {Γ : Assumptions (.cls::.raw::F)}
    {D : Desc (.cls::.raw::F)} {hi : Raw F} (decl : Record.declaration (twice hi) D ∈ K)
    (paid : Record.small input (twice hi) ∈ K) : Proof T K Γ (result hi) := by
  apply Proof.nested decl paid desc []
  unfold result
  let prop : Form (.raw::.cls::.raw::F) := (below top (wk (twice hi))).conj
    (((member top (wk top)).iff ((member top (wk (wk input))).conj (inClass top (wk (wk group))))).forallFreeTop Kind.raw)
  apply Proof.impE (p := prop)
  · exact (.impI (existsNewest (.hypothesis (.head _))))
  apply Proof.andI
  · exact (.small (.head _))
  apply Proof.allI
  let b := wk (top (F := .cls::.raw::F))
  let a := wk (wk (input (F := F)))
  let C := wk (wk (group (F := F)))
  let z := top (F := .raw::.cls::.raw::F)
  have declared := (Proof.descriptor (T := T) (Γ := liftHyps Kind.raw (liftHyps Kind.raw Γ))
      (K := liftBook .raw (.small top (wk (twice hi)) :: declare K input desc []))
      (c := b) (D := (desc (F := F)).weakenFree Kind.raw |>.weakenFree Kind.raw) (.tail _ (.head _)) z)
  have anchor : Proof T _ (liftHyps Kind.raw (liftHyps Kind.raw Γ)) (below a b) :=
    (.small (K := liftBook .raw (.small top (wk (twice hi)) :: declare K input desc []))
      (.tail _ (.tail _ (.head _))))
  apply Proof.impE (a := declared)
  apply Proof.impE (a := anchor)
  apply Proof.impE (a := Proof.rawSmall z a)
  apply Proof.impE (a := Proof.belowTrans z a b)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η tr sm ab stored
  change (CutoffReflection.mem M (z.eval η) (b.eval η) ↔ CutoffReflection.below M (z.eval η) (b.eval η) ∧
    (CutoffReflection.mem M (z.eval η) (a.eval η) ∧ PathSeparation.belongs M (z.eval η) (C.eval η))) at stored
  exact stored.trans ⟨And.right,fun h => ⟨tr (sm h.1) ab,h⟩⟩

private theorem law_spec {M : Model} {F} (η : Env M [] F) (lo hi : Raw F) :
    (RawTerminalRestriction.classLaw lo hi).satisfies η ↔ ∀ a, CutoffReflection.below M a (lo.eval η) →
      ∀ C : M.Carrier Kind.cls, ∃ b, CutoffReflection.below M b (hi.eval η) ∧
        ∀ z, CutoffReflection.mem M z b ↔ CutoffReflection.mem M z a ∧ PathSeparation.belongs M z C := by
  apply (Formula.satisfies_substituteFree ..).trans
  rfl

/-- Both the set and the class are chosen after the terminal cutoff was declared. -/
noncomputable def last {T F} {K : Book F} {Γ : Assumptions F} {lo hi : Raw F} {D : Desc F}
    (decl : Record.declaration hi D ∈ K) (anchor : Record.small lo hi ∈ K) :
    Proof T K Γ (RawTerminalRestriction.classLaw lo hi) := by
  let Γ' := liftHyps .cls (below top (wk lo) :: liftHyps .raw Γ)
  let K' := liftBook .cls (liftBook .raw K)
  let key : VariableRenaming F (.raw::F) := VariableRenaming.weaken Kind.raw
  let key' : VariableRenaming (Kind.raw::F) (.cls::.raw::F) := VariableRenaming.weaken Kind.cls
  have kept := List.mem_map_of_mem (f := Record.rename key') (List.mem_map_of_mem (f := Record.rename key) decl)
  have marked := List.mem_map_of_mem (f := Record.rename key') (List.mem_map_of_mem (f := Record.rename key) anchor)
  have smallAt : Proof T K' Γ' (below input (twice hi)) := by
    apply Proof.impE (Proof.impE (Proof.belowTrans input (twice lo) (twice hi))
      ((.hypothesis (.head _))))
    exact (.small marked)
  have inner : Proof T K' Γ' (result hi) := by
    apply Proof.impE (a := smallAt)
    apply Proof.impI
    apply Proof.remember (.head _)
    exact slice (.tail _ kept) (.head _)
  let body : Form F := (((below top (wk lo)).imp ((result hi).forallFreeTop Kind.cls)).forallFreeTop Kind.raw)
  have all : Proof T K Γ body := .allI (.impI (.allI inner))
  apply Proof.impE (a := all)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  apply (law_spec η lo hi).mpr
  intro a small C
  have h' := (Formula.satisfies_forallFreeTop η _).mp h a
  have lo' : (below top (wk lo)).satisfies (η.pushFree a) := by
    change CutoffReflection.below M a ((wk lo).eval _)
    rwa [Term.eval_weakenFree]
  have vals := (result_spec ((η.pushFree a).pushFree C) hi).mp ((Formula.satisfies_forallFreeTop _ _).mp (h' lo') C)
  let η' : Env M [] (.cls::.raw::F) := (η.pushFree (sort := Kind.raw) a).pushFree (sort := Kind.cls) C
  have aIs : input.eval η' = a := rfl
  have cIs : group.eval η' = C := rfl
  rw [aIs,cIs] at vals
  simpa only [twice,wk,Term.eval_weakenFree] using vals

private abbrev retainedDescriptor (w : Setup) (N : Nat) : Desc (splitScope [.raw,.raw] (N+1)) :=
  ((w.lower.weakenFree Kind.raw).weakenFree Kind.raw).renameFree (oldRef (N+1))

private theorem terminalDecl (w : Setup) (N : Nat) :
    Record.declaration (pt N (N+1)) (retainedDescriptor w N) ∈ w.pathBook N := by
  let ρ : VariableRenaming [Kind.raw] [.raw,.raw] := VariableRenaming.weaken Kind.raw
  have original : Record.declaration top (w.lower.weakenFree Kind.raw) ∈ w.firstBook := .tail _ (.head _)
  have two : (Record.declaration top (w.lower.weakenFree Kind.raw)).rename ρ ∈ w.secondBook :=
    .tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (f := Record.rename ρ) original))))
  have three := List.mem_map_of_mem (f := Record.rename (oldRef (N+1))) two
  have address : pt N (N+1) = lastCut.renameFree (oldRef (N+1)) := by simp [pt,Setup.names,lastCut]; rfl
  rw [address]
  unfold Setup.pathBook splitBook
  simp only [List.mem_cons,List.mem_append]
  exact Or.inr three

/-- Literal separation holds at every adjacent pair of this one split, for
every lower descriptor. The backward move binds the class inside the law. -/
noncomputable def atNode (w : Setup) (N : Nat) (i : Fin (N+1)) :
    RawRepresentedRestriction.Literal w N (PathSeparation.smallClass i) := by
  let clause (j : Fin (N+1)) := RawTerminalRestriction.classLaw (pt N j) (pt N (j+1))
  have start (j : Fin (N+1)) : Proof RawSharedPath.theory (w.pathBook N) [] (clause j) := by
    induction j using Fin.reverseInduction with
    | last =>
      apply last (terminalDecl w N)
      change Record.small (pt N N) (pt N (N+1)) ∈ w.pathBook N
      simp only [pt,Setup.names,Setup.pathBook,splitBook,List.mem_cons,List.mem_append,List.mem_ofFn]
      have hn : N < N+1 := Nat.lt_succ_self _
      simp only [dif_pos hn,lt_irrefl]
      left; left; right
      refine ⟨Fin.last N,?_⟩
      simp
      exact ⟨rfl,rfl⟩
    | cast j next =>
      apply Proof.impE (a := next)
      apply Proof.impI
      exact RawTerminalRestriction.earlier (RawRememberPath.pointEdge w N j.castSucc)
        (RawRememberPath.pointEdge w N j.succ) (.hypothesis (.head _))
  apply Proof.impE (a := start i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  exact ((Setup.names N).sentence_spec ..).mpr ((PathSeparation.smallClass_spec ..).mpr ((law_spec ..).mp h))

end LaverWA0.RawLiteralRestriction

/-! Set witnesses in the finite reinterpretation. Smallness of a quotient
object means that it has a small representative. The Russell cutoff
itself represents this region. The registered Union and Power Set
searches can run on any small representative of their input. -/
namespace LaverWA0.RawRepresentedSets

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (mem eqv cut)
open RawBisimulation (Codes read)
open RawRequest (Setup)
open RawRepresentedPath (model)
open RawFiniteSetOperations (EqAt)
open RawEventualStage (relation)

private abbrev Frame {M : Model} {F : Ctx} (s : RawRequest.PathNames F) (η : Env M [] F) :=
  model (RawBisimulation.model (s.model M η.freeVal) relation)

private abbrev Domain {M : Model} {F : Ctx} (s : RawRequest.PathNames F) (η : Env M [] F) := cut (Frame s η)

theorem localizes {M N} (η : Env M [] (splitScope [.raw,.raw] (N+1)))
    (test : RawBisimulation.Pattern) (stable : ∀ x a b, EqAt M a b → (RawBisimulation.binaryValue M test x a ↔ RawBisimulation.binaryValue M test x b))
    (codes : Codes (mem M) (read M relation))
    (onSmall : RawFiniteSetOperations.Localizes M (cut ((Setup.names N).model M η.freeVal) 0) test) :
    RawFiniteSetOperations.Localizes M (Domain (Setup.names N) η 0) test := by
  let s := Setup.names N
  let H := RawBisimulation.model (s.model M η.freeVal) relation
  have equiv := RawBisimulation.equal_equivalence codes
  intro a ha global
  obtain ⟨a',small,eq⟩ := ha
  change eqv H a a' at eq
  rw [RawFiniteSetOperations.eqRead s η] at eq
  obtain ⟨u,h⟩ := global
  obtain ⟨b,smallB,law⟩ := onSmall a' small ⟨u,fun x => (h x).trans (stable x a a' eq)⟩
  refine ⟨b,⟨b,smallB,?_⟩,fun x => (law x).trans (stable x a a' eq).symm⟩
  change eqv H b b
  rw [RawFiniteSetOperations.eqRead s η]
  exact equiv.refl b

end LaverWA0.RawRepresentedSets
