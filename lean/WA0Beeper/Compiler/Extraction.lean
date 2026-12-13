import WA0Beeper.Compiler.ArithmeticGraphs

/-! Extract the first witness inside the calibrated arithmetic cut.
Retain its cut membership throughout the shared-path proof. After the
path closes, project the numerical evidence at that same witness. -/
namespace LaverWA0.RawNumericalWitnessRequest
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (reduct translate)

private abbrev matrix (p : Formula sig [N] []) : Formula language [Kind.num] [] := translate p

/-- The first predicate of the compactness conclusion refers to the
actual stage's cutoff, so it must be interpreted before closing the path. -/
def stageGoal (p : Formula sig [N] []) : Sentence language :=
  .existsE .num ((RawCutNumericalLaws.inside (.bvar .here)).conj (matrix p))

def rawGoal (p : Formula sig [N] []) : Sentence language :=
  (RawNumericalWitness.inside.conj (@Formula.openBoundTop language [] Kind.num (matrix p))).existsFreeTop .num

private theorem numerical_spec (M : Model) (p : Formula sig [N] []) (i : M.Carrier .num) :
    (matrix p).satisfies (@Env.pushBound language M [] [] Kind.num Env.empty i) ↔
      p.satisfies (@Env.pushBound sig (reduct M) [] [] N Env.empty i) := by
  apply (NumericalEndpoint.translate_spec p (@Env.pushBound language M [] [] Kind.num Env.empty i)).trans
  apply Iff.of_eq; apply congrArg (fun e => p.satisfies e)
  exact Env.ext (fun v => by cases v with | here => rfl | there v => cases v) (fun v => nomatch v)

private theorem supported {B F} (p : Formula sig B F) (hp : Item1IntrinsicArithmeticLeaves.Arithmetic p) :
    Arithmetic (translate p) := by
  induction p with
  | truth | falsum => trivial
  | rel => exact hp.elim
  | equal => cases hp; rfl
  | neg _ ih => exact ih hp
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | forallE s p ih | existsE s p ih => obtain ⟨rfl,proof⟩ := hp; exact ⟨rfl,ih proof⟩

/-- The existential witness here is a subtype of the ambient number sort.
Its first component is passed to the matrix, and its second component
supplies the cutoff fact in the finite proof. -/
noncomputable def finite (p : Formula sig [N] []) (shape : RawEndpoint.SigmaOne p)
    (source : RawEndpoint.SetProof (.existsE N p)) :
    (n : Nat) × HilbertDerivation (RawCutNumericalRequest.Stage n) [] (stageGoal p) := by
  apply CutoffCompactness.finiteProof
  intro M path
  let laws : Theory.Models M RawCutNumericalLaws.Law := fun a ha => path.background a (.numbers ha)
  let c := RawCutNumericalRequest.initialCut laws
  have names := RawNamedStage.nameLaws path
  let cutNames : HereditaryUnion.NameLaws c.model := ⟨names.equivalence,names.member⟩
  let q := SetArithmetic.sentence ArithmeticPath.canonical (.existsE N p)
  have setTrue : (HereditaryModel.atBase q).TrueIn c.model :=
    (HereditaryModel.atBase_spec c.model q).mpr ((HereditaryModel.atBase_spec M q).mp
      (RawNamedStage.setReading path q source))
  have src := (ArithmeticPath.sentence_agrees cutNames (RawCutNumericalRequest.calibration laws)
    (.existsE N p) (RawEndpoint.SigmaOne.ex shape).arithmetic).mp setTrue
  obtain ⟨i,hp⟩ := (NumericalEndpoint.sentence_spec _ _).mp src
  refine ⟨i.val,i.property,(numerical_spec M p i.val).mpr ?_⟩
  have out := RawNumericalCutAbsoluteness.sigmaUp (fun a h => laws a (.pa h)) c shape
    (@Env.pushBound sig (reduct c.model) [] [] N Env.empty i) hp
  have same : RawNumericalCutAbsoluteness.extend c (@Env.pushBound sig (reduct c.model) [] [] N Env.empty i) =
      @Env.pushBound sig (reduct M) [] [] N Env.empty i.val := by
    exact Env.ext (fun v => by cases v with | here => rfl | there v => cases v) (fun v => nomatch v)
  exact same ▸ out

private theorem rawRead (M : Model) (p : Formula sig [N] []) : (rawGoal p).TrueIn M ↔
    ∃ i : M.Carrier .num, RawAccessibleNames.Accessible M (RawGuardedArithmetic.name M i) ∧
      (matrix p).satisfies (@Env.pushBound language M [] [] Kind.num Env.empty i) := by
  apply (Formula.satisfies_existsFreeTop ..).trans
  apply exists_congr; intro i
  exact and_congr (RawAccessibleNames.guard_spec ..) (RawNumericalCutLanguage.open_spec ..)

/-- Discharge the finite proof at the actual names of a single split.
The component referring to its first cutoff supplies H before that
cutoff's eigenvariable goes out of scope. -/
private noncomputable def inSplit (w : Setup) (n : Nat) (p : Formula sig [N] []) (shape : RawEndpoint.SigmaOne p)
    (L : List (Sentence language)) (d : HilbertDerivation (FiniteProofSupport.listed L) [] (stageGoal p))
    (haveLeaf : ∀ a ∈ L, RawHereditaryCutStage.At w n a) :
    Proof RawSharedPath.theory (w.pathBook n) [] (Setup.goal n (rawGoal p)) := by
  let s := Setup.names n
  let actual := L.map RawHereditaryTranslation.formula
  apply Proof.impE (p := s.premises actual)
  · apply Proof.kernel
    apply ScopeCollection.logic
    intro M η all
    let Q := s.model M η.freeVal
    let W := RawHereditaryTranslation.model Q
    have named := (s.premises_spec η actual).mp all
    have satisfied : Theory.Models W (FiniteProofSupport.listed L) :=
      fun a h => (RawHereditaryTranslation.sentence_spec Q a).mp (named _ (List.mem_map_of_mem h))
    obtain ⟨i,inside,yes⟩ := d.sound satisfied Env.empty
    apply Setup.goal_spec n
    apply (rawRead ..).mpr
    refine ⟨i,inside.1,?_⟩
    apply (RawScopedNumericalCut.paFormula s η (matrix p) (supported p shape.arithmetic)
      (@Env.pushBound language M [] [] Kind.num Env.empty i)).mp
    exact yes
  · apply RawTakeEdgeReplay.premises
    intro a h
    apply Classical.choice
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact ⟨haveLeaf b hb⟩

/-- A closed proof of the guarded existential, directly from the original
set proof and the shared-path realization of the finite stage leaves. -/
noncomputable def guarded (w : Setup) (p : Formula sig [N] []) (shape : RawEndpoint.SigmaOne p)
    (proof : RawEndpoint.SetProof (.existsE N p))
    (supply : ∀ {n a}, RawCutNumericalRequest.Stage n a → ∃ b ≥ n, ∀ j ≥ b,
      Nonempty (RawHereditaryCutStage.At w j a)) :
    Proof RawSharedPath.theory [] [] (rawGoal p) := by
  obtain ⟨n,src⟩ := finite p shape proof
  let supp := FiniteProofSupport.restrict src
  let enough := RawEventualSupport.finiteThreshold supp.leaves (fun a used => supply (supp.valid a used))
  let j := enough.choose
  exact RawTakeEdgeReplay.closePath w j _ (inSplit w j p shape supp.leaves supp.derivation
    (fun a used => (enough.choose_spec.2 j le_rfl a used).some))

end LaverWA0.RawNumericalWitnessRequest

/-! Finite-proof extraction on a shared path. A member of a quotient set
is placed below a cutoff using one of its literal representatives. -/
namespace LaverWA0.RawRepresentedRequest

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Item1SchemaChallenge (sig)

/- Replay for the previous interpretation of small names. -/
namespace Unguarded
open RawTakeEdgeReplay (canonical At)
open RawFiniteSetOperations (base transitive region)

end Unguarded

open RawHereditaryCut (canonical)
open RawHereditaryCutStage (At)
open RawFiniteSetOperations (base)

abbrev Eventually (n : Nat) (a : Sentence language) :=
  ∃ b ≥ n, ∀ N ≥ b, Nonempty (At canonical N a)

theorem leaves {n : Nat} {a : Sentence language} (occurs : RawCutNumericalRequest.Stage n a) : Eventually n a := by
  have baseLeaf (ax : PureZFCore.Axiom) : Eventually n (base ax) := by
    refine ⟨max n 2,Nat.le_max_left ..,fun N room => ?_⟩
    have big : 2 ≤ N := (Nat.le_max_right ..).trans room
    let down := RawGuardedPathLaws.transitivityAt canonical N 0
    let sliceAt := fun i (hi : i ≤ 2) => RawGuardedClasses.restrictionAt canonical N
      (⟨i,Nat.lt_succ_of_le (hi.trans big)⟩ : Fin (N+1))
    cases ax with
    | foundation => exact ⟨RawGuardedFoundation.atFirst canonical N⟩
    | pairing => exact ⟨RawGuardedBasicSets.pairingAt canonical N⟩
    | extensionality => exact ⟨RawGuardedBasicSets.extensionalityAt canonical N⟩
    | infinity => exact ⟨RawGuardedBasicSets.infinityAt canonical N⟩
    | union => exact ⟨RawGuardedSetOperations.unionAt canonical RawTakeEdgeReplay.unionRegistered N down
        (RawHereditaryCutStage.regionAt canonical rfl N 0) sliceAt⟩
    | powerSet => exact ⟨RawGuardedSetOperations.powerAt canonical RawTakeEdgeReplay.powerRegistered N down
        (RawHereditaryCutStage.regionAt canonical rfl N (⟨1,by omega⟩ : Fin (N+1))) sliceAt⟩
  rcases occurs with bg | ⟨i,hi,edge | localLaw⟩
  · cases bg with
    | structural law =>
      by_cases ext : a = base .extensionality
      · subst a; exact baseLeaf _
      · exact ⟨n,le_rfl,fun N _ => ⟨RawGuardedPathLaws.structuralAt canonical N law ext⟩⟩
    | functional => exact ⟨n,le_rfl,fun N _ => ⟨RawGuardedPathLaws.functionalityAt canonical N⟩⟩
    | moves => exact ⟨n,le_rfl,fun N _ => ⟨RawHereditaryCutStage.movesAt canonical rfl N⟩⟩
    | classes p => exact ⟨n,le_rfl,fun N _ => ⟨RawGuardedClasses.atPath canonical N p⟩⟩
    | numbers law =>
      have known {t} (d : ∀ N, At canonical N t) : Eventually n t := ⟨n,le_rfl,fun N _ => ⟨d N⟩⟩
      cases law with
      | pa h => exact known fun N => RawScopedNumericalCut.arithmeticAt canonical N h
      | starts => exact known (RawScopedNumericalCut.startsAt canonical)
      | advance => exact known (RawScopedNumericalCut.advanceAt canonical)
      | plus => exact known (RawScopedNumericalCut.plusAt canonical)
      | times => exact known (RawScopedNumericalCut.timesAt canonical)
      | initial => exact known (RawScopedNumericalCut.initialAt canonical)
      | injective => exact known (RawGuardedNumeralLaws.injectiveAt canonical)
      | domain => exact known (RawNaturalEquivalence.atFirst canonical)
      | zero => exact known (RawGuardedArithmetic.zeroAt canonical)
      | succ => exact known (RawGuardedNumeralLaws.successorAt canonical)
      | add => exact known fun N => (RawGuardedBinaryCalibration.atFirst canonical N).1
      | mul => exact known fun N => (RawGuardedBinaryCalibration.atFirst canonical N).2
    | sets ax => exact baseLeaf ax
  · subst a
    exact ⟨n,le_rfl,fun N hn => ⟨RawHereditaryCutStage.linkAt canonical rfl N ⟨i,by omega⟩⟩⟩
  · cases localLaw with
    | agreement p => exact ⟨n,le_rfl,fun N hn => ⟨RawGuardedPathLaws.agreementAt canonical N ⟨i,by omega⟩ p⟩⟩
    | restriction => exact ⟨n,le_rfl,fun N hn => ⟨RawGuardedClasses.restrictionAt canonical N ⟨i,by omega⟩⟩⟩
    | stage rule =>
      cases rule with
      | region => exact ⟨n,le_rfl,fun N hn => ⟨RawHereditaryCutStage.regionAt canonical rfl N ⟨i,by omega⟩⟩⟩
      | nested => exact ⟨n,le_rfl,fun N hn => ⟨RawGuardedPathLaws.nestingAt canonical N ⟨i,by omega⟩⟩⟩
      | total => exact ⟨n,le_rfl,fun N hn => ⟨RawGuardedPathLaws.totalAt canonical N ⟨i,by omega⟩⟩⟩
      | transitive => exact ⟨n,le_rfl,fun N _ => ⟨RawGuardedPathLaws.transitivityAt canonical N i⟩⟩
      | transfer p => exact ⟨n,le_rfl,fun N hn => ⟨RawGuardedPathLaws.transferAt canonical N ⟨i,by omega⟩ p⟩⟩

/-- The hereditary witness survives closing the whole shared split. -/
noncomputable def guardedWitness (p : Formula sig [Item1IntrinsicQuantified.N] []) (body : RawEndpoint.SigmaOne p)
    (proof : RawEndpoint.SetProof (.existsE Item1IntrinsicQuantified.N p)) :
    ScopeCalculus.Proof RawSharedPath.theory [] [] (RawNumericalWitnessRequest.rawGoal p) :=
  RawNumericalWitnessRequest.guarded canonical p body proof leaves

/-- At a leading numerical existential, project the matrix proof at the
returned numeral. The bounded base case also covers sentences with no
leading existential. All path leaves have been discharged. -/
noncomputable def closeSource (e : Sentence sig) (shape : RawEndpoint.SigmaOne e) (proof : RawEndpoint.SetProof e) :
    RawTakeEdgeRequest.Closed e := by
  classical
  by_cases leading : ∃ p : Formula sig [Item1IntrinsicQuantified.N] [],
      e = .existsE Item1IntrinsicQuantified.N p ∧ RawEndpoint.SigmaOne p
  · rw [leading.choose_spec.1] at proof ⊢
    exact RawNumericalWitness.endpoint _ (guardedWitness _ leading.choose_spec.2 proof)
  · obtain ⟨n,source⟩ := RawCutNumericalRequest.numericalProof e shape proof
    let finite := FiniteProofSupport.restrict source
    let replay := RawHereditaryTranslation.replay canonical n finite.leaves e finite.derivation
      (fun a used => leaves (finite.valid a used))
    exact replay.2.2 replay.1 le_rfl

end LaverWA0.RawRepresentedRequest
