import WA0Beeper.Compiler.Recursion
import WA0Beeper.Compiler.Heredity

/-! Accessibility of numeral names at the literal membership guard.
The number sort can be a nonstandard model of the arithmetic kernel. -/
namespace LaverWA0.RawGuardedArithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawAccessibleNames (Accessible InClass)
open RawNumeralTail (standard)

abbrev name (M : Model) (n : M.Carrier .num) := M.funcInterp .numeralName (.cons n .nil)
abbrev next (M : Model) (n : M.Carrier .num) := M.funcInterp .succ (.cons n .nil)
abbrev zero (M : Model) := M.funcInterp .zero .nil

abbrev Members (M : Model) := ∀ z n, CutoffReflection.mem M z (name M n) ↔
  ∃ i, z = name M i ∧ ScopeNumerals.Less M i n

variable {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (members : Members M)

include pa members in
theorem standardAccessible (n : Nat) : Accessible M (name M (standard M n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply RawAccessibleNames.introAccessible
    intro z hz
    obtain ⟨i,rfl,hi⟩ := (members z _).mp hz
    obtain ⟨j,hj,rfl⟩ := (RawNumeralTail.belowStandard pa i n).mp hi
    exact ih j hj

include members in
theorem smallerAccessible {T} (classes : Theory.Models M (WithComprehension T)) {m n}
    (h : Accessible M (name M n)) (lt : ScopeNumerals.Less M m n) : Accessible M (name M m) :=
  (RawAccessibleNames.unfoldGuard classes _).mp h _ ((members _ _).mpr ⟨m,rfl,lt⟩)

include pa members in
theorem successorAccessible {T} (classes : Theory.Models M (WithComprehension T)) (n) :
    Accessible M (name M (next M n)) ↔ Accessible M (name M n) := by
  constructor
  · intro h
    exact smallerAccessible members classes h ((ScopeInfinity.lessSucc pa n n).mpr (.inr rfl))
  · intro h
    apply RawAccessibleNames.introAccessible
    intro z hz
    obtain ⟨i,rfl,lt⟩ := (members _ _).mp hz
    rcases (ScopeInfinity.lessSucc pa _ _).mp lt with less | rfl
    · exact smallerAccessible members classes h less
    · exact h

include members in

/-- The cut H(ν(n)) supports induction for a numerical property whose
pullback to raw names has a class code. No field asserting induction for
raw or class predicates is used. -/
theorem cutInduction {P : M.Carrier .num → Prop}
    (represented : ∃ C, ∀ x, InClass M C x ↔ ∀ n, x = name M n → P n)
    (step : ∀ n, (∀ i, ScopeNumerals.Less M i n → P i) → P n) {n}
    (inside : Accessible M (name M n)) : P n := by
  obtain ⟨C,law⟩ := represented
  apply (law _).mp (inside C ?_) n rfl
  intro x prev
  apply (law x).mpr
  rintro i rfl
  apply step i
  intro j less
  exact (law _).mp (prev _ ((members _ _).mpr ⟨j,rfl,less⟩)) j rfl

private def skipRaw {F : Ctx} : VariableRenaming (.num::F) (.num::.raw::F) :=
  fun v => by cases v with | here => exact .here | there j => exact .there (.there j)

private def pullback {F} (p : Form (.num::F)) : Form (.raw::F) :=
  let n : Expr (.num::.raw::F) .num := .fvar .here
  let x : Raw (.num::.raw::F) := .fvar (.there .here)
  ((Formula.equal x (nu n)).imp (p.renameFree skipRaw)).forallFreeTop Kind.num

include pa members in

/-- Ordinary successor induction on the hereditary numerical cut, for any
formula in the full language with arbitrary captured parameters. -/
theorem formulaInduction {F T} (classes : Theory.Models M (WithComprehension T)) (η : Env M [] F)
    (p : Form (.num::F)) {P : M.Carrier .num → Prop}
    (means : ∀ i, p.satisfies (η.pushFree i) ↔ P i)
    (base : P (zero M)) (step : ∀ i, P i → P (next M i)) {n}
    (inside : Accessible M (name M n)) : P n := by
  obtain ⟨C,law⟩ := classOfFormula (pullback p) (classes _ (.classOf _)) η
  refine cutInduction members ⟨C,?_⟩ ?_ inside
  · intro x
    apply (law x).trans
    apply (Formula.satisfies_forallFreeTop ..).trans
    apply forall_congr'; intro i
    apply imp_congr Iff.rfl
    apply (Formula.satisfies_rename _ (.free skipRaw) p).trans
    apply Iff.trans _ (means i)
    apply Iff.of_eq; apply congrArg (fun e => p.satisfies e)
    exact Env.ext (fun v => nomatch v) (fun v => by cases v <;> rfl)
  · intro i before
    rcases pa _ .predecessor i with hz | ⟨j,hs⟩
    · change i = zero M at hz
      exact hz ▸ base
    · change i = next M j at hs
      exact hs ▸ step j (before j (hs ▸ (ScopeInfinity.lessSucc pa j j).mpr (.inr rfl)))

private abbrev bin {M : Model} := RawRecursionGraphs.value M

private def arithmeticGuard (op : RawRecursionGraphs.Operation) : Form [.num,.num] :=
  let args : Arguments language [] [.num,.num] [.num,.num] := .cons (.fvar (.there .here)) (.cons (.fvar .here) .nil)
  RawAccessibleNames.guard (nu (match op with
    | .add => .app (σ := language) .add args
    | .mul => .app (σ := language) .mul args))

include pa members in
theorem addClosed {T} (classes : Theory.Models M (WithComprehension T)) {x y}
    (hx : Accessible M (name M x)) (hy : Accessible M (name M y)) :
    Accessible M (name M (bin .add x y)) := by
  apply formulaInduction pa members classes ((Env.empty (M := M)).pushFree (sort := Kind.num) x)
    (arithmeticGuard .add) (P := fun i => Accessible M (name M (bin .add x i))) _ _ _ hy
  · intro i; exact RawAccessibleNames.guard_spec _ _
  · have eq : bin .add x (zero M) = x := pa _ .addZero x
    rw [eq]; exact hx
  · intro i ih
    have eq : bin .add x (next M i) = next M (bin .add x i) := pa _ .addSucc x i
    exact eq ▸ (successorAccessible pa members classes _).mpr ih

include pa members in
theorem mulClosed {T} (classes : Theory.Models M (WithComprehension T)) {x y}
    (hx : Accessible M (name M x)) (hy : Accessible M (name M y)) :
    Accessible M (name M (bin .mul x y)) := by
  apply formulaInduction pa members classes ((Env.empty (M := M)).pushFree (sort := Kind.num) x)
    (arithmeticGuard .mul) (P := fun i => Accessible M (name M (bin .mul x i))) _ _ _ hy
  · intro i; exact RawAccessibleNames.guard_spec _ _
  · have eq : bin .mul x (zero M) = zero M := pa _ .mulZero x
    rw [eq]; exact standardAccessible pa members 0
  · intro i ih
    have eq : bin .mul x (next M i) = bin .add (bin .mul x i) x := pa _ .mulSucc x i
    exact eq ▸ addClosed pa members classes ih hx

include pa members in

include pa members in

/-- One guarded numeral already suffices to reflect bisimilarity as
equality of indices, even when the second index was chosen outside the cut. -/
theorem numeralReflects {T} (classes : Theory.Models M (WithComprehension T))
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M RawEventualStage.relation))
    {n m} (hn : Accessible M (name M n)) (eq : RawAccessibleNames.Eqv M (name M n) (name M m)) :
    n = m := by
  have e := RawBisimulation.equal_equivalence codes
  have noloop := RawAccessibleNames.noSelf classes codes hn
  rcases RawTakeEdgeArithmetic.trichotomy pa n m with smaller | same | bigger
  · have nm : RawAccessibleNames.Mem M (name M n) (name M m) := ⟨_,(members _ _).mpr ⟨_,rfl,smaller⟩,e.refl _⟩
    exact (noloop ((RawBisimulation.contains_congr codes (e.refl _) eq).mpr nm)).elim
  · exact same
  · exact (noloop ⟨_,(members _ _).mpr ⟨_,rfl,bigger⟩,eq⟩).elim

/-- Zero has no literal members. In a downward-closed guarded cut, the
absence of internal members therefore characterizes its bisimilarity class. -/
theorem zeroCriterion {M : Model} {D : M.Carrier .raw → Prop}
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M RawEventualStage.relation))
    (down : ∀ x a, D a → CutoffReflection.mem M x a → D x)
    (inherit : ∀ a, Accessible M a → ∀ z, RawAccessibleNames.Mem M z a → Accessible M z)
    (empty : ∀ z, ¬ CutoffReflection.mem M z (name M (zero M)))
    {a} (ha : Accessible M a ∧ RawCutTransitivity.representedCut (CutoffReflection.mem M)
      (RawBisimulation.read M RawEventualStage.relation) D a) :
    (∀ z, (Accessible M z ∧ RawCutTransitivity.representedCut (CutoffReflection.mem M)
      (RawBisimulation.read M RawEventualStage.relation) D z) → ¬ RawAccessibleNames.Mem M z a) ↔
      RawAccessibleNames.Eqv M a (name M (zero M)) := by
  have e := RawBisimulation.equal_equivalence codes
  constructor
  · intro h
    apply RawBisimulation.equal_of_matches codes
    constructor
    · intro z za
      have here : RawAccessibleNames.Mem M z a := ⟨z,za,e.refl z⟩
      exact (h z ⟨inherit _ ha.1 _ here,RawCutTransitivity.representedCut_transitive codes down z a ha.2 here⟩ here).elim
    · intro z hz
      exact (empty z hz).elim
  · rintro h z _ member
    obtain ⟨w,hw,_⟩ := (RawBisimulation.contains_congr codes (e.refl z) h).mp member
    exact empty w hw

/-- The actual zero law for the guarded translation. It only refers to
the zero numeral, and needs no registration and no unguarded Foundation. -/
noncomputable def zeroAt (w : RawRequest.Setup) (N : Nat) :
    ScopeCalculus.Proof RawSharedPath.theory (w.pathBook N) []
      ((RawRequest.Setup.names N).formula (RawHereditaryTranslation.formula RawEventualCalibration.zero)) := by
  apply ScopeCalculus.Proof.impE (a := RawLiteralDownward.atNode w N 0)
  apply ScopeCalculus.Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes nums downward
  let names := RawRequest.Setup.names N
  let Q := names.model M η.freeVal
  have down := (names.sentence_spec η _).mp downward
  have members := (RawEventualStage.numeralSpec η).mp nums
  have pa : Theory.Models M ScopeArithmetic.PA := fun s hs => classes s (ScopeArithmetic.numberLeaf hs)
  have qCodes : RawBisimulation.Codes (CutoffReflection.mem Q) (RawBisimulation.read Q RawEventualStage.relation) := by
    change RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read (names.model M η.freeVal) _)
    rw [RawEventualStage.readSame]
    exact codes
  apply (names.sentence_spec η _).mpr
  apply (RawHereditaryTranslation.sentence_spec Q _).mpr
  apply (ArithmeticPath.zero_spec _).mpr
  intro a ha
  apply zeroCriterion (M := Q) (D := CutoffReflection.cut Q 0) qCodes (fun x v => down x v) _ _ ha
  · intro v hv z hz
    have eqn : RawAccessibleNames.Mem Q = RawAccessibleNames.Mem M := RawFiniteSetOperations.memRead names η
    have h := (congrFun (congrFun eqn z) v).mp hz
    exact (RawAccessibleNames.unfoldQuotient classes codes v).mp hv z h
  · intro z hz
    obtain ⟨k,_,less⟩ := (members z (zero M)).mp hz
    exact ScopeInfinity.lessZero pa k less

end LaverWA0.RawGuardedArithmetic

/-! Extensionality and Pairing on the accessible names represented at the
first cutoff of a shared path. -/
namespace LaverWA0.RawGuardedBasicSets

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)

abbrev At (w : Setup) (N : Nat) (ax : PureZFCore.Axiom) :=
  Proof RawSharedPath.theory (w.pathBook N) []
    ((Setup.names N).formula (RawHereditaryTranslation.formula (HereditaryModel.atBase (PureZFCore.sentence ax))))

noncomputable def extensionalityAt (w : Setup) (N : Nat) : At w N .extensionality := by
  apply RawGuardedFoundation.liftBase
  apply Proof.impE (a := RawLiteralDownward.atNode w N 0)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes downward
  apply (RawAccessibleNames.formula_spec ..).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  apply RawBisimulation.at_cut codes
  intro z a ha za
  exact ⟨(RawRequest.PathNames.sentence_spec ..).mp downward z a ha.1 za,
    (RawAccessibleNames.unfoldGuard classes a).mp ha.2 z za⟩

private theorem pairs_spec {M : Model} {F} (η : Env M [] F) (c : Raw F) :
    (ScopePath.atNode RawEventualHeredity.smallPairs c).satisfies η ↔
      ∀ x, CutoffReflection.below M x (c.eval η) → ∀ y, CutoffReflection.below M y (c.eval η) →
        ∃ p, CutoffReflection.below M p (c.eval η) ∧ ∀ z, CutoffReflection.mem M z p ↔ z = x ∨ z = y :=
  (Formula.satisfies_substituteFree ..).trans Iff.rfl

noncomputable def pairingAt (w : Setup) (N : Nat) : At w N .pairing := by
  apply RawGuardedFoundation.liftBase
  apply Proof.impE (a := RawMarkedPairing.atFirst (T := RawSharedPath.theory) w N)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η pairs
  have ps := (pairs_spec η _).mp pairs
  rw [RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η] at ps
  apply (RawAccessibleNames.formula_spec ..).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  intro x hx y hy
  obtain ⟨p,small,law⟩ := ps x hx.1 y hy.1
  have hp : RawAccessibleNames.Accessible M p := by
    apply RawAccessibleNames.introAccessible
    intro z zp
    rcases (law z).mp zp with rfl | rfl
    · exact hx.2
    · exact hy.2
  refine ⟨p,⟨small,hp⟩,fun z _ => ⟨?_,?_⟩⟩
  · rintro ⟨v,vp,same⟩
    rcases (law v).mp vp with rfl | rfl
    · exact Or.inl same
    · exact Or.inr same
  · rintro (left | right)
    · exact ⟨x,(law x).mpr (Or.inl rfl),left⟩
    · exact ⟨y,(law y).mpr (Or.inr rfl),right⟩

private abbrev number (M : Model) (n : M.Carrier .num) := M.funcInterp .numeralName (.cons n .nil)
private abbrev zero (M : Model) := M.funcInterp .zero .nil
private abbrev succ (M : Model) (n : M.Carrier .num) := M.funcInterp .succ (.cons n .nil)

/-- The same set used for Infinity has exactly the accessible numerals
as members, up to bisimilarity. The domain may use literal representatives
or their equivalence classes. -/
theorem omegaWitness {M : Model} (classes : Theory.Models M RawSharedPath.theory)
    (codes : RawBisimulation.Codes (CutoffReflection.mem M) (RawBisimulation.read M RawEventualStage.relation))
    (raw : RawGuardedArithmetic.Members M) (small D : M.Carrier .raw → Prop)
    (includeInCut : ∀ x, small x → RawAccessibleNames.Accessible M x → D x) (below : ∀ n, small (number M n))
    (slicesAt : ∀ C, ∃ o, small o ∧ ∀ z, CutoffReflection.mem M z o ↔
      (∃ n, z = number M n) ∧ RawAccessibleNames.InClass M C z) :
    ∃ o, D o ∧ (∀ x, RawAccessibleNames.Mem M x o ↔
      ∃ n, RawAccessibleNames.Accessible M (number M n) ∧ RawAccessibleNames.Eqv M x (number M n)) ∧
      VonNeumannArithmetic.InductiveAt (RawAccessibleNames.Eqv M) (RawAccessibleNames.Mem M) D o := by
  have pa : Theory.Models M ScopeArithmetic.PA := fun s hs => classes s (ScopeArithmetic.numberLeaf hs)
  obtain ⟨C,hC⟩ := classOfFormula (RawAccessibleNames.guard (.fvar (.here : Variable [Kind.raw] Kind.raw)))
    (classes _ (.classOf _)) Env.empty
  have accessible (x : M.Carrier .raw) : RawAccessibleNames.InClass M C x ↔
      RawAccessibleNames.Accessible M x := (hC x).trans (RawAccessibleNames.guard_spec ..)
  obtain ⟨ω,hω,el⟩ := slicesAt C
  have hω' := RawAccessibleNames.introAccessible M ω (fun z hz => (accessible z).mp ((el z).mp hz).2)
  have h0 := RawGuardedArithmetic.standardAccessible pa raw 0
  have hs := RawGuardedArithmetic.successorAccessible pa raw classes
  have e := RawBisimulation.equal_equivalence codes
  have containsNumeral (k) (hk : RawAccessibleNames.Accessible M (number M k)) :
      RawAccessibleNames.Mem M (number M k) ω :=
    ⟨_,(el _).mpr ⟨⟨k,rfl⟩,(accessible _).mpr hk⟩,e.refl _⟩
  have sat (v n) : RawAccessibleNames.Mem M v (number M n) ↔
      ∃ k, RawAccessibleNames.Eqv M v (number M k) ∧ ScopeNumerals.Less M k n := by
    constructor
    · rintro ⟨z,mem,vz⟩
      obtain ⟨k,rfl,less⟩ := (raw z n).mp mem
      exact ⟨k,vz,less⟩
    · rintro ⟨k,vk,less⟩
      exact ⟨_,(raw _ n).mpr ⟨k,rfl,less⟩,vk⟩
  refine ⟨ω,includeInCut _ hω hω',?_,⟨⟨number M (zero M),includeInCut _ (below _) h0,?_,containsNumeral _ h0⟩,?_⟩⟩
  · intro x
    constructor
    · rintro ⟨v,inside,same⟩
      obtain ⟨⟨n,rfl⟩,hn⟩ := (el v).mp inside
      exact ⟨n,(accessible _).mp hn,same⟩
    · rintro ⟨n,hn,same⟩
      exact ⟨_,(el _).mpr ⟨⟨n,rfl⟩,(accessible _).mpr hn⟩,same⟩
  · intro z _ hz
    obtain ⟨k,_,hk⟩ := (sat z _).mp hz
    exact ScopeInfinity.lessZero pa k hk
  · rintro x _ ⟨z,inside,xz⟩
    obtain ⟨⟨n,rfl⟩,hc⟩ := (el z).mp inside
    have hn := (hs n).mpr ((accessible _).mp hc)
    refine ⟨number M (succ M n),includeInCut _ (below _) hn,?_,containsNumeral _ hn⟩
    intro v _
    have changeRep : RawAccessibleNames.Mem M v x ↔ RawAccessibleNames.Mem M v (number M n) :=
      RawBisimulation.contains_congr codes (e.refl v) xz
    rw [changeRep,sat,sat]
    constructor
    · rintro ⟨k,vk,less⟩
      rcases (ScopeInfinity.lessSucc pa k n).mp less with h | rfl
      · exact Or.inl ⟨k,vk,h⟩
      · exact Or.inr (e.trans vk (e.symm xz))
    · rintro (⟨k,vk,less⟩ | vx)
      · exact ⟨k,vk,(ScopeInfinity.lessSucc pa k n).mpr (Or.inl less)⟩
      · exact ⟨n,e.trans vx xz,(ScopeInfinity.lessSucc pa n n).mpr (Or.inr rfl)⟩

/-- In a Henkin model even a nonstandard numeral can occur. Take as the
inductive set the accessible numeral names, a class closed under the
successor operation. Arithmetic induction with class parameters is unnecessary. -/
noncomputable def infinityAt (w : Setup) (N : Nat) : At w N .infinity := by
  apply RawGuardedFoundation.liftBase
  apply Proof.impE (a := (RawCutNumeralSubsets.atNode w N 0))
  apply Proof.impE (a := (w.numeralInside N))
  apply Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes members fits slices
  have raw := (RawEventualStage.numeralSpec η).mp members
  have below := ((Setup.names N).sentence_spec η Setup.firstNumeral).mp fits
  have slicesAt := (RawCutNumeralSubsets.spec η _).mp slices
  rw [RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η] at slicesAt
  let small := CutoffReflection.cut ((Setup.names N).model M η.freeVal) 0
  let D := fun x => small x ∧ RawAccessibleNames.Accessible M x
  obtain ⟨o,ho,_,⟨⟨z,hz,empty,zo⟩,step⟩⟩ := omegaWitness classes codes raw small D
    (fun _ h a => ⟨h,a⟩) below slicesAt
  apply (RawAccessibleNames.formula_spec ..).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  refine ⟨o,ho,⟨z,hz,zo,empty⟩,?_⟩
  intro x hx xo
  obtain ⟨y,hy,suc,yo⟩ := step x hx xo
  exact ⟨y,hy,yo,suc⟩

end LaverWA0.RawGuardedBasicSets

/-! Class comprehension translates its defining predicate in the current
path. A class slice of a hereditary set is hereditary again. -/
namespace LaverWA0.RawGuardedClasses
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawHereditaryCutStage (At)
open RawEventualLaws (classAt bindParams openBody bind_spec)
open RawHereditaryTranslation (formula)
open RawAccessibleNames (Accessible)
open CutoffReflection (mem)

noncomputable def atPath {F} (w : Setup) (N : Nat) (p : Form (.raw::F)) : At w N (comprehension p) := by
  let s := Setup.names N
  let pred := formula (bindParams p)
  apply Proof.impE (a := Proof.kernel (HilbertDerivation.theory_axiom (.classOf (openBody s pred))))
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η hc
  apply (s.sentence_spec ..).mpr
  apply (RawHereditaryTranslation.sentence_spec ..).mpr
  apply comprehension_of_classes
  intro ρ
  obtain ⟨C,law⟩ := classAt s pred η.freeVal ((Formula.satisfies_fromSentence ..).mp hc) ρ.freeVal
  refine ⟨C,fun x => (law x).trans ?_⟩
  exact (RawHereditaryTranslation.formula_spec ..).trans (bind_spec p _ _ (fun _ => rfl))

noncomputable def restrictionAt (w : Setup) (N : Nat) (i : Fin (N+1)) :
    At w N (PathSeparation.extensionalSmallClass i) := by
  apply ScopeCalculus.Proof.impE (a := RawLiteralRestriction.atNode w N i)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes literal
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let H := RawHereditaryTranslation.model Q
  have nc : RawBisimulation.Codes (mem Q) (RawBisimulation.read Q RawEventualStage.relation) := by
    rw [RawEventualStage.readSame]; exact codes
  let eqv := RawBisimulation.equal_equivalence nc
  apply (s.sentence_spec η _).mpr
  apply (RawHereditaryTranslation.sentence_spec ..).mpr
  apply (PathSeparation.extensionalSmallClass_spec H i).mpr
  rintro a ⟨ha,u,hu,same⟩ C respects
  obtain ⟨b,hb,filtered⟩ := (PathSeparation.smallClass_spec Q i).mp ((s.sentence_spec ..).mp literal) u hu C
  have uq : RawAccessibleNames.Eqv M a u := by
    change RawBisimulation.Equal (mem Q) (RawBisimulation.read Q _) a u at same
    rw [RawEventualStage.readSame] at same
    exact same
  have uH := (RawAccessibleNames.invariant classes codes uq).mp ha
  have bH : Accessible M b := RawAccessibleNames.introAccessible M b
    fun z zb => (RawAccessibleNames.unfoldGuard classes u).mp uH z ((filtered z).mp zb).1
  exact ⟨b,⟨bH,b,hb,eqv.refl b⟩,RawRepresentedRestriction.sliceMember nc
    (fun z => PathSeparation.belongs Q z C) same filtered respects⟩

end LaverWA0.RawGuardedClasses

/-! A registered union or power-set witness has accessible members. Thus
localizing it at the inherited cutoff gives a witness in the guarded cut. -/
namespace LaverWA0.RawGuardedSetOperations
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (mem cut)
open RawHereditaryCutStage (At)
open RawBisimulation (Codes read binaryValue Pattern)
open RawFiniteSetOperations (EqAt ContainsAt Localizes Filter region transitive base unionTest powerTest)
open RawRequest (Setup)
open RawAccessibleNames (Accessible)
open RawEventualStage (relation)

private abbrev World {M F} (s : RawRequest.PathNames F) (η : Env M [] F) :=
  RawHereditaryTranslation.model (s.model M η.freeVal)

private theorem meaning {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (a : Sentence language) :
    (s.formula (RawHereditaryTranslation.formula a)).satisfies η ↔ a.TrueIn (World s η) :=
  (s.sentence_spec ..).trans (RawHereditaryTranslation.sentence_spec ..)

private theorem filterSet {M F T} (s : RawRequest.PathNames F) (η : Env M [] F)
    (classes : Theory.Models M (WithComprehension T)) (i : Nat)
    (split : (PathSeparation.extensionalSmallClass i).TrueIn (World s η)) : Filter M (cut (World s η)) i := by
  have sep := (PathSeparation.extensionalSmallClass_spec _ _).mp split
  have hm : mem (World s η) = ContainsAt M := RawFiniteSetOperations.memRead s η
  have he : CutoffReflection.eqv (World s η) = EqAt M := RawFiniteSetOperations.eqRead s η
  rw [hm,he] at sep
  intro a ha test t respect
  obtain ⟨C,law⟩ := RawFiniteSetOperations.slice M classes test t
  obtain ⟨b,hb,bs⟩ := sep a ha C (fun x y _ _ xy => (law x).trans ((respect x y xy).trans (law y).symm))
  exact ⟨b,hb,fun x => (bs x).trans (and_congr Iff.rfl (law x))⟩

private theorem localizes {M N T} (η : Env M [] (splitScope [.raw,.raw] (N+1)))
    (classes : Theory.Models M (WithComprehension T)) (codes : Codes (mem M) (read M relation))
    (test : Pattern)
    (stable : ∀ x a b, EqAt M a b → (binaryValue M test x a ↔ binaryValue M test x b))
    (inherits : ∀ x a, Accessible M a → binaryValue M test x a → Accessible M x)
    (registered : Localizes M (cut ((Setup.names N).model M η.freeVal) 0) test) :
    Localizes M (cut (World (Setup.names N) η) 0) test := by
  intro a ha global
  obtain ⟨b,hb,law⟩ := RawRepresentedSets.localizes η test stable codes registered a ha.2 global
  have acc := (RawAccessibleNames.unfoldQuotient classes codes b).mpr fun x xb =>
    inherits x a ha.1 ((law x).mp xb)
  exact ⟨b,⟨acc,hb⟩,law⟩

private inductive Op | union | power
private def test : Op → Pattern | .union => unionTest | .power => powerTest
private def ax : Op → PureZFCore.Axiom | .union => .union | .power => .powerSet

private noncomputable def atFirst (op : Op) (w : Setup)
    (reg : RawFiniteSetOperations.witness (test op) ∈ w.lowerRelations) (N : Nat)
    (down : At w N (transitive 0)) (rep : At w N (region (match op with | .union => 0 | .power => 1)))
    (slices : ∀ i, i ≤ 2 → At w N (PathSeparation.extensionalSmallClass i)) : At w N (base (ax op)) := by
  apply ScopeCalculus.Proof.impE (a := down)
  apply ScopeCalculus.Proof.impE (a := rep)
  apply ScopeCalculus.Proof.impE (a := slices 0 (by decide))
  apply ScopeCalculus.Proof.impE (a := slices 1 (by decide))
  apply ScopeCalculus.Proof.impE (a := slices 2 (by decide))
  have core : transparent (RawFiniteSetOperations.witness (test op)) = true := by
    cases op <;> decide +kernel
  apply Proof.impE (a := RawTerminalCollection.atPoint (Γ := []) w _ reg core N 0)
  apply RawRelationCodes.withCodesOver
  intro M sat η codes loc s2 s1 s0 repH downH
  let s := Setup.names N
  let W := World s η
  have eqv := RawBisimulation.equal_equivalence codes
  have members : mem W = ContainsAt M := RawFiniteSetOperations.memRead s η
  have eqNames : CutoffReflection.eqv W = EqAt M := RawFiniteSetOperations.eqRead s η
  have down' : ∀ x a, cut W 0 a → mem W x a → cut W 0 x := (meaning s η _).mp downH
  rw [members] at down'
  apply (meaning s η _).mpr
  apply (HereditaryModel.atBase_spec W _).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  rw [members,eqNames]
  have hereditary := fun a => RawAccessibleNames.unfoldQuotient sat codes a
  cases op with
  | union =>
    have region' : ∃ r, cut W 1 r ∧ ∀ x, mem W x r ↔ cut W 0 x := (meaning s η _).mp repH
    rw [members] at region'
    apply RawFiniteSetOperations.unionOf codes (cut W) down' region' (filterSet s η sat 1 ((meaning ..).mp s1))
    apply localizes η sat codes unionTest _ _ (RawFiniteSetOperations.localize N η unionTest loc)
    · intro x a b ab
      simp only [RawFiniteSetOperations.unionTest_spec]
      exact exists_congr fun z => and_congr (RawBisimulation.contains_congr codes (eqv.refl z) ab) Iff.rfl
    · intro x a ha hit
      obtain ⟨z,za,xz⟩ := (RawFiniteSetOperations.unionTest_spec ..).mp hit
      exact (hereditary z).mp ((hereditary a).mp ha z za) x xz
  | power =>
    have region' : ∃ r, cut W 2 r ∧ ∀ x, mem W x r ↔ cut W 1 x := (meaning s η _).mp repH
    rw [members] at region'
    apply RawFiniteSetOperations.powerOf codes (cut W) down' region'
      (filterSet s η sat 0 ((meaning ..).mp s0)) (filterSet s η sat 2 ((meaning ..).mp s2))
    apply localizes η sat codes powerTest _ _ (RawFiniteSetOperations.localize N η powerTest loc)
    · intro x a b ab
      simp only [RawFiniteSetOperations.powerTest_spec,RawPowerSet.Subset]
      exact forall_congr' fun z => imp_congr Iff.rfl (RawBisimulation.contains_congr codes (eqv.refl z) ab)
    · intro x a ha hit
      exact (hereditary x).mpr fun z zx => (hereditary a).mp ha z ((RawFiniteSetOperations.powerTest_spec ..).mp hit z zx)

noncomputable def unionAt (w : Setup) (reg : RawFiniteSetOperations.unionWitness ∈ w.lowerRelations) (N : Nat)
    (down : At w N (transitive 0)) (rep : At w N (region 0))
    (slices : ∀ i, i ≤ 2 → At w N (PathSeparation.extensionalSmallClass i)) : At w N (base .union) :=
  atFirst .union w reg N down rep slices

noncomputable def powerAt (w : Setup) (reg : RawFiniteSetOperations.powerWitness ∈ w.lowerRelations) (N : Nat)
    (down : At w N (transitive 0)) (rep : At w N (region 1))
    (slices : ∀ i, i ≤ 2 → At w N (PathSeparation.extensionalSmallClass i)) : At w N (base .powerSet) :=
  atFirst .power w reg N down rep slices

end LaverWA0.RawGuardedSetOperations

/-! Structural path laws for the interpretation restricted to H. Graph
images retain accessibility by transporting its defining formula. -/
namespace LaverWA0.RawGuardedPathLaws
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawHereditaryCutStage (At)
open CutoffReflection (cut eqv graphAt point mem Eval)
open RawAccessibleNames (guard guard_spec Accessible Eqv)
open RawEventualStage (relation)

private abbrev newModel := RawHereditaryTranslation.model
private abbrev oldModel := RawHereditaryTranslation.ambient
private theorem meaning {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (a : Sentence language) :
    (s.formula (RawHereditaryTranslation.formula a)).satisfies η ↔ a.TrueIn (newModel (s.model M η.freeVal)) :=
  (s.sentence_spec ..).trans (RawHereditaryTranslation.sentence_spec ..)
private theorem previous {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (a : Sentence language) :
    (s.formula (RawBisimulation.hereditary relation (RawRepresentedPath.formula a))).satisfies η ↔
      a.TrueIn (oldModel (s.model M η.freeVal)) :=
  (s.sentence_spec ..).trans ((RawBisimulation.sentence_spec ..).trans (RawRepresentedPath.sentence_spec ..))
private abbrev Codes (M : Model) := RawBisimulation.Codes (mem M) (RawBisimulation.read M relation)

private theorem namedCodes {M F} (s : RawRequest.PathNames F) (η : Env M [] F) (h : Codes M) : Codes (s.model M η.freeVal) := by
  change RawBisimulation.Codes (mem M) (RawBisimulation.read (s.model M η.freeVal) relation)
  rw [RawEventualStage.readSame]; exact h

noncomputable def structuralAt (w : Setup) (N : Nat) {a : Sentence language} (law : RawBisimulation.Structural a)
    (nonExt : a ≠ HereditaryModel.atBase (PureZFCore.sentence .extensionality)) : At w N a := by
  apply Proof.impE (a := RawRepresentedGraph.structuralAt w N law nonExt)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η old
  let s := Setup.names N
  apply (meaning s η _).mpr
  have h := (previous s η _).mp old
  cases law with
  | refl | symm | trans | congr => exact h
  | ext => exact False.elim (nonExt rfl)

noncomputable def functionalityAt (w : Setup) (N : Nat) : At w N graphCongruence := by
  apply Proof.impE (a := RawRepresentedGraph.functionalityAt w N)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η old
  exact (meaning (Setup.names N) η _).mpr ((previous (Setup.names N) η _).mp old)

noncomputable def nestingAt (w : Setup) (N : Nat) (i : Fin (N+1)) : At w N (RawRememberPath.nesting i) := by
  apply Proof.impE (a := RawRepresentedGraph.nestingAt w N i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η old
  apply (meaning (Setup.names N) η _).mpr
  have h := (previous (Setup.names N) η _).mp old
  exact fun x hx => ⟨hx.1,h x hx.2⟩

noncomputable def transitivityAt (w : Setup) (N i : Nat) : At w N (RawFiniteSetOperations.transitive i) := by
  apply Proof.impE (a := RawRepresentedPath.transitivityAt w N i (RawLiteralDownward.atNode w N i))
  apply RawRelationCodes.withCodesOver
  intro M cls η codes old
  let s := Setup.names N
  apply (meaning s η _).mpr
  have original := (previous s η _).mp old
  intro x y small xy
  refine ⟨?_,original x y small.2 xy⟩
  change RawBisimulation.Contains (mem M) (RawBisimulation.read (s.model M η.freeVal) relation) x y at xy
  rw [RawEventualStage.readSame] at xy
  exact (RawAccessibleNames.unfoldQuotient cls codes y).mp small.1 x xy

private abbrev graphTerm (N : Nat) := (Setup.names N).graph
private abbrev varTerm {n} (i : Fin n) : Raw (ScopeTransfer.slots n) := .fvar (ScopeTransfer.slot n i)

private noncomputable def guardLaw (w : Setup) (N : Nat) :=
  RawTakeEdgeTuple.tupleLawAt (K := w.pathBook N) (T := RawSharedPath.theory) (Γ := []) (graphTerm N) (ScopeCalculus.ActiveKey.split w.secondBook _ N)
    (guard (varTerm (n := 1) 0)) (by decide +kernel)

private theorem guardMoves {M N} (η : Env M [] (splitScope [.raw,.raw] (N+1))) {x y : M.Carrier .raw}
    (edge : graphAt ((Setup.names N).model M η.freeVal) x y)
    (all : (RawTakeEdgeTuple.tupleLaw (graphTerm N) (guard (varTerm (n := 1) 0))).satisfies η) :
    Accessible M x ↔ Accessible M y := by
  obtain ⟨α,β,hα,hβ,moved⟩ := RawTakeEdgeTuple.useTupleLaw η (graphTerm N) _ (fun _ => x) (fun _ => y) (fun _ => edge) all
  have same := (guard_spec α _).symm.trans (moved.trans (guard_spec β _))
  change Accessible M (α.freeVal _) ↔ Accessible M (β.freeVal _) at same
  rw [hα,hβ] at same
  exact same

noncomputable def totalAt (w : Setup) (N : Nat) (i : Fin (N+1)) : At w N (RawRememberPath.total i) := by
  apply Proof.impE (a := guardLaw w N)
  apply Proof.impE (a := RawRememberPath.totalAt (T := RawSharedPath.theory) w N i)
  apply RawRelationCodes.withCodesOver
  intro M cls η codes raw moves
  let s := Setup.names N
  let Q := s.model M η.freeVal
  have before : ∀ u, cut Q i u → ∃ v, cut Q (i+1) v ∧ graphAt Q u v :=
    (RawBisimulation.sentence_spec ..).mp ((s.sentence_spec η _).mp raw)
  have e := RawBisimulation.equal_equivalence (namedCodes s η codes)
  apply (meaning s η _).mpr
  intro x ⟨hx,u,small,xu⟩
  obtain ⟨v,smallV,edge⟩ := before u small
  have ht : Eqv M x u := by
    change RawBisimulation.Equal (mem M) (RawBisimulation.read Q relation) x u at xu
    rwa [RawEventualStage.readSame] at xu
  have hu := (RawAccessibleNames.invariant cls codes ht).mp hx
  exact ⟨v,⟨(guardMoves η edge moves).mp hu,v,smallV,e.refl v⟩,u,v,edge,xu,e.refl v⟩

open ScopeTransfer (slots slot)
open CutoffReflection (below Agree Var)

private def openBound {n} (p : Formula language (slots n) []) : Form (slots n) :=
  p.substitute (.map (fun i => .fvar i) VariableSubstitution.empty)

private theorem openClear {n} (p : Formula language (slots n) []) : transparent (openBound p) = transparent p := by
  apply RawTerminalPull.clearFormula
  · intro _ i; exact .inr ⟨_,rfl⟩
  · intro _ i; cases i

private def toBound {n} {M : Model} (η : Env M [] (slots n)) : Env M (slots n) [] := ⟨η.freeVal, fun i => nomatch i⟩

private theorem openSpec {n} {M : Model} (η : Env M [] (slots n)) (p : Formula language (slots n) []) :
    (openBound p).satisfies η ↔ p.satisfies (toBound η) := by
  apply (Formula.satisfies_substitute η _ p).trans
  apply Iff.of_eq; apply congrArg (fun a => p.satisfies a)
  exact Env.ext (fun _ => rfl) (fun i => nomatch i)

private abbrev lowAtom {B} := @RawBisimulation.binary B (RawHereditaryTranslation.formula
  (.rel .below (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil))))
private abbrev eqAtom {B} := @RawBisimulation.binary B (RawBisimulation.equalityPattern relation)
private abbrev inAtom {B} := @RawBisimulation.binary B (RawBisimulation.membershipPattern relation)

private theorem cb {B} (p : RawBisimulation.Pattern) (x y : Var B) :
    transparent (RawBisimulation.binary p (.bvar x) (.bvar y)) = transparent p := by
  apply RawTerminalPull.clearFormula
  · intro _ i; cases i with | here => exact .inl ⟨_,rfl⟩ | there j => cases j with | here => exact .inl ⟨_,rfl⟩ | there k => cases k
  · intro _ i; cases i
private theorem lowClear {B} (x y : Var B) :
    transparent (lowAtom (.bvar x) (.bvar y)) = true := (cb _ _ _).trans (by decide +kernel : transparent _ = true)
private theorem eqClear {B} (x y : Var B) :
    transparent (eqAtom (.bvar x) (.bvar y)) = true := (cb _ _ _).trans (by decide +kernel : transparent _ = true)
private theorem inClear {B} (x y : Var B) :
    transparent (inAtom (.bvar x) (.bvar y)) = true := (cb _ _ _).trans (by decide +kernel : transparent _ = true)

private def rel {n B} (p : HF.Formula n) (c : Var B) (xs : Fin n → Var B) : CutoffReflection.Form B :=
  match p with
  | .bot => .falsum
  | .eq i j => eqAtom (.bvar (xs i)) (.bvar (xs j))
  | .mem i j => inAtom (.bvar (xs i)) (.bvar (xs j))
  | .imp p q => .imp (rel p c xs) (rel q c xs)
  | .all p => .forallE .raw ((lowAtom (.bvar .here) (.bvar (.there c))).imp
      (rel p (.there c) (Fin.cases .here fun j => .there (xs j))))

private theorem clearRelative {B n} (p : HF.Formula n) (c : Var B) (xs : Fin n → Var B) :
    transparent (rel p c xs) = true := by
  induction p generalizing B with
  | bot => rfl
  | eq i j => exact eqClear _ _
  | mem i j => exact inClear _ _
  | imp p q hp hq => change (_ && _) = true; rw [hp,hq]; rfl
  | all p ih => exact Bool.and_eq_true_iff.mpr ⟨lowClear .here (.there c),ih _ _⟩

private def relPattern {n} (p : HF.Formula n) : Formula language (slots (n+1)) [] :=
  rel p (slot (n+1) 0) (fun i => slot (n+1) i.succ)

private def relLaw {n} (w : Setup) (N : Nat) (p : HF.Formula n) :=
  RawTakeEdgeTuple.tupleLawAt (K := w.pathBook N) (T := RawSharedPath.theory) (Γ := []) (graphTerm N)
    (ScopeCalculus.ActiveKey.split w.secondBook _ N) (openBound (relPattern p))
    ((openClear _).trans (clearRelative p _ _))

private abbrev AtRaw (M : Model) {n} (c : M.Carrier .raw) (p : HF.Formula n) (ρ : Fin n → M.Carrier .raw) :=
  Eval (eqv (newModel M)) (mem (newModel M)) (fun z => below (newModel M) z c) p ρ

private theorem lowSpec {M B} (η : Env M B []) (x y : Var B) :
    (lowAtom (.bvar x) (.bvar y)).satisfies η ↔ below (newModel M) (η.boundVal x) (η.boundVal y) :=
  (RawBisimulation.binary_spec ..).trans (RawHereditaryTranslation.formula_spec _ _)

private theorem relSpec {B M n} (p : HF.Formula n) (c : Var B) (xs : Fin n → Var B) (η : Env M B []) :
    (rel p c xs).satisfies η ↔ AtRaw M (η.boundVal c) p (fun i => η.boundVal (xs i)) := by
  induction p generalizing B with
  | bot => rfl
  | eq i j => exact (RawBisimulation.binary_spec ..).trans (RawBisimulation.equalityPattern_spec ..)
  | mem i j => exact (RawBisimulation.binary_spec ..).trans (RawBisimulation.membershipPattern_spec ..)
  | imp p q hp hq => exact imp_congr (hp ..) (hq ..)
  | all p ih =>
    apply forall_congr'; intro z
    apply imp_congr (lowSpec (η.pushBound z) .here (.there c))
    apply (ih (.there c) _ (η.pushBound z)).trans
    apply Iff.of_eq; apply congrArg (AtRaw M (η.boundVal c) p)
    funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem evalNamed {F M} (s : RawRequest.PathNames F) (η : Env M [] F) {n} (p : HF.Formula n)
    (c : M.Carrier .raw) (ρ : Fin n → M.Carrier .raw) : AtRaw (s.model M η.freeVal) c p ρ ↔ AtRaw M c p ρ := by
  change Eval (RawBisimulation.Equal _ (RawBisimulation.read (s.model M η.freeVal) relation))
    (RawBisimulation.Contains _ (RawBisimulation.read (s.model M η.freeVal) relation))
    (fun x => Accessible M x ∧ ∃ z, below M z c ∧ RawBisimulation.Equal _ (RawBisimulation.read (s.model M η.freeVal) relation) x z) p ρ ↔ _
  rw [RawEventualStage.readSame]; rfl

private theorem rawTransfer {n N M} (η : Env M [] (splitScope [.raw,.raw] (N+1))) (p : HF.Formula n)
    (a b : M.Carrier Kind.raw) (ρ σ : Fin n → M.Carrier .raw)
    (edge : graphAt ((Setup.names N).model M η.freeVal) a b)
    (edges : ∀ k, graphAt ((Setup.names N).model M η.freeVal) (ρ k) (σ k))
    (all : (RawTakeEdgeTuple.tupleLaw (graphTerm N) (openBound (relPattern p))).satisfies η) :
    AtRaw ((Setup.names N).model M η.freeVal) a p ρ ↔ AtRaw ((Setup.names N).model M η.freeVal) b p σ := by
  let xs : Fin (n+1) → M.Carrier .raw := Fin.cases a ρ
  let ys : Fin (n+1) → M.Carrier .raw := Fin.cases b σ
  obtain ⟨α,β,hα,hβ,moved⟩ := RawTakeEdgeTuple.useTupleLaw η (graphTerm N) _ xs ys (Fin.cases edge edges) all
  have h := ((relSpec p _ _ _).symm.trans ((openSpec α _).symm.trans
    (moved.trans ((openSpec β _).trans (relSpec p _ _ _)))))
  change AtRaw M (α.freeVal _) p (fun i => α.freeVal (slot (n+1) i.succ)) ↔
    AtRaw M (β.freeVal _) p (fun i => β.freeVal (slot (n+1) i.succ)) at h
  simp only [hα,hβ,xs,ys,Fin.cases_zero,Fin.cases_succ] at h
  exact (evalNamed ..).trans (h.trans (evalNamed ..).symm)

noncomputable def transferAt {n} (w : Setup) (N : Nat) (i : Fin (N+1)) (p : HF.Formula n) :
    At w N (PathRequirements.transfer p i) := by
  apply Proof.impE (a := relLaw w N p)
  apply Proof.impE (a := w.linkProof N i)
  apply RawRelationCodes.withCodes
  intro M η codes linkH moved
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let e := RawBisimulation.equal_equivalence (namedCodes s η codes)
  let rawEdge := ((link_true Q i).mp ((s.sentence_spec ..).mp linkH)).2
  apply (meaning s η _).mpr
  apply (PathRequirements.transfer_spec p i).mpr
  intro ρ σ _ _ pairs
  change ∀ k, ∃ u v, graphAt Q u v ∧ Eqv Q (ρ k) u ∧ Eqv Q (σ k) v at pairs
  choose u v es ru sv using pairs
  have moved' := rawTransfer η p _ _ u v rawEdge es moved
  exact (CutoffReflection.eval_congr e (RawBisimulation.contains_congr (namedCodes s η codes)) _ p ru).trans
    (moved'.trans (CutoffReflection.eval_congr e (RawBisimulation.contains_congr (namedCodes s η codes)) _ p sv).symm)

private def guardVars {B} : (n : Nat) → Var B → CutoffReflection.Form (CutoffReflection.rawPrefix n B) → CutoffReflection.Form B
  | 0, _, p => p
  | n+1, c, p => .forallE .raw ((lowAtom (.bvar .here) (.bvar (.there c))).imp (guardVars n (.there c) p))

private theorem guardClear {B} (n : Nat) (c : Var B) (p : CutoffReflection.Form (CutoffReflection.rawPrefix n B)) :
    transparent (guardVars n c p) = transparent p := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    exact (congrArg₂ (· && ·) (lowClear .here (.there c)) (ih (B := Kind.raw :: B) (.there c) p)).trans (Bool.true_and _)

private theorem guardVarsSpec {M B} (η : Env M B []) (n : Nat) (c : Var B) (p : CutoffReflection.Form (CutoffReflection.rawPrefix n B)) :
    (guardVars n c p).satisfies η ↔
      ∀ ρ : Fin n → M.Carrier .raw, (∀ k, below (newModel M) (ρ k) (η.boundVal c)) →
        p.satisfies (CutoffReflection.pushTuple η n ρ) := by
  induction n generalizing B with
  | zero =>
    exact ⟨fun h _ _ => h,fun all => all Fin.elim0 (fun i => i.elim0)⟩
  | succ n ih =>
    constructor
    · intro h ρ hρ
      let θ : Env M (Kind.raw :: B) [] := η.pushBound (sort := Kind.raw) (ρ 0)
      have now := (lowSpec θ .here (.there c)).mpr (hρ 0)
      have tail := (ih θ (.there c) p).mp (h (ρ 0) now)
      apply tail (ρ ∘ Fin.succ)
      exact fun i => hρ i.succ
    · intro h x low
      apply (ih (B := Kind.raw :: B) (η.pushBound (sort := Kind.raw) x) (.there c) p).mpr
      intro ρ hρ
      exact h (Fin.cases x ρ) (Fin.cases ((lowSpec ..).mp low) hρ)

private def agreeOn {n B} (p : HF.Formula n) (lo hi : Var B) : CutoffReflection.Form B :=
  let xs := CutoffReflection.tupleVars B n
  guardVars n lo ((rel p (CutoffReflection.oldVar n lo) xs).iff
    (rel p (CutoffReflection.oldVar n hi) xs))

private abbrev agreePattern {n} (p : HF.Formula n) : CutoffReflection.Form (slots 2) := agreeOn p .here (.there .here)

private theorem agreeOnClear {n B} (p : HF.Formula n) (lo hi : Var B) : transparent (agreeOn p lo hi) = true :=
  (guardClear n lo _).trans (Bool.and_eq_true_iff.mpr ⟨clearRelative p _ _,clearRelative p _ _⟩)

private theorem agreeOnSpec {n B} {M : Model} (p : HF.Formula n) (lo hi : Var B) (η : Env M B []) :
    (agreeOn p lo hi).satisfies η ↔ Agree (newModel M) (η.boundVal lo) (η.boundVal hi) p := by
  apply (guardVarsSpec η n lo _).trans
  apply forall_congr'; intro ρ
  apply imp_congr_right; intro _
  change ((_ ↔ _) ↔ (_ ↔ _))
  simp only [relSpec,CutoffReflection.oldVar_spec,CutoffReflection.tupleVars_spec]

private theorem agreeNamed {F M} (s : RawRequest.PathNames F) (η : Env M [] F) {n} (p : HF.Formula n) (x y : M.Carrier .raw) :
    Agree (newModel (s.model M η.freeVal)) x y p ↔ Agree (newModel M) x y p := by
  apply forall_congr'; intro ρ
  apply imp_congr _ (iff_congr (evalNamed s η p x ρ) (evalNamed s η p y ρ))
  apply forall_congr'; intro k
  change (Accessible M _ ∧ ∃ z, below M z x ∧ RawBisimulation.Equal _ (RawBisimulation.read (s.model M η.freeVal) relation) _ z) ↔ _
  rw [RawEventualStage.readSame]; rfl

private noncomputable def fixesAt (w : Setup) (N : Nat) : At w N RawRememberPath.fixedness := by
  apply Proof.impE (a := RawRepresentedGraph.fixesAt w N)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η old
  apply (meaning (Setup.names N) η _).mpr
  have fix := (previous (Setup.names N) η _).mp old
  exact fun x y hx hy => fix x y hx.2 hy

private noncomputable def firstAgreement {n} (w : Setup) (N : Nat) (p : HF.Formula n) :
    At w N (RawRepresentedGraph.agreementSentence 0 p) := by
  apply Proof.impE (a := fixesAt w N)
  apply Proof.impE (a := totalAt w N 0)
  apply Proof.impE (a := transferAt w N 0 p)
  apply RawRelationCodes.withCodes
  intro M η codes he ht hf
  let s := Setup.names N
  let Q := newModel (s.model M η.freeVal)
  have f := (meaning s η _).mp hf
  have t := (meaning s η _).mp ht
  have move := (PathRequirements.transfer_spec p 0).mp ((meaning s η _).mp he)
  apply (meaning s η _).mpr
  apply (RawRepresentedGraph.agreement_spec _ _ p).mpr
  intro ρ hρ
  choose σ hs es using fun k => t (ρ k) (hρ k)
  let c := namedCodes s η codes
  exact (move ρ σ hρ hs es).trans
    (CutoffReflection.eval_congr (RawBisimulation.equal_equivalence c) (RawBisimulation.contains_congr c)
      _ p (fun k => f (ρ k) (σ k) (hρ k) (es k))).symm

noncomputable def agreementAt {n} (w : Setup) (N : Nat) (i : Fin (N+1)) (p : HF.Formula n) :
    At w N (RawRepresentedGraph.agreementSentence i p) := by
  induction i using Fin.induction with
  | zero => exact firstAgreement w N p
  | succ j ih =>
    let key : ScopeCalculus.ActiveKey (w.pathBook N) (.fvar (graphTerm N)) := ScopeCalculus.ActiveKey.split w.secondBook _ N
    have law := RawTakeEdgeTuple.tupleLawAt (T := RawSharedPath.theory) (Γ := []) (graphTerm N) key
      (openBound (agreePattern p)) ((openClear _).trans (agreeOnClear p _ _))
    apply Proof.impE (a := ih)
    apply Proof.impE (a := law)
    apply Proof.impE (a := w.linkProof N j.castSucc)
    apply Proof.impE (a := w.linkProof N j.succ)
    apply Proof.kernel
    apply ScopeCollection.logic
    intro M η bc ab all prev
    let s := Setup.names N
    let Q := s.model M η.freeVal
    let a := point Q j
    let b := point Q (j+1)
    let c := point Q (j+2)
    have first := ((link_true Q j).mp ((s.sentence_spec ..).mp ab)).2
    have second := ((link_true Q (j+1)).mp ((s.sentence_spec ..).mp bc)).2
    let xs : Fin 2 → M.Carrier .raw := Fin.cases a (fun _ => b)
    let ys : Fin 2 → M.Carrier .raw := Fin.cases b (fun _ => c)
    have pairs : ∀ k, graphAt Q (xs k) (ys k) := by
      exact Fin.cases first (fun _ => second)
    obtain ⟨α,β,hα,hβ,same⟩ := RawTakeEdgeTuple.useTupleLaw η (graphTerm N) _ xs ys pairs all
    have moved := ((agreeOnSpec p _ _ _).symm.trans ((openSpec α _).symm.trans
      (same.trans ((openSpec β _).trans (agreeOnSpec p _ _ _)))))
    change Agree (newModel M) (α.freeVal (slot 2 0)) (α.freeVal (slot 2 1)) p ↔
      Agree (newModel M) (β.freeVal (slot 2 0)) (β.freeVal (slot 2 1)) p at moved
    rw [hα,hα,hβ,hβ] at moved
    have old := (RawRepresentedGraph.agreement_spec _ _ p).mp ((meaning s η _).mp prev)
    apply (meaning s η _).mpr
    apply (RawRepresentedGraph.agreement_spec _ _ p).mpr
    exact (agreeNamed s η p b c).mpr (moved.mp ((agreeNamed s η p a b).mp old))

end LaverWA0.RawGuardedPathLaws
