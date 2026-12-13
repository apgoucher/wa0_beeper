import WA0Beeper.Compiler.SetAxioms

/-! Every accessible numeral belongs to every inductive set of the
guarded domain. Literal membership identifies the successor, and class
comprehension supplies the induction predicate at the actual parameter. -/
namespace LaverWA0.RawGuardedNatInduction
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawAccessibleNames (Accessible Mem Eqv)
open RawGuardedArithmetic (Members name zero next)
open RawBisimulation (Codes read)
open RawEventualStage (relation)

private def predicate : Form [.num,.raw] :=
  let n : Expr [.num,.raw] .num := .fvar .here
  let b : Raw [.num,.raw] := .fvar (.there .here)
  (RawAccessibleNames.guard (nu n)).imp (RawMemberRepresentative.quotientMember (nu n) b)

theorem numeralMembers {M : Model} (members : Members M) (x n) :
    Mem M x (name M n) ↔ ∃ k, Eqv M x (name M k) ∧ ScopeNumerals.Less M k n := by
  constructor
  · rintro ⟨v,hv,xv⟩
    obtain ⟨k,rfl,less⟩ := (members _ _).mp hv
    exact ⟨k,xv,less⟩
  · rintro ⟨k,xk,less⟩
    exact ⟨_,(members _ _).mpr ⟨k,rfl,less⟩,xk⟩

theorem successorMembers {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
    (members : Members M) (x n) :
    Mem M x (name M (next M n)) ↔ Mem M x (name M n) ∨ Eqv M x (name M n) := by
  rw [numeralMembers members, numeralMembers members]
  constructor
  · rintro ⟨k,xk,less⟩
    rcases (ScopeInfinity.lessSucc pa _ _).mp less with h | rfl
    · exact .inl ⟨k,xk,h⟩
    · exact .inr xk
  · rintro (⟨k,xk,less⟩ | xn)
    · exact ⟨k,xk,(ScopeInfinity.lessSucc pa _ _).mpr (.inl less)⟩
    · exact ⟨n,xn,(ScopeInfinity.lessSucc pa _ _).mpr (.inr rfl)⟩

/-- The domain can be any downward-closed region containing the accessible
numeral names, including the represented hereditary domain at a path node. -/
theorem memberOfInductive {M : Model} (classes : Theory.Models M (WithComprehension ScopeArithmetic.PA))
    (members : Members M) (codes : Codes (CutoffReflection.mem M) (read M relation))
    (D : M.Carrier .raw → Prop) (down : ∀ {x a}, D a → CutoffReflection.mem M x a → D x)
    (fit : ∀ n, Accessible M (name M n) → D (name M n))
    {b : M.Carrier .raw} (ind : VonNeumannArithmetic.InductiveAt (Eqv M) (Mem M) D b)
    {n : M.Carrier .num} (hn : Accessible M (name M n)) : Mem M (name M n) b := by
  have pa : Theory.Models M ScopeArithmetic.PA := fun s hs => classes s (ScopeArithmetic.numberLeaf hs)
  have ext := RawBisimulation.at_cut codes D down
  have e := RawBisimulation.equal_equivalence codes
  let P (i : M.Carrier .num) := Accessible M (name M i) → Mem M (name M i) b
  have means (i) : predicate.satisfies ((Env.empty (M := M)).pushFree (sort := Kind.raw) b |>.pushFree
      (sort := Kind.num) i) ↔ P i := imp_congr (RawAccessibleNames.guard_spec ..)
        (RawMemberRepresentative.quotientMember_spec ..)
  apply RawGuardedArithmetic.formulaInduction pa members classes (Env.empty.pushFree (sort := Kind.raw) b)
    predicate means _ _ hn hn
  · intro h0
    obtain ⟨z,small,empty,zb⟩ := ind.1
    have eq : Eqv M z (name M (zero M)) := by
      apply ext z small _ (fit _ h0)
      intro u hu
      apply iff_of_false (empty u hu)
      intro h
      obtain ⟨k,_,less⟩ := (numeralMembers members _ _).mp h
      exact ScopeInfinity.lessZero pa k less
    exact (RawBisimulation.contains_congr codes eq (e.refl b)).mp zb
  · intro i ih hs
    have hi := (RawGuardedArithmetic.successorAccessible pa members classes i).mp hs
    obtain ⟨y,hy,step,yb⟩ := ind.2 (name M i) (fit _ hi) (ih hi)
    have eq := ext y hy _ (fit _ hs) (fun u hu => (step u hu).trans (successorMembers pa members u i).symm)
    exact (RawBisimulation.contains_congr codes eq (e.refl b)).mp yb

end LaverWA0.RawGuardedNatInduction

/-! Identify the set model's naturals with the accessible part of the
number sort. The existential returns the heredity of the numeral it names. -/
namespace LaverWA0.RawNaturalEquivalence
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open CutoffReflection (Eval cut mem eqv)
open RawAccessibleNames (Accessible Eqv Mem)
open RawHereditaryCutStage (At)
open RawRequest (Setup)
open RawGuardedArithmetic (name)
open RawEventualStage (relation)

/-- The numerical name supplied by the existential is accessible. The
raw smallness of numeral names is provided by the declaration scope. -/
theorem naturalEquivalence {M : Model} (classes : Theory.Models M RawSharedPath.theory)
    (codes : RawBisimulation.Codes (mem M) (RawBisimulation.read M relation))
    (raw : RawGuardedArithmetic.Members M) (small D : M.Carrier .raw → Prop)
    (includeInCut : ∀ x, small x → Accessible M x → D x) (below : ∀ n, small (name M n))
    (down : ∀ {x a}, D a → mem M x a → D x)
    (slices : ∀ C, ∃ o, small o ∧ ∀ z, mem M z o ↔
      (∃ n, z = name M n) ∧ RawAccessibleNames.InClass M C z) (x : M.Carrier .raw) :
    Eval (Eqv M) (Mem M) D ArithmeticPath.canonical.domain (fun _ => x) ↔
      ∃ n, Accessible M (name M n) ∧ Eqv M x (name M n) := by
  rw [VonNeumannArithmetic.cutNumber]
  obtain ⟨o,ho,law,ind⟩ := RawGuardedBasicSets.omegaWitness classes codes raw small D includeInCut below slices
  constructor
  · exact fun natural => (law x).mp (natural o ho ind)
  · rintro ⟨n,hn,same⟩ b _ hb
    exact (RawBisimulation.contains_congr codes same ((RawBisimulation.equal_equivalence codes).refl b)).mpr
      (RawGuardedNatInduction.memberOfInductive classes raw codes D down (fun k hk => includeInCut _ (below k) hk) hb hn)

/-- In every shared path the finite source proof has the hereditary
numerical witness in the conclusion itself. -/
noncomputable def atFirst (w : Setup) (N : Nat) : At w N ArithmeticPath.cutDomain := by
  apply ScopeCalculus.Proof.impE (a := RawGuardedPathLaws.transitivityAt w N 0)
  apply Proof.impE (a := RawCutNumeralSubsets.atNode w N 0)
  apply Proof.impE (a := w.numeralInside N)
  apply Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes literal fits slices trans
  let s := Setup.names N
  let Q := s.model M η.freeVal
  let W := RawHereditaryTranslation.model Q
  let D := cut W 0
  have e := RawBisimulation.equal_equivalence codes
  have hm : mem W = Mem M := RawFiniteSetOperations.memRead s η
  have he : eqv W = Eqv M := RawFiniteSetOperations.eqRead s η
  have below := (s.sentence_spec η Setup.firstNumeral).mp fits
  have param := (RawCutNumeralSubsets.spec η _).mp slices
  rw [RawRussellCut.points (0 : Fin (N+2)) (n := 0) rfl η] at param
  have down : ∀ x a, D a → mem W x a → D x :=
    (RawHereditaryTranslation.sentence_spec ..).mp ((s.sentence_spec ..).mp trans)
  rw [hm] at down
  have includeInCut (x) (h : cut Q 0 x) (hx : Accessible M x) : D x := by
    refine ⟨hx,x,h,?_⟩
    change eqv W x x
    rw [he]
    exact e.refl x
  apply (s.sentence_spec η _).mpr
  apply (RawHereditaryTranslation.sentence_spec ..).mpr
  apply (ArithmeticPath.cutDomain_spec W).mpr
  intro x _
  change Eval (eqv W) (mem W) D _ (fun _ => x) ↔ ∃ n, D (name M n) ∧ eqv W x (name M n)
  rw [hm,he]
  apply (naturalEquivalence classes codes ((RawEventualStage.numeralSpec η).mp literal) (cut Q 0) D includeInCut below
    (fun {z a} ha za => down z a ha ⟨z,za,e.refl z⟩) param x).trans
  exact exists_congr fun n => and_congr ⟨includeInCut _ (below n),fun h => h.1⟩ Iff.rfl

end LaverWA0.RawNaturalEquivalence

/-! Calibration of successor and injectivity for the numerical initial
segment represented by accessible numeral names at the first cutoff. -/
namespace LaverWA0.RawGuardedNumeralLaws
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawAccessibleNames (Mem Eqv)
open RawGuardedArithmetic (Members name next)
open RawBisimulation (Codes read)
open RawRequest (Setup)
open RawEventualStage (relation)

private def eligible {B} (n : FirstOrder.Term language B [] .num) : Formula language B [] :=
  .rel .below (.cons (nu n) (.cons (.app (σ := language) (.cutoff 0) .nil) .nil))

/-- Relativize the leading numerical inputs of a calibration law to the
first cutoff. The set-predicate and its bound witnesses stay intact. -/
def onNumberInputs {B} : Formula language B [] → Formula language B []
  | .forallE .num p => .forallE .num ((eligible (.bvar .here)).imp (onNumberInputs p))
  | p => p

abbrev injection := onNumberInputs RawTakeEdgeArithmetic.injective
abbrev successor := onNumberInputs RawEventualCalibration.successor

theorem injection_spec (M : Model) : injection.TrueIn M ↔
    ∀ n, CutoffReflection.cut M 0 (name M n) → ∀ k, CutoffReflection.cut M 0 (name M k) →
      CutoffReflection.eqv M (name M n) (name M k) → n = k := by
  simp only [injection, RawTakeEdgeArithmetic.injective, ArithmeticPath.lawSentence, onNumberInputs]
  rfl

theorem successor_spec (M : Model) : successor.TrueIn M ↔
    ∀ n, CutoffReflection.cut M 0 (name M n) → ∀ a, CutoffReflection.cut M 0 a →
      ((∀ u, CutoffReflection.cut M 0 u →
        (CutoffReflection.mem M u a ↔ CutoffReflection.mem M u (name M n) ∨ CutoffReflection.eqv M u (name M n))) ↔
        CutoffReflection.eqv M a (name M (next M n))) := by
  simp only [successor, RawEventualCalibration.successor, ArithmeticPath.lawSentence, onNumberInputs]
  apply forall_congr'; intro n
  apply imp_congr_right; intro _
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  apply iff_congr _ Iff.rfl
  apply forall_congr'; intro u
  apply imp_congr_right; intro _
  let p := CutoffReflection.mem M u a
  let q := CutoffReflection.mem M u (name M n)
  let r := CutoffReflection.eqv M u (name M n)
  change ¬ ((p → (¬q → r)) → ¬ ((¬q → r) → p)) ↔ (p ↔ q ∨ r)
  tauto

/-- Only the candidate and the expected successor have to lie in D.
Extensionality on D identifies the candidate with the actual successor. -/
theorem successorCriterion {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
    (members : Members M) (codes : Codes (CutoffReflection.mem M) (read M relation))
    {D : M.Carrier .raw → Prop} (down : ∀ {x a}, D a → CutoffReflection.mem M x a → D x)
    {n a} (ha : D a) (hs : D (name M (next M n))) :
    (∀ u, D u → (Mem M u a ↔ Mem M u (name M n) ∨ Eqv M u (name M n))) ↔ Eqv M a (name M (next M n)) := by
  constructor
  · intro h
    apply RawBisimulation.at_cut codes D down a ha _ hs
    intro u hu
    exact (h u hu).trans (RawGuardedNatInduction.successorMembers pa members u n).symm
  · intro h u _
    apply (RawBisimulation.contains_congr codes ((RawBisimulation.equal_equivalence codes).refl u) h).trans
    exact RawGuardedNatInduction.successorMembers pa members u n

abbrev At (w : Setup) (N : Nat) (p : Sentence language) :=
  Proof RawSharedPath.theory (w.pathBook N) []
    ((Setup.names N).formula (RawHereditaryTranslation.formula p))

noncomputable def injectiveAt (w : Setup) (N : Nat) : At w N injection := by
  apply Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes law
  let names := Setup.names N
  let Q := names.model M η.freeVal
  have eqn : Eqv Q = Eqv M := RawFiniteSetOperations.eqRead names η
  apply (names.sentence_spec η _).mpr
  apply (RawHereditaryTranslation.sentence_spec Q _).mpr
  apply (injection_spec _).mpr
  intro n hn k _ same
  have h : Eqv M (name M n) (name M k) := (congrFun (congrFun eqn _) _).mp same
  exact RawGuardedArithmetic.numeralReflects (fun t ht => classes t (ScopeArithmetic.numberLeaf ht))
    ((RawEventualStage.numeralSpec η).mp law) classes codes hn.1 h

noncomputable def successorAt (w : Setup) (N : Nat) : At w N successor := by
  apply Proof.impE (a := RawLiteralDownward.atNode w N 0)
  apply Proof.impE (a := (w.numeralInside N))
  apply Proof.impE (a := RawEventualStage.numeralProof)
  apply RawRelationCodes.withCodesOver
  intro M classes η codes law inside downward
  let names := Setup.names N
  let Q := names.model M η.freeVal
  let D := CutoffReflection.cut (RawHereditaryTranslation.model Q) 0
  have small := (names.sentence_spec η _).mp inside
  have down := (names.sentence_spec η _).mp downward
  have members : Members M := (RawEventualStage.numeralSpec η).mp law
  have pa : Theory.Models M ScopeArithmetic.PA := fun t ht => classes t (ScopeArithmetic.numberLeaf ht)
  have eqn : Eqv Q = Eqv M := RawFiniteSetOperations.eqRead names η
  have mem : Mem Q = Mem M := RawFiniteSetOperations.memRead names η
  have qCodes : Codes (CutoffReflection.mem Q) (read Q relation) := by
    change Codes (CutoffReflection.mem M) (read (names.model M η.freeVal) relation)
    rw [RawEventualStage.readSame]
    exact codes
  have e := RawBisimulation.equal_equivalence qCodes
  have guardedDown {x a} (ha : D a) (xa : CutoffReflection.mem M x a) : D x := by
    refine ⟨(RawAccessibleNames.unfoldGuard classes _).mp ha.1 _ xa,?_⟩
    apply RawCutTransitivity.representedCut_transitive qCodes (D := CutoffReflection.cut Q 0)
      (fun u v => down u v) x a ha.2
    exact ⟨x,xa,e.refl x⟩
  apply (names.sentence_spec η _).mpr
  apply (RawHereditaryTranslation.sentence_spec Q _).mpr
  apply (successor_spec _).mpr
  intro n hn a ha
  have hsn : D (name M (next M n)) := (RawHereditaryTranslation.cut_spec Q 0 _).mpr
    ⟨(RawGuardedArithmetic.successorAccessible pa members classes n).mpr hn.1,
      name M (next M n),small (next M n),e.refl _⟩
  change (∀ u, D u → (Mem Q u a ↔ Mem Q u (name M n) ∨ Eqv Q u (name M n))) ↔ Eqv Q a (name M (next M n))
  rw [mem,eqn]
  exact successorCriterion pa members codes (fun h => guardedDown h) ha hsn

end LaverWA0.RawGuardedNumeralLaws

/-! Finite path sentences calibrating set arithmetic to the numerical
initial segment whose von Neumann names belong to the first cutoff. -/
namespace LaverWA0.RawCutNumericalLaws
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
open RawGuardedNumeralLaws (onNumberInputs)
open RawGuardedArithmetic (name)
open CutoffReflection (cut)

private abbrev NT B := FirstOrder.Term language B [] .num
private abbrev x {B} : NT (.num :: B) := .bvar .here
private abbrev y {B} : NT (.num :: .num :: B) := .bvar (.there .here)
private abbrev z {B} : NT (.num :: .num :: .num :: B) := .bvar (.there (.there .here))
private abbrev zero {B} : NT B := .app (σ := language) .zero .nil
private abbrev succ {B} (n : NT B) : NT B := .app (σ := language) .succ (.cons n .nil)
private abbrev add {B} (m n : NT B) : NT B := .app (σ := language) .add (.cons m (.cons n .nil))
private abbrev mul {B} (m n : NT B) : NT B := .app (σ := language) .mul (.cons m (.cons n .nil))

def inside {B} (n : NT B) : Formula language B [] :=
  .rel .below (.cons (ScopeCalculus.nu n) (.cons (.app (σ := language) (.cutoff 0) .nil) .nil))
abbrev In (M : Model) (n : M.Carrier .num) := cut M 0 (name M n)

def starts : Sentence language := inside zero
def advance : Sentence language := .forallE .num ((inside x).imp (inside (succ x)))
def plus : Sentence language := .forallE .num (.forallE .num ((inside y).imp ((inside x).imp (inside (add y x)))))
def times : Sentence language := .forallE .num (.forallE .num ((inside y).imp ((inside x).imp (inside (mul y x)))))
def initial : Sentence language := .forallE .num (.forallE .num
  ((Formula.existsE (σ := language) .num (.equal (add z (succ x)) y)).imp ((inside x).imp (inside y))))

theorem starts_spec (M : Model) : starts.TrueIn M ↔ In M (M.funcInterp .zero .nil) := Iff.rfl
theorem advance_spec (M : Model) : advance.TrueIn M ↔
    ∀ n, In M n → In M (M.funcInterp .succ (.cons n .nil)) := Iff.rfl
theorem plus_spec (M : Model) : plus.TrueIn M ↔
    ∀ m n, In M m → In M n → In M (M.funcInterp .add (.cons m (.cons n .nil))) := Iff.rfl
theorem times_spec (M : Model) : times.TrueIn M ↔
    ∀ m n, In M m → In M n → In M (M.funcInterp .mul (.cons m (.cons n .nil))) := Iff.rfl
theorem initial_spec (M : Model) : initial.TrueIn M ↔
    ∀ m n, ScopeNumerals.Less M m n → In M n → In M m := Iff.rfl

abbrev addition := onNumberInputs (ArithmeticPath.lawSentence (ArithmeticPath.Law.add (s := ArithmeticPath.canonical)))
abbrev multiplication := onNumberInputs (ArithmeticPath.lawSentence (ArithmeticPath.Law.mul (s := ArithmeticPath.canonical)))
abbrev zeroLaw := ArithmeticPath.lawSentence (ArithmeticPath.Law.zero (s := ArithmeticPath.canonical))

theorem addition_spec (M : Model) : addition.TrueIn M ↔
    ∀ m, In M m → ∀ n, In M n → ∀ a, cut M 0 a →
      (CutoffReflection.Eval (CutoffReflection.eqv M) (CutoffReflection.mem M) (cut M 0)
        ArithmeticPath.canonical.add (SetArithmetic.three (name M m) (name M n) a) ↔
          CutoffReflection.eqv M a (name M (M.funcInterp .add (.cons m (.cons n .nil))))) := by
  simp only [addition,ArithmeticPath.lawSentence,ArithmeticPath.binaryLaw,onNumberInputs]
  apply forall_congr'; intro m
  apply imp_congr_right; intro _
  apply forall_congr'; intro n
  apply imp_congr_right; intro _
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  exact iff_congr (ArithmeticPath.law_three _ _ _ _ _) Iff.rfl

theorem multiplication_spec (M : Model) : multiplication.TrueIn M ↔
    ∀ m, In M m → ∀ n, In M n → ∀ a, cut M 0 a →
      (CutoffReflection.Eval (CutoffReflection.eqv M) (CutoffReflection.mem M) (cut M 0)
        ArithmeticPath.canonical.mul (SetArithmetic.three (name M m) (name M n) a) ↔
          CutoffReflection.eqv M a (name M (M.funcInterp .mul (.cons m (.cons n .nil))))) := by
  simp only [multiplication,ArithmeticPath.lawSentence,ArithmeticPath.binaryLaw,onNumberInputs]
  apply forall_congr'; intro m
  apply imp_congr_right; intro _
  apply forall_congr'; intro n
  apply imp_congr_right; intro _
  apply forall_congr'; intro a
  apply imp_congr_right; intro _
  exact iff_congr (ArithmeticPath.law_three _ _ _ _ _) Iff.rfl

inductive Law : Background where
  | pa {a} (h : ScopeArithmetic.PA a) : Law a
  | starts : Law RawCutNumericalLaws.starts
  | advance : Law RawCutNumericalLaws.advance
  | plus : Law RawCutNumericalLaws.plus
  | times : Law RawCutNumericalLaws.times
  | initial : Law RawCutNumericalLaws.initial
  | injective : Law RawGuardedNumeralLaws.injection
  | domain : Law ArithmeticPath.cutDomain
  | zero : Law zeroLaw
  | succ : Law RawGuardedNumeralLaws.successor
  | add : Law addition
  | mul : Law multiplication

end LaverWA0.RawCutNumericalLaws

/-! Bounded arithmetic is absolute between a three-sorted model of PA
and an initial part of its number sort closed under the arithmetic
operations. Existential numerical witnesses then pass to the ambient
model. -/
namespace LaverWA0.RawNumericalCutAbsoluteness

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (reduct)

abbrev zero (M : Model) := M.funcInterp .zero .nil
abbrev succ (M : Model) (x : M.Carrier .num) := M.funcInterp .succ (.cons x .nil)
abbrev add (M : Model) (x y : M.Carrier .num) := M.funcInterp .add (.cons x (.cons y .nil))
abbrev mul (M : Model) (x y : M.Carrier .num) := M.funcInterp .mul (.cons x (.cons y .nil))

structure InitialCut (M : Model) where
  carrier : M.Carrier .num → Prop
  zero_mem : carrier (zero M)
  succ_mem : ∀ {x}, carrier x → carrier (succ M x)
  add_mem : ∀ {x y}, carrier x → carrier y → carrier (add M x y)
  mul_mem : ∀ {x y}, carrier x → carrier y → carrier (mul M x y)
  downward : ∀ {x y}, ScopeNumerals.Less M x y → carrier y → carrier x

/-- Internal m ≤ b is expressed as m < b or m = b. -/
theorem cutDown {M : Model} (c : InitialCut M) {m b : M.Carrier .num} (inside : c.carrier b)
    (le : ScopeNumerals.Less M m b ∨ m = b) : c.carrier m :=
  le.elim (fun lt => c.downward lt inside) (fun eq => eq ▸ inside)

/-- The particular initial cut used for the guarded interpretation. -/
def accessibleCut {M : Model} {T} (pa : Theory.Models M ScopeArithmetic.PA)
    (members : RawGuardedArithmetic.Members M) (classes : Theory.Models M (ScopeCalculus.WithComprehension T)) :
    InitialCut M where
  carrier n := RawAccessibleNames.Accessible M (RawGuardedArithmetic.name M n)
  zero_mem := RawGuardedArithmetic.standardAccessible pa members 0
  succ_mem h := (RawGuardedArithmetic.successorAccessible pa members classes _).mpr h
  add_mem := RawGuardedArithmetic.addClosed pa members classes
  mul_mem := RawGuardedArithmetic.mulClosed pa members classes
  downward lt h := RawGuardedArithmetic.smallerAccessible members classes h lt

/-- All non-numerical data, including the raw name of a numerical
argument, are inherited from the ambient three-sorted structure. -/
def InitialCut.model {M : Model} (c : InitialCut M) : Model where
  Carrier | .num => Subtype c.carrier | .raw => M.Carrier .raw | .cls => M.Carrier .cls
  nonempty | .num => ⟨⟨_,c.zero_mem⟩⟩ | .raw => M.nonempty _ | .cls => M.nonempty _
  funcInterp
    | .zero, .nil => ⟨_, c.zero_mem⟩
    | .succ, .cons x .nil => ⟨_, c.succ_mem x.property⟩
    | .add, .cons x (.cons y .nil) => ⟨_, c.add_mem x.property y.property⟩
    | .mul, .cons x (.cons y .nil) => ⟨_, c.mul_mem x.property y.property⟩
    | .numeralName, .cons x .nil => M.funcInterp .numeralName (.cons x.val .nil)
    | .graph, .nil => M.funcInterp .graph .nil
    | .cutoff i, .nil => M.funcInterp (.cutoff i) .nil
  relInterp
    | .member, .cons x (.cons y .nil) => M.relInterp .member (.cons x (.cons y .nil))
    | .belongs, .cons x (.cons C .nil) => M.relInterp .belongs (.cons x (.cons C .nil))
    | .equivName, .cons x (.cons y .nil) => M.relInterp .equivName (.cons x (.cons y .nil))
    | .below, .cons x (.cons y .nil) => M.relInterp .below (.cons x (.cons y .nil))
    | .graphAt, .cons G (.cons x (.cons y .nil)) => M.relInterp .graphAt (.cons G (.cons x (.cons y .nil)))

private abbrev numTerm (B : List Kind) := FirstOrder.Term language B [] .num
private abbrev x {B} : numTerm (.num :: B) := .bvar .here
private abbrev y {B} : numTerm (.num :: .num :: B) := .bvar (.there .here)
private abbrev plus {B} (t u : numTerm B) : numTerm B := .app (σ := language) .add (.cons t (.cons u .nil))

theorem addComm {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) :
    ∀ a b, add M a b = add M b a := by
  have leftZero : ∀ a, add M (zero M) a = a := by
    apply RawTakeEdgeArithmetic.pureInduction pa (.equal (plus (.app (σ := language) .zero .nil) x) x) rfl _
      (fun _ => Iff.rfl) (pa _ .addZero _)
    exact fun a h => (pa _ .addSucc _ a).trans (congrArg (succ M) h)
  apply RawTakeEdgeArithmetic.pureInduction pa (.forallE .num (.equal (plus y x) (plus x y))) ⟨rfl,rfl⟩ _
    (fun _ => Iff.rfl)
  · exact fun b => (leftZero b).trans (pa _ .addZero b).symm
  · intro a h b
    exact (RawTakeEdgeArithmetic.succAdd pa b a).trans ((congrArg (succ M) (h b)).trans (pa _ .addSucc b a).symm)

/-- The existential difference in the definition of less-than also lies
below its right endpoint. This is needed even for an atomic order test. -/
theorem less_iff {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (c : InitialCut M)
    (x y : Subtype c.carrier) : ScopeNumerals.Less c.model x y ↔ ScopeNumerals.Less M x.val y.val := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k.val,congrArg Subtype.val hk⟩
  · rintro ⟨k,hk⟩
    have small : ScopeNumerals.Less M k y.val := by
      refine ⟨x.val,?_⟩
      exact (pa _ .addSucc k x.val).trans ((congrArg (succ M) (addComm pa k x.val)).trans
        ((pa _ .addSucc x.val k).symm.trans hk))
    exact ⟨⟨k,c.downward small y.property⟩,Subtype.ext hk⟩

private def up {M : Model} (c : InitialCut M) :
    (s : Item1StructuralExample.SortName) → (reduct c.model).Carrier s → (reduct M).Carrier s
  | .num, x => x.val
  | .set, X => X

def extend {M : Model} (c : InitialCut M) {B F} (η : Env (reduct c.model) B F) : Env (reduct M) B F :=
  ⟨fun {s} i => up c s (η.boundVal i), fun {s} i => up c s (η.freeVal i)⟩

private theorem extend_push {M : Model} (c : InitialCut M) {B F s} (η : Env (reduct c.model) B F)
    (v : (reduct c.model).Carrier s) : extend c (η.pushBound v) = (extend c η).pushBound (up c s v) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem term {M : Model} (c : InitialCut M) {B F} (η : Env (reduct c.model) B F)
    {s} : (t : FirstOrder.Term sig B F s) → up c s (t.eval η) = t.eval (extend c η)
  | .bvar _ | .fvar _ | .app Item1SchemaChallenge.Func.zero .nil => rfl
  | .app Item1SchemaChallenge.Func.succ (.cons t .nil) => congrArg (succ M) (term c η t)
  | .app Item1SchemaChallenge.Func.add (.cons t (.cons u .nil)) => congrArg₂ (add M) (term c η t) (term c η u)
  | .app Item1SchemaChallenge.Func.mul (.cons t (.cons u .nil)) => congrArg₂ (mul M) (term c η t) (term c η u)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

/-- A term bound evaluated at a cut assignment has a value in the cut. -/
theorem termBound {M : Model} (c : InitialCut M) {B F} (η : Env (reduct c.model) B F)
    (t : FirstOrder.Term sig B F N) : c.carrier (t.eval (extend c η)) :=
  term c η t ▸ (t.eval η).property

private def less (I : Structure sig) (a b : I.Carrier N) :=
  ∃ k : I.Carrier N, I.funcInterp .add (.cons a (.cons (I.funcInterp .succ (.cons k .nil)) .nil)) = b

private theorem eval_lt {I : Structure sig} {B} (η : Env I B []) (v t : FirstOrder.Term sig B [] N) :
    (RawEndpoint.lt v t).satisfies η ↔ less I (v.eval η) (t.eval η) := by
  apply exists_congr; intro k
  change (I.funcInterp .add (.cons ((v.weakenBound N).eval (η.pushBound (sort := N) k))
    (.cons (I.funcInterp .succ (.cons k .nil)) .nil)) = (t.weakenBound N).eval (η.pushBound (sort := N) k)) ↔ _
  simp only [FirstOrder.Term.eval_weakenBound]

private theorem eval_test {I : Structure sig} {B} (η : Env I B []) (t : FirstOrder.Term sig B [] N)
    (k : I.Carrier N) :
    (RawEndpoint.lt (.bvar .here) (t.weakenBound N)).satisfies (η.pushBound (sort := N) k) ↔
      less I k (t.eval η) := by
  rw [eval_lt,FirstOrder.Term.eval_weakenBound]
  rfl

private theorem lt_spec {M : Model} {B} (η : Env (reduct M) B []) (v t : FirstOrder.Term sig B [] N) :
    (RawEndpoint.lt v t).satisfies η ↔ ScopeNumerals.Less M (v.eval η) (t.eval η) :=
  eval_lt η v t

private theorem test {M : Model} {B} (η : Env (reduct M) B []) (t : FirstOrder.Term sig B [] N)
    (k : (reduct M).Carrier N) :
    (RawEndpoint.lt (.bvar .here) (t.weakenBound N)).satisfies (η.pushBound (sort := N) k) ↔
      ScopeNumerals.Less M k (t.eval η) :=
  eval_test η t k

theorem bounded {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (c : InitialCut M)
    {B p} (h : RawEndpoint.Bounded (B := B) p) (η : Env (reduct c.model) B []) :
    p.satisfies η ↔ p.satisfies (extend c η) := by
  induction h with
  | top | bot => rfl
  | eq v t =>
    change v.eval η = t.eval η ↔ v.eval (extend c η) = t.eval (extend c η)
    rw [← term c η v, ← term c η t]
    exact Subtype.val_injective.eq_iff.symm
  | less v t =>
    rw [lt_spec,lt_spec,← term c η v,← term c η t]
    exact less_iff pa c _ _
  | neg _ ih => exact not_congr (ih η)
  | and _ _ ih jh => exact and_congr (ih η) (jh η)
  | or _ _ ih jh => exact or_congr (ih η) (jh η)
  | imp _ _ ih jh => exact imp_congr (ih η) (jh η)
  | iff _ _ ih jh => exact iff_congr (ih η) (jh η)
  | exLt t _ ih =>
    constructor
    · rintro ⟨v,lt,yes⟩
      refine ⟨v.val,(test _ _ _).mpr ?_,?_⟩
      · rw [← term c η t]
        exact (less_iff pa c _ _).mp ((test _ _ _).mp lt)
      · simpa only [extend_push, up] using (ih (η.pushBound v)).mp yes
    · rintro ⟨v,lt,yes⟩
      have hv := (test _ _ _).mp lt
      let i : (reduct c.model).Carrier N := ⟨v,cutDown c (termBound c η t) (Or.inl hv)⟩
      rw [← term c η t] at hv
      refine ⟨i,(test _ _ _).mpr ((less_iff pa c _ _).mpr hv), (ih (η.pushBound (sort := N) i)).mpr ?_⟩
      simpa only [extend_push, up] using yes
  | allLt t _ ih =>
    constructor
    · intro all v lt
      have hv := (test _ _ _).mp lt
      let i : (reduct c.model).Carrier N := ⟨v,cutDown c (termBound c η t) (Or.inl hv)⟩
      rw [← term c η t] at hv
      have yes := all i ((test _ _ _).mpr ((less_iff pa c i _).mpr hv))
      simpa only [extend_push, up] using (ih (η.pushBound (sort := N) i)).mp yes
    · intro all v lt
      apply (ih (η.pushBound v)).mpr
      rw [extend_push]
      apply all v.val
      apply (test _ _ _).mpr
      rw [← term c η t]
      exact (less_iff pa c _ _).mp ((test _ _ _).mp lt)

theorem sigmaUp {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (c : InitialCut M)
    {B p} (shape : RawEndpoint.SigmaOne (B := B) p) (η : Env (reduct c.model) B []) :
    p.satisfies η → p.satisfies (extend c η) := by
  induction shape with
  | bounded h => exact (bounded pa c h η).mp
  | ex _ ih =>
    rintro ⟨v,yes⟩
    exact ⟨v.val, by simpa only [extend_push, up] using ih (η.pushBound v) yes⟩

theorem translateUp {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (c : InitialCut M)
    (e : Sentence sig) (shape : RawEndpoint.SigmaOne e) :
    (NumericalEndpoint.translate e).TrueIn c.model → (NumericalEndpoint.translate e).TrueIn M := by
  intro h
  have same : extend c (Env.empty (M := reduct c.model)) = Env.empty := by
    apply Env.ext <;> intro _ i <;> cases i
  apply (NumericalEndpoint.sentence_spec e M).mpr
  simpa only [Formula.TrueIn, same] using sigmaUp pa c shape Env.empty ((NumericalEndpoint.sentence_spec e c.model).mp h)

end LaverWA0.RawNumericalCutAbsoluteness

/-! Pass the actual witness of a guarded numerical existential to its
unguarded conclusion using the ordinary scoped elimination and introduction
rules. The number stays free throughout the body of the elimination. -/
namespace LaverWA0.RawNumericalWitness

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

abbrev inside {F : Ctx} : Form (.num :: F) :=
  RawAccessibleNames.guard (nu (.fvar .here))

/-- Ordinary logic eliminates the guarded existential, projects its second
component, and introduces the unguarded existential at the same eigenvariable. -/
def projectionBody {F s T} {K : Book F} {Γ} (guard p : Form (s::F)) :
    Proof T K ((guard.conj p).existsFreeTop s :: Γ) (p.existsFreeTop s) :=
  .existsE (.hypothesis (.head _)) (existsNewest (.andR (.hypothesis (.head _))))

/-- Only this application links the scoped producer to the ordinary proof. -/
def project {F s T} {K : Book F} {Γ} (guard p : Form (s::F))
    (d : Proof T K Γ ((guard.conj p).existsFreeTop s)) :
    Proof T K Γ (p.existsFreeTop s) :=
  .impE ((.impI (projectionBody guard p))) d

/-- Project the supplied matrix proof and return the same numeral. -/
def forget {F T} {K : Book F} {Γ} {p : Form (.num::F)}
    (d : Proof T K Γ ((inside.conj p).existsFreeTop .num)) :
    Proof T K Γ (p.existsFreeTop .num) :=
  project inside p d

/-- For a closed numerical existential, closing the freshly exposed
number slot recovers the original endpoint syntax exactly. -/
def endpoint {T} {K : Book []} {Γ} (p : Formula sig [N] [])
    (d : Proof T K Γ ((inside.conj (@Formula.openBoundTop language [] Kind.num (NumericalEndpoint.translate p))).existsFreeTop .num)) :
    Proof T K Γ (NumericalEndpoint.translate (.existsE N p)) := by
  change Proof T K Γ (.existsE .num (NumericalEndpoint.translate p))
  exact Eq.mp (congrArg (fun q => Proof T K Γ q)
    (@Formula.existsFreeTop_openBoundTop language [] Kind.num (NumericalEndpoint.translate p))) (forget d)

end LaverWA0.RawNumericalWitness

/-! The numerical sort used to calibrate set arithmetic in the quotient
is the initial segment of the ambient numbers whose names lie in the
first cut. A Σ₁ witness in that segment witnesses the original numerical
sentence in the ambient Henkin model. -/
namespace LaverWA0.RawCutNumericalRequest
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness CutoffReflection
open HereditaryUnion (NameLaws)
open RawCutNumericalLaws (Law In)
open RawNumericalCutAbsoluteness (InitialCut)
open Item1SchemaChallenge (sig)

abbrev Base := RawNamedStage.BaseWith RawCutNumericalLaws.Law
abbrev Stage := stage Base RawNamedStage.Local

/-- The carrier is forced by the first cutoff and the name constructor. -/
def initialCut {M : Model} (h : Theory.Models M Law) : InitialCut M where
  carrier := In M
  zero_mem := (RawCutNumericalLaws.starts_spec M).mp (h _ .starts)
  succ_mem := fun {x} => (RawCutNumericalLaws.advance_spec M).mp (h _ .advance) x
  add_mem := fun {x y} => (RawCutNumericalLaws.plus_spec M).mp (h _ .plus) x y
  mul_mem := fun {x y} => (RawCutNumericalLaws.times_spec M).mp (h _ .times) x y
  downward := fun {x y} => (RawCutNumericalLaws.initial_spec M).mp (h _ .initial) x y

/-- Each guarded input is now a typed argument of the cut's numerical
sort. A witness returned by the domain axiom carries its own guard. -/
theorem calibration {M : Model} (h : Theory.Models M Law) :
    ArithmeticPath.RawCalibration (initialCut h).model ArithmeticPath.canonical := by
  let c := initialCut h
  apply ArithmeticPath.calibration
  intro a ha
  cases ha with
  | inside => exact fun n => n.property
  | injective =>
    intro x y eq
    exact Subtype.ext ((RawGuardedNumeralLaws.injection_spec M).mp (h _ .injective) _ x.property _ y.property eq)
  | domain =>
    apply (ArithmeticPath.domainAt_spec c.model).mpr
    intro x hx
    apply ((ArithmeticPath.cutDomain_spec M).mp (h _ .domain) x hx).trans
    exact ⟨fun ⟨i,hi,same⟩ => ⟨⟨i,hi⟩,same⟩,fun ⟨i,same⟩ => ⟨i.val,i.property,same⟩⟩
  | zero => exact (ArithmeticPath.zero_spec c.model).mpr ((ArithmeticPath.zero_spec M).mp (h _ .zero))
  | succ =>
    apply (ArithmeticPath.successor_spec c.model).mpr
    intro n
    exact (RawGuardedNumeralLaws.successor_spec M).mp (h _ .succ) n.val n.property
  | add =>
    intro x y z hz
    apply (ArithmeticPath.law_three _ _ _ _ _).trans
    exact (RawCutNumericalLaws.addition_spec M).mp (h _ .add) x.val x.property y.val y.property z hz
  | mul =>
    intro x y z hz
    apply (ArithmeticPath.law_three _ _ _ _ _).trans
    exact (RawCutNumericalLaws.multiplication_spec M).mp (h _ .mul) x.val x.property y.val y.property z hz

/-- A calibration of set arithmetic on any arithmetic initial cut is
enough for a Σ₁ conclusion in the ambient model. The two structures
interpret all pure set formulas on exactly the same raw carriers. -/
theorem ofCut {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (c : InitialCut M)
    (names : NameLaws M) (cal : ArithmeticPath.RawCalibration c.model ArithmeticPath.canonical)
    (e : Sentence sig) (shape : RawEndpoint.SigmaOne e)
    (setTrue : (HereditaryModel.atBase (SetArithmetic.sentence ArithmeticPath.canonical e)).TrueIn M) :
    (NumericalEndpoint.translate e).TrueIn M := by
  let l : NameLaws c.model := ⟨names.equivalence,names.member⟩
  let q := SetArithmetic.sentence ArithmeticPath.canonical e
  have inside : (HereditaryModel.atBase q).TrueIn c.model :=
    (HereditaryModel.atBase_spec c.model q).mpr ((HereditaryModel.atBase_spec M q).mp setTrue)
  exact RawNumericalCutAbsoluteness.translateUp pa c e shape
    ((ArithmeticPath.sentence_agrees l cal e shape.arithmetic).mp inside)

/-- The shared-path model supplies the set reading first. Reading it in
the explicit initial cut produces a numerical witness for the ambient
model, so compactness gives the finite derivation in the new theory. -/
noncomputable def numericalProof (e : Sentence sig) (shape : RawEndpoint.SigmaOne e) (source : RawEndpoint.SetProof e) :
    (n : Nat) × HilbertDerivation (Stage n) [] (NumericalEndpoint.translate e) := by
  apply CutoffCompactness.finiteProof
  intro M path
  have laws : Theory.Models M Law := fun a ha => path.background a (.numbers ha)
  exact ofCut (fun a h => laws a (.pa h)) (initialCut laws) (RawNamedStage.nameLaws path)
    (calibration laws) e shape (RawNamedStage.setReading path _ source)

end LaverWA0.RawCutNumericalRequest
