import WA0Beeper.Compiler.Terminal

/-! Graph hypotheses of the active path can be redeemed at arbitrary
endpoints. Two redemptions and a single simultaneous transport suffice
for functionality on names and on their hereditary quotient. -/
namespace LaverWA0.RawTakeEdgeFunctionality

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawEventualHeredity (nameEquality relation)

/-- The two input names may be different representatives. The third
hypothesis certifies their bisimilarity, which follows both recorded edges. -/
def hereditary {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F}
    (active : ActiveKey K g) {x x' y y' : Raw F}
    (first : edge g x y ∈ Γ) (second : edge g x' y' ∈ Γ) (same : nameEquality x x' ∈ Γ) :
    Proof T K Γ (nameEquality y y') := by
  apply Proof.takeEdge active first
  apply Proof.takeEdge (active.cons _) second
  have moved := RawEventualHeredity.recordedFunctionality (T := T) (Γ := Γ)
    (K := .graph g x' y' :: .graph g x y :: K)
    (x := x) (x' := x') (y := y) (y' := y') (.tail _ (.head _)) (.head _)
  exact .impE (.iffL moved) (.hypothesis same)

private abbrev wk {F t} (x : Expr F t) := x.weakenFree Kind.raw
private abbrev v0 {F : Ctx} : Raw (.raw :: F) := .fvar .here
private abbrev v1 {F : Ctx} : Raw (.raw :: .raw :: F) := .fvar (.there .here)
private abbrev v2 {F : Ctx} : Raw (.raw :: .raw :: .raw :: F) := .fvar (.there (.there .here))
private abbrev v3 {F : Ctx} : Raw (.raw :: .raw :: .raw :: .raw :: F) := .fvar (.there (.there (.there .here)))

def hereditaryLaw {F : Ctx} (g : Cls F) : Form F :=
  let k := wk (wk (wk (wk g)))
  let body := (nameEquality v3 v2).imp ((edge k v3 v1).imp ((edge k v2 v0).imp (nameEquality v1 v0)))
  (((body.forallFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw

def hereditaryLawProof {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F} (active : ActiveKey K g) :
    Proof T K Γ (hereditaryLaw g) := by
  apply Proof.allI
  apply Proof.allI
  apply Proof.allI
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  apply Proof.impI
  exact hereditary ((((active.lift .raw).lift .raw).lift .raw).lift .raw)
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _)))

set_option maxHeartbeats 650000 in

/-- The original finite theory's exact graph axiom in its actual common
path assignment. The quantifiers are over all four raw endpoints. -/
noncomputable def atPath {T} (w : RawRequest.Setup) (N : Nat) :
    Proof T (w.pathBook N) [] ((RawRequest.Setup.names N).formula
      (RawBisimulation.hereditary relation graphCongruence)) := by
  let names := RawRequest.Setup.names N
  let g : Cls _ := .fvar names.graph
  let active : ActiveKey (w.pathBook N) g := ActiveKey.split w.secondBook _ N
  apply Proof.impE (a := hereditaryLawProof (T := T) (Γ := []) active)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  let Q := names.model M η.freeVal
  apply (names.sentence_spec η (RawBisimulation.hereditary relation graphCongruence)).mpr
  apply (RawBisimulation.sentence_spec Q relation graphCongruence).mpr
  apply (graphCongruence_true (RawBisimulation.model Q relation)).mpr
  intro x x' y y' eqv xy xy'
  change M.Carrier Kind.raw at x x' y y'
  have h1 := (Formula.satisfies_forallFreeTop η _).mp h x
  have h2 := (Formula.satisfies_forallFreeTop _ _).mp h1 x'
  have h3 := (Formula.satisfies_forallFreeTop _ _).mp h2 y
  have h4 := (Formula.satisfies_forallFreeTop _ _).mp h3 y'
  let extend {A : Ctx} (ρ : Env M [] A) (z : M.Carrier Kind.raw) : Env M [] (.raw::A) := @Env.pushFree language M [] A Kind.raw ρ z
  let ρ := extend (extend (extend (extend η x) x') y) y'
  have readEq : RawBisimulation.read Q relation = RawBisimulation.read M relation := by
    funext c u v
    apply propext
    exact (RawRelationCodes.read_spec Q RawRelationCodes.coordinates c u v).trans
      (Iff.rfl.trans (RawRelationCodes.read_spec M RawRelationCodes.coordinates c u v).symm)
  change RawBisimulation.Equal (CutoffReflection.mem M) (RawBisimulation.read Q relation) x x' at eqv
  change RawBisimulation.Equal (CutoffReflection.mem M) (RawBisimulation.read Q relation) y y'
  rw [readEq] at eqv ⊢
  exact (RawEventualHeredity.nameEquality_spec ρ v1 v0).mp
    (h4 ((RawEventualHeredity.nameEquality_spec ρ v3 v2).mpr eqv) xy xy')

end LaverWA0.RawTakeEdgeFunctionality

/-! Open each graph premise in the scope in which its two raw variables
are bound. All pairs are available together at the final simultaneous move. -/
namespace LaverWA0.RawTakeEdgeTuple

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open ScopeTransfer (slots slot actuals lookup matched)

private def paired : Nat → Ctx → Ctx
  | 0, F => F
  | n+1, F => paired n (.raw::.raw::F)

private def earlier {F : Ctx} {s : Kind} : (n : Nat) → Variable F s → Variable (paired n F) s
  | 0, i => i
  | n+1, i => earlier n (.there (.there i))

private def input (F : Ctx) : (n : Nat) → Fin n → Variable (paired n F) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases (earlier n (.there .here)) (input (.raw::.raw::F) n)

private def output (F : Ctx) : (n : Nat) → Fin n → Variable (paired n F) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases (earlier n .here) (output (.raw::.raw::F) n)

private abbrev wk2 {F : Ctx} {s : Kind} (i : Variable F s) : Variable (.raw::.raw::F) s := .there (.there i)
private abbrev pathEdge {F : Ctx} (g : Variable F Kind.cls) (x y : Variable F Kind.raw) :=
  Record.graph (.fvar g) (.fvar x) (.fvar y)

private def closePairs {F : Ctx} : (n : Nat) → Variable F Kind.cls → Form (paired n F) → Form F
  | 0, _, p => p
  | n+1, g, p =>
    let h := edge (.fvar (wk2 g)) (.fvar (.there .here)) (.fvar .here)
    ((h.imp (closePairs n (wk2 g) p)).forallFreeTop Kind.raw).forallFreeTop Kind.raw

private def openPairs {T : Theory language} {F : Ctx} {K : Book F} {Γ : Assumptions F}
    (n : Nat) (g : Variable F Kind.cls) (key : ActiveKey K (.fvar g)) (p : Form (paired n F))
    (body : ∀ {L : Book (paired n F)} {Δ},
      (∀ x y, pathEdge g x y ∈ K → pathEdge (earlier n g) (earlier n x) (earlier n y) ∈ L) →
      (∀ i, pathEdge (earlier n g) (input F n i) (output F n i) ∈ L) → Proof T L Δ p) :
    Proof T K Γ (closePairs n g p) := by
  induction n generalizing F with
  | zero => exact body (fun _ _ h => h) (fun i => i.elim0)
  | succ n ih =>
    apply Proof.allI
    apply Proof.allI
    apply Proof.impI
    apply Proof.takeEdge ((key.lift .raw).lift .raw) (.head _)
    apply ih (g := wk2 g) (((key.lift .raw).lift .raw).cons _) p
    intro L Δ retain newEdges
    apply body
    · intro x y h
      apply retain (wk2 x) (wk2 y)
      exact List.Mem.tail _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw))
        (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) h))
    · exact Fin.cases (retain (.there .here) .here (.head _)) newEdges

private def endpoints {F n} (p : Form (slots n)) (xs : Fin n → Variable F Kind.raw) : Form F :=
  inst p (actuals n (fun i => .fvar (xs i)))

private def law {F n} (g : Variable F Kind.cls) (p : Form (slots n)) : Form F :=
  closePairs n g ((endpoints p (input F n)).iff (endpoints p (output F n)))

private def lawProof {T F n} {K : Book F} {Γ : Assumptions F} (g : Variable F Kind.cls)
    (key : ActiveKey K (.fvar g)) (p : Form (slots n)) (clear : transparent p = true) :
    Proof T K Γ (law g p) := by
  apply openPairs n g key
  intro L Δ _ es
  exact (.move p clear _ _ (matched L (.fvar (earlier n g)) n _ _ es))

private def pairEnv {M : Model} {F : Ctx} (η : Env M [] F) :
    (n : Nat) → (Fin n → M.Carrier .raw) → (Fin n → M.Carrier .raw) → Env M [] (paired n F)
  | 0, _, _ => η
  | n+1, ρ, σ => pairEnv (@Env.pushFree language M [] (.raw::F) .raw (@Env.pushFree language M [] F .raw η (ρ 0)) (σ 0)) n
      (ρ ∘ Fin.succ) (σ ∘ Fin.succ)

private theorem earlier_spec {M : Model} {F : Ctx} (η : Env M [] F) (n) {s} (j : Variable F s) (ρ σ) :
    (pairEnv η n ρ σ).freeVal (earlier n j) = η.freeVal j := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => exact ih _ (wk2 j) _ _

private theorem input_spec {M : Model} {F : Ctx} (η : Env M [] F) (n) (ρ σ) (i : Fin n) :
    (pairEnv η n ρ σ).freeVal (input F n i) = ρ i := by
  induction n generalizing F with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases (earlier_spec _ n (.there .here) _ _) (fun j => ih _ _ _ j) i

private theorem output_spec {M : Model} {F : Ctx} (η : Env M [] F) (n) (ρ σ) (i : Fin n) :
    (pairEnv η n ρ σ).freeVal (output F n i) = σ i := by
  induction n generalizing F with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases (earlier_spec _ n .here _ _) (fun j => ih _ _ _ j) i

private theorem runPairs {M : Model} {F : Ctx} (η : Env M [] F) (n) (g : Variable F Kind.cls)
    (p : Form (paired n F)) (ρ σ) (e : ∀ i, M.relInterp .graphAt (.cons (η.freeVal g) (.cons (ρ i) (.cons (σ i) .nil))))
    (h : (closePairs n g p).satisfies η) : p.satisfies (pairEnv η n ρ σ) := by
  induction n generalizing F with
  | zero => exact h
  | succ n ih =>
    have l := (Formula.satisfies_forallFreeTop η _).mp h (ρ 0)
    have r := (Formula.satisfies_forallFreeTop _ _).mp l (σ 0)
    exact ih _ (wk2 g) p _ _ (fun i => e i.succ) (r (e 0))

/-- A graph proof for any transparent raw pattern. Its parameters may be
bound class formulas, while its free slots are the raw tuple to move. -/
abbrev tupleLaw {F n} (g : Variable F Kind.cls) (p : Form (slots n)) := law g p

def tupleLawAt {T F n} {K : Book F} {Γ : Assumptions F} (g : Variable F Kind.cls)
    (key : ActiveKey K (.fvar g)) (p : Form (slots n)) (clear : transparent p = true) :
    Proof T K Γ (tupleLaw g p) := lawProof g key p clear

/-- Read both instantiations in the same heap. Each slot receives its own
edge, so repeated source or destination coordinates are permitted. -/
theorem useTupleLaw {F n} {M : Model} (η : Env M [] F) (g : Variable F Kind.cls) (p : Form (slots n))
    (xs ys : Fin n → M.Carrier .raw)
    (es : ∀ i, M.relInterp .graphAt (.cons (η.freeVal g) (.cons (xs i) (.cons (ys i) .nil))))
    (h : (tupleLaw g p).satisfies η) :
    ∃ α β : Env M [] (slots n), (∀ i, α.freeVal (slot n i) = xs i) ∧
      (∀ i, β.freeVal (slot n i) = ys i) ∧ (p.satisfies α ↔ p.satisfies β) := by
  let θ := pairEnv η n xs ys
  have moved := runPairs η n g _ xs ys es h
  let l : Actual (slots n) (paired n F) := actuals n (fun i => .fvar (input F n i))
  let r : Actual (slots n) (paired n F) := actuals n (fun i => .fvar (output F n i))
  refine ⟨θ.pullback (Substitution.free_map l),θ.pullback (Substitution.free_map r),?_,?_,?_⟩
  · intro i
    change ((actuals n _) (slot n i)).eval θ = xs i
    rw [lookup]; exact input_spec η n xs ys i
  · intro i
    change ((actuals n _) (slot n i)).eval θ = ys i
    rw [lookup]; exact output_spec η n xs ys i
  · exact (Formula.satisfies_substituteFree θ l p).symm.trans
      (moved.trans (Formula.satisfies_substituteFree θ r p))

end LaverWA0.RawTakeEdgeTuple

/-! A declaration can distinguish adjacent cutoffs on the hereditary
quotient by excluding hereditary self-members from its descriptor. -/
namespace LaverWA0.RawRussellCut

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawEventualStage (relation)
open RawRequest (Setup)

set_option maxRecDepth 2048

private abbrev t {B F : Ctx} : FirstOrder.Term language (.raw::B) F .raw := .bvar .here

/-- The definition at birth has a single candidate and no free parameters. -/
def descriptor : Desc [] :=
  .neg (RawBisimulation.binary (RawBisimulation.membershipPattern relation) t t)

private abbrev terminal : Raw [.raw,.raw] := .fvar (.there .here)

theorem points {N n : Nat} (i : Fin (N+2)) (_h : i.val = n) {M : Model}
    (η : Env M [] (splitScope [.raw,.raw] (N+1))) :
    (ScopePath.node terminal N i).eval η = CutoffReflection.point ((Setup.names N).model M η.freeVal) n := by
  subst n
  by_cases h : i.val < N+1 <;> simp only [ScopePath.node,CutoffReflection.point,Setup.names,
    RawRequest.PathNames.model, h,dif_pos] <;> rfl

/-- The exact nontriviality sentence of the path theory. The proof uses
one edge even when the path has length one. -/
abbrev moves : Sentence language := .neg (.rel .equivName (.cons (FirstOrder.Term.app (σ := language) (.cutoff 0) .nil)
  (.cons (.app (σ := language) (.cutoff 1) .nil) .nil)))

end LaverWA0.RawRussellCut

/-! Initial fixedness supplies the first inclusion of cuts. Moving the
inclusion itself propagates nesting along every later pair. -/
namespace LaverWA0.RawRememberPath

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawEventualStage (relation)

private abbrev wk {s F} (t : Expr F s) := t.weakenFree Kind.raw
private abbrev v0 {F} : Raw (.raw::F) := .fvar .here
private abbrev v1 {F} : Raw (.raw::.raw::F) := .fvar (.there .here)
abbrev pair {F} (x y : Raw F) : Actual [.raw,.raw] F :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)
private abbrev backgroundSentence {s} (_ : PathRequirements.BackgroundLaw s) := s
private abbrev stageSentence {i s} (_ : PathRequirements.StageLaw i s) := s
abbrev fixedness := backgroundSentence PathRequirements.BackgroundLaw.fixes
abbrev nesting (i : Nat) := stageSentence (PathRequirements.StageLaw.nested (i := i))
abbrev total (i : Nat) := stageSentence (PathRequirements.StageLaw.total (i := i))

abbrev pt (N i : Nat) : Raw (splitScope [.raw,.raw] (N+1)) := .fvar ((Setup.names N).point i)
private abbrev key (N : Nat) : Cls (splitScope [.raw,.raw] (N+1)) := .fvar (Setup.names N).graph
private abbrev term : Raw [.raw,.raw] := .fvar (.there .here)
private theorem matchesPt (N : Nat) (i : Fin (N+2)) : pt N i = ScopePath.node term N i := by
  by_cases h : i.val < N+1 <;> simp only [pt,Setup.names,ScopePath.node,h,dif_pos]
  rfl
theorem pointEdge (w : Setup) (N : Nat) (i : Fin (N+1)) :
    Record.graph (key N) (pt N i) (pt N (i+1)) ∈ w.pathBook N := by
  have h := ScopePath.recorded w.secondBook term N i
  rw [← matchesPt,← matchesPt] at h
  exact h
private theorem firstFixed (w : Setup) (N : Nat) : Record.fixes (key N) (pt N 0) ∈ w.pathBook N := by
  simp only [pt, Setup.names, Nat.zero_lt_succ, dif_pos]
  exact .head _
private theorem lastTotal (w : Setup) (N : Nat) : Record.total (key N) (pt N N) ∈ w.pathBook N := by
  simp only [pt, Setup.names, Nat.lt_succ_self, dif_pos]
  exact .tail _ (.head _)
private theorem lifted {F} {K : Book F} {r : Record F} (h : r ∈ K) :
    r.rename (VariableRenaming.weaken Kind.raw) ∈ liftBook .raw K :=
  List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) h

private def fixedLaw {F} (g : Cls F) (c : Raw F) : Form F :=
  (((below v1 (wk (wk c))).imp ((edge (wk (wk g)) v1 v0).imp (.equal v1 v0))).forallFreeTop Kind.raw).forallFreeTop Kind.raw

/-- Redeem the smallness and graph hypotheses of the same variable. -/
private def fixedProof {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F} {c : Raw F}
    (active : ActiveKey K g) (fix : Record.fixes g c ∈ K) : Proof T K Γ (fixedLaw g c) := by
  apply Proof.allI
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  apply Proof.remember (.tail _ (.head _))
  apply Proof.takeEdge (((active.lift .raw).lift .raw).cons _) (.head _)
  exact (.fixed (.tail _ (.tail _ (lifted (lifted fix)))) (.tail _ (.head _)) (.head _))

noncomputable def fixesAt (w : Setup) (N : Nat) :
    Proof (WithComprehension ScopeArithmetic.PA) (w.pathBook N) []
      ((Setup.names N).formula (RawBisimulation.hereditary relation fixedness)) := by
  let names := Setup.names N
  apply Proof.impE (a := fixedProof (Γ := []) (ActiveKey.split w.secondBook _ N) (firstFixed w N))
  apply RawRelationCodes.withCodes
  intro M η codes h
  apply (names.sentence_spec η _).mpr
  apply (RawBisimulation.sentence_spec ..).mpr
  intro x y hx hy
  obtain eq := ((Formula.satisfies_forallFreeTop _ _).mp ((Formula.satisfies_forallFreeTop η _).mp h x) y) hx hy
  change x = y at eq
  subst y
  change RawBisimulation.Equal (CutoffReflection.mem M) (RawBisimulation.read (names.model M η.freeVal) relation) x x
  rw [RawEventualStage.readSame names M η.freeVal]
  exact (RawBisimulation.equal_equivalence codes).refl x

def twoMove {T F} {K : Book F} {Γ : Assumptions F} (p : Form [.raw,.raw]) (clear : transparent p = true)
    {g : Cls F} {x y u v : Raw F} (a : Record.graph g x u ∈ K) (b : Record.graph g y v ∈ K) :
    Proof T K Γ ((inst p (pair x y)).iff (inst p (pair u v))) := by
  apply Proof.move p clear _ _ (g := g)
  constructor
  · intro s h; exact .inl (by simpa using h)
  · intro i; cases i with | there j => cases j with | there t => cases t
  · intro i
    cases i with | here => exact a | there j => cases j with | here => exact b | there t => cases t

private def inclusion : Form [.raw,.raw] :=
  .forallE .raw (.imp (.rel .below (.cons (.bvar .here) (.cons (.fvar .here) .nil)))
    (.rel .below (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil))))
private abbrev within {F} (a b : Raw F) := inst inclusion (pair a b)
private theorem withinSpec {F} {a b : Raw F} {M : Model} (η : Env M [] F) :
    (within a b).satisfies η ↔ ∀ x, CutoffReflection.below M x (a.eval η) → CutoffReflection.below M x (b.eval η) :=
  (Formula.satisfies_substituteFree ..).trans Iff.rfl

private noncomputable def firstIncl {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F} {a b : Raw F}
    (fix : Record.fixes g a ∈ K) (ab : Record.graph g a b ∈ K) : Proof T K Γ (within a b) := by
  let h : Form (.raw::F) := (below v0 (wk a)).imp (below v0 (wk b))
  have d : Proof T (liftBook .raw K) (liftHyps .raw Γ) h := by
    apply Proof.impI
    apply Proof.remember (.head _)
    apply Proof.withFixedEdge (.tail _ (lifted fix)) (.head _)
    let rel := below (v0 : Raw [.raw,.raw]) v1
    have moved := twoMove (T := T) (Γ := below v0 (wk a) :: liftHyps .raw Γ) rel rfl
      (x := v0) (u := v0) (y := wk a) (v := wk b)
      (.head _ : Record.graph _ _ _ ∈ .graph (wk g) v0 v0 :: .small v0 (wk a) :: liftBook .raw K)
      (.tail _ (.tail _ (lifted ab)))
    exact .impE (.iffL moved) (.hypothesis (.head _))
  apply Proof.impE (a := .allI d)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η universal
  apply (withinSpec η).mpr
  intro x
  have h := (Formula.satisfies_forallFreeTop η _).mp universal x
  change CutoffReflection.below M x ((wk a).eval (η.pushFree x)) → CutoffReflection.below M x ((wk b).eval (η.pushFree x)) at h
  simpa only [wk,Term.eval_weakenFree] using h

private noncomputable def inclusionAt {T} (w : Setup) (N : Nat) (i : Fin (N+1)) :
    Proof T (w.pathBook N) [] (within (pt N i) (pt N (i+1))) := by
  induction i using Fin.induction with
  | zero => exact firstIncl (firstFixed w N) (pointEdge w N 0)
  | succ j ih =>
    apply Proof.impE (a := ih)
    exact (.iffL (twoMove inclusion rfl (pointEdge w N j.castSucc) (pointEdge w N j.succ)))

noncomputable def nestingAt {T} (w : Setup) (N : Nat) (i : Fin (N+1)) :
    Proof T (w.pathBook N) [] ((Setup.names N).formula (RawBisimulation.hereditary relation (nesting i))) := by
  apply Proof.impE (a := inclusionAt w N i)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  apply ((Setup.names N).sentence_spec η _).mpr
  apply (RawBisimulation.sentence_spec ..).mpr
  exact (withinSpec η).mp h

private noncomputable def toEndLinks {T} (w : Setup) (N start : Nat) (k : Nat) (le : start+k ≤ N) :
    Proof T (w.pathBook N) [] (within (pt N start) (pt N (start+k))) := by
  induction k with
  | zero =>
    apply Proof.kernel
    apply ScopeCollection.logic
    intro M η
    exact (withinSpec η).mpr (fun _ h => h)
  | succ k ih =>
    have prev := ih (by omega)
    let j : Fin (N+1) := ⟨start+k,by omega⟩
    have last := inclusionAt (T := T) w N j
    apply Proof.impE (a := prev)
    apply Proof.impE (a := last)
    apply Proof.kernel
    apply ScopeCollection.logic
    intro M η hLast hPrev
    exact (withinSpec η).mpr (fun x hx => (withinSpec η).mp hLast x ((withinSpec η).mp hPrev x hx))

private def guardedTotal {F} (g : Cls F) (a b l : Raw F) : Form F :=
  let body := ((below v0 (wk (wk b))).conj (edge (wk (wk g)) v1 v0)).existsFreeTop Kind.raw
  ((below v0 (wk a)).imp ((below v0 (wk l)).imp body)).forallFreeTop Kind.raw

private def totalProof {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F} {a b l : Raw F}
    (ab : Record.graph g a b ∈ K) (tot : Record.total g l ∈ K) : Proof T K Γ (guardedTotal g a b l) := by
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  apply Proof.remember (.head _)
  apply Proof.graphTotal (.tail _ (lifted tot)) (.head _)
  apply existsNewest
  apply Proof.andI
  · let rel := below (v0 : Raw [.raw,.raw]) v1
    apply Proof.impE (p := below v1 (wk (wk a)))
    · apply Proof.iffL
      exact twoMove rel rfl (.head _) (.tail _ (lifted (.tail _ (lifted ab))))
    · apply Proof.hypothesis
      exact List.mem_map_of_mem (f := fun p : Form _ => p.weakenFree Kind.raw) (.tail _ (.head _))
  · exact .graph (.head _)

noncomputable def totalAt {T} (w : Setup) (N : Nat) (i : Fin (N+1)) :
    Proof T (w.pathBook N) [] ((Setup.names N).formula (RawBisimulation.hereditary relation (total i))) := by
  have final : (i : Nat)+(N-i) = N := by omega
  have toLast := toEndLinks (T := T) w N i (N-i) final.le
  rw [final] at toLast
  apply Proof.impE (a := toLast)
  apply Proof.impE (a := totalProof (Γ := []) (pointEdge w N i) (lastTotal w N))
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η guarded inclusion
  apply ((Setup.names N).sentence_spec η _).mpr
  apply (RawBisimulation.sentence_spec ..).mpr
  intro x hx
  have last := (withinSpec η).mp inclusion x hx
  have atX := (Formula.satisfies_forallFreeTop η _).mp guarded x
  obtain ⟨y,hy⟩ := (Formula.satisfies_existsFreeTop _ _).mp (atX hx last)
  exact ⟨y,hy⟩

end LaverWA0.RawRememberPath

/-! An ordinary pair can be pulled below a cutoff once both coordinates
carry smallness records. Remember both coordinates in an open proof and transport the resulting
universally quantified pair law along the shared path. -/
namespace LaverWA0.RawMarkedPairing

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawEventualHeredity (smallPairs)

private abbrev wk {F t} (a : Expr F t) := a.weakenFree Kind.raw
private abbrev v0 {F : Ctx} : Raw (.raw :: F) := .fvar .here
private abbrev v1 {F : Ctx} : Raw (.raw :: .raw :: F) := .fvar (.there .here)

private def pair : Form [.raw,.raw,.raw] := .forallE .raw
  ((Formula.rel .member (.cons (.bvar .here) (.cons (.fvar .here) .nil)) : Formula language _ _).iff
    ((Formula.equal (.bvar .here) (.fvar (.there .here))).disj (.equal (.bvar .here) (.fvar (.there (.there .here))))))

private abbrev args {F : Ctx} (x y : Raw F) : Actual [.raw,.raw] F :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)

abbrev Witness {F} (c x y : Raw F) : Form F := RawTerminalPull.localizedWitness pair c (args x y)

private theorem witness_spec {F} {M : Model} (η : Env M [] F) (c x y : Raw F) :
    (Witness c x y).satisfies η ↔ ∃ b, CutoffReflection.below M b (c.eval η) ∧
       ∀ z, CutoffReflection.mem M z b ↔ z = x.eval η ∨ z = y.eval η := by
  rw [Witness,RawTerminalPull.localizedWitness,Formula.satisfies_existsFreeTop]
  apply exists_congr; intro b
  apply and_congr _ (WitnessClosure.pullNext_spec ..)
  change CutoffReflection.below M b ((wk c).eval _) ↔ _
  rw [Term.eval_weakenFree]

/-- This construction uses the ordinary scoped pair axiom, followed by
one pull of the exact pair-membership formula with its two marked inputs. -/
noncomputable def withMarks {T F} {K : Book F} {Γ : Assumptions F} {c x y : Raw F}
    (out : Record.outer c ∈ K) (left : Record.small x c ∈ K) (right : Record.small y c ∈ K) :
    Proof T K Γ (Witness c x y) := by
  have anchored : Anchored K c (args x y) := by
    intro s v
    cases v with
    | here => exact .marked _ left
    | there v => cases v with | here => exact .marked _ right | there v => cases v
  apply Proof.impE (RawTerminalPull.terminal out pair rfl (σ := args x y) anchored)
  apply Proof.impE (a := RawRelationCodes.scopedPairs (oldBook := K) (Γ := Γ))
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η pairs
  obtain ⟨b,els⟩ := (RawRelationCodes.unordered_spec η).mp pairs (x.eval η) (y.eval η)
  exact (Formula.satisfies_existsFreeTop ..).mpr ⟨b,(WitnessClosure.pullNext_spec ..).mpr els⟩

private def law {F} (c : Raw F) : Form F :=
  (((below v1 (wk (wk c))).imp ((below v0 (wk (wk c))).imp (Witness (wk (wk c)) v1 v0))).forallFreeTop Kind.raw).forallFreeTop Kind.raw

noncomputable def terminal {T F} {K : Book F} {Γ : Assumptions F} {c : Raw F}
    (out : Record.outer c ∈ K) :
    Proof T K Γ (ScopePath.atNode smallPairs c) := by
  have proof : Proof T K Γ (law c) := by
    apply Proof.allI
    apply Proof.allI
    apply Proof.impI
    apply Proof.impI
    apply Proof.remember (.tail _ (.head _))
    apply Proof.remember (.head _)
    apply withMarks _ (.tail _ (.head _)) (.head _)
    exact .tail _ (.tail _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw))
      (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) out)))
  apply Proof.impE (a := proof)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  apply (Formula.satisfies_substituteFree ..).mpr
  intro x hx y hy
  let η₁ := @Env.pushFree language M [] _ Kind.raw η x
  let η₂ := @Env.pushFree language M [] _ Kind.raw η₁ y
  have twice := (Formula.satisfies_forallFreeTop η₁ _).mp ((Formula.satisfies_forallFreeTop η _).mp h x) y
  have last : (wk (wk c)).eval η₂ = c.eval η := by simp only [η₂,η₁,wk,Term.eval_weakenFree]
  have hx' : (below v1 (wk (wk c))).satisfies η₂ := by
    change CutoffReflection.below M x ((wk (wk c)).eval η₂)
    rwa [last]
  have hy' : (below v0 (wk (wk c))).satisfies η₂ := by
    change CutoffReflection.below M y ((wk (wk c)).eval η₂)
    rwa [last]
  have result := (witness_spec η₂ (wk (wk c)) v1 v0).mp (twice hx' hy')
  rw [last] at result
  exact result

private abbrev endCut : Raw [.raw,.raw] := .fvar (.there .here)
abbrev Last (N : Nat) := endCut.renameFree (oldRef (N+1))

/-- The pair law proved at the outer declaration is a unary formula.
Transfer therefore supplies it at the first node of that same split. -/
noncomputable def atFirst {T} (w : Setup) (N : Nat) :
    Proof T (w.pathBook N) [] (ScopePath.atNode smallPairs (ScopePath.node endCut N (0 : Fin (N+2)))) := by
  have o : Record.outer (.fvar (.here : Variable [Kind.raw] _)) ∈ w.firstBook := .head _
  have kept : Record.outer endCut ∈ w.secondBook := .tail _ (.tail _ (.tail _
    (List.mem_append_right _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) o))))
  have last : Record.outer (Last N) ∈ w.pathBook N := by
    have h := List.mem_map_of_mem (f := Record.rename (oldRef (N+1))) kept
    unfold Setup.pathBook splitBook
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr h
  apply Proof.impE (a := terminal last)
  apply Proof.impI
  exact ScopePath.transport w.secondBook endCut N smallPairs (by decide +kernel) (.hypothesis (.head _)) 0

end LaverWA0.RawMarkedPairing

/-! A criterion for downward closure of a cut in the hereditary translation.
The represented domain of a cut is still a predicate on literal names. -/
namespace LaverWA0.RawCutTransitivity

open RawBisimulation

/-- A quotient object belongs to this region when it has a small raw
representative. -/
def representedCut {V C : Type} (m : Bin V) (r : C → Bin V) (D : V → Prop) (x : V) :=
  ∃ y, D y ∧ Equal m r x y

/-- Literal downward closure suffices when smallness is interpreted on
quotient objects. Use the small representative of the carrier first, then
the literal member witnessing hereditary membership in that representative. -/
theorem representedCut_transitive {V C : Type} {m : Bin V} {r : C → Bin V} (codes : Codes m r)
    {D : V → Prop} (down : ∀ x a, D a → m x a → D x) :
    ∀ x a, representedCut m r D a → Contains m r x a → representedCut m r D x := by
  rintro x a ⟨b,hb,ab⟩ member
  obtain ⟨y,yb,xy⟩ := (contains_congr codes ((equal_equivalence codes).refl x) ab).mp member
  exact ⟨y,down y b hb yb,xy⟩

/-- Quantifying over representatives or over the quotient region gives the
same truth value for every pure set formula, with equivalent parameters. -/
theorem eval_represented {V C : Type} {m : Bin V} {r : C → Bin V} (codes : Codes m r)
    (D : V → Prop) {n} (p : HF.Formula n) (ρ σ : Fin n → V)
    (same : ∀ j, Equal m r (ρ j) (σ j)) :
    CutoffReflection.Eval (Equal m r) (Contains m r) D p ρ ↔
      CutoffReflection.Eval (Equal m r) (Contains m r) (representedCut m r D) p σ := by
  have e := equal_equivalence codes
  induction p with
  | bot => rfl
  | eq i j => exact ⟨fun h => e.trans (e.symm (same i)) (e.trans h (same j)),
      fun h => e.trans (same i) (e.trans h (e.symm (same j)))⟩
  | mem i j => exact contains_congr codes (same i) (same j)
  | imp p q hp hq => exact imp_congr (hp ρ σ same) (hq ρ σ same)
  | all p ih =>
    constructor
    · rintro h x ⟨y,small,xy⟩
      exact (ih (Fin.cases y ρ) (Fin.cases x σ) (Fin.cases (e.symm xy) same)).mp (h y small)
    · intro h x small
      exact (ih (Fin.cases x ρ) (Fin.cases x σ) (Fin.cases (e.refl x) same)).mpr
        (h x ⟨x,small,e.refl x⟩)

end LaverWA0.RawCutTransitivity

/-! A nested declaration can select any class of numerical names below the
current cutoff. Its guard holds for each numeral at every declaration. -/
namespace LaverWA0.RawCutNumeralSubsets
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

private abbrev top {F s} : Expr (s::F) s := .fvar .here
private abbrev zero {F} : Expr F .num := .app (σ := language) .zero .nil

private def filter {F : Ctx} (C : Variable F Kind.cls) : Desc F :=
  .conj (.existsE .num (.equal (.bvar (.there .here)) (nu (.bvar .here))))
    (.rel .belongs (.cons (.bvar .here) (.cons (.fvar C) .nil)))

private def hasSlice {F : Ctx} (c : Variable F Kind.raw) (C : Variable F Kind.cls) : Form F :=
  .existsE .raw (.conj (.rel .below (.cons (.bvar .here) (.cons (.fvar c) .nil)))
    (.forallE .raw (.iff (.rel .member (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil)))
      (.conj (.existsE .num (.equal (.bvar (.there .here)) (nu (.bvar .here))))
        (.rel .belongs (.cons (.bvar .here) (.cons (.fvar C) .nil)))))))

def slices : Form [.raw] := (hasSlice (.there .here) .here).forallFreeTop .cls

private noncomputable def packed {T F} {K : Book F} {Γ : Assumptions F}
    (w : Variable F Kind.raw) (C : Variable F Kind.cls)
    (stored : Record.declaration (.fvar w) (filter C) ∈ K) :
    Proof T K Γ (.forallE .raw (.iff (.rel .member (.cons (.bvar .here) (.cons (.fvar w) .nil))) (filter C))) := by
  apply Proof.allI (p := (member top (.fvar (.there w))).iff (applyAt (filter (.there C)) top))
  have guard := Proof.descriptor (T := T) (Γ := liftHyps .raw Γ)
    (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) stored) top
  let allMarks : Form (.raw::F) :=
    (below (nu (top (s := Kind.num))) (.fvar (.there (.there w)))).forallFreeTop Kind.num
  have marked : Proof T (liftBook .raw K) (liftHyps .raw Γ) allMarks := by
    apply Proof.allI
    apply ScopeNumerals.nuSmall (.declaration (D := filter (.there (.there C))) ?_)
    exact List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.num))
      (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) stored)
  apply Proof.impE (a := guard)
  apply Proof.impE (a := marked)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η hMarks hGuard
  have small := (Formula.satisfies_forallFreeTop η _).mp hMarks
  change (_ ↔ _ ∧ _) at hGuard
  refine ⟨fun h => (hGuard.mp h).2,fun h => hGuard.mpr ⟨?_,h⟩⟩
  obtain ⟨k,e⟩ := h.1
  change η.freeVal .here = M.funcInterp .numeralName (.cons k .nil) at e
  change CutoffReflection.below M (η.freeVal .here) (η.freeVal (.there w))
  rw [e]
  exact small k

private noncomputable def localSlice {T F} {K : Book F} {Γ : Assumptions F}
    (c : Variable F Kind.raw) (C : Variable F Kind.cls) {D : Desc F}
    (active : Record.declaration (.fvar c) D ∈ K) : Proof T K Γ (hasSlice c C) := by
  apply Proof.withNuSmall (.declaration active) zero
  apply Proof.nested (.tail _ active) (.head _) (filter C) []
  let prop : Form (Kind.raw::F) := .conj (below top (.fvar (.there c)))
    (.forallE .raw (.iff (.rel .member (.cons (.bvar .here) (.cons (.fvar .here) .nil))) (filter (.there C))))
  apply existsNewest (p := prop)
  apply Proof.andI (.small (.head _))
  exact packed .here (.there C) (.tail _ (.head _))

noncomputable def atDeclaration {F T K Γ} (c : Variable F .raw) {D : Desc F}
    (active : Record.declaration (.fvar c) D ∈ K) : Proof T K Γ (ScopePath.atNode slices (.fvar c)) := by
  apply Proof.allI (p := hasSlice (.there c) .here)
  apply localSlice (.there c) .here (D := D.weakenFree Kind.cls)
  exact List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.cls)) active

private abbrev original : Raw [.raw,.raw] := .fvar (.there .here)

noncomputable def atNode {T} (w : RawRequest.Setup) (n : Nat) (i : Fin (n+2)) :
    Proof T (w.pathBook n) [] (ScopePath.atNode slices (ScopePath.node original n i)) := by
  apply ScopePath.transport w.secondBook original n slices (by decide) _ i
  have first : Record.declaration (.fvar (.here : Variable [Kind.raw] Kind.raw))
      (w.lower.weakenFree Kind.raw) ∈ w.firstBook := .tail _ (.head _)
  have second : Record.declaration original ((w.lower.weakenFree Kind.raw).weakenFree Kind.raw) ∈ w.secondBook :=
    .tail _ (.tail _ (.tail _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) first))))
  apply atDeclaration (oldRef (n+1) (.there .here)) (D := ((w.lower.weakenFree Kind.raw).weakenFree Kind.raw).renameFree (oldRef (n+1)))
  exact List.mem_append_right _ (List.mem_map_of_mem (f := Record.rename (oldRef (n+1))) second)

theorem spec {F} {M : Model} (η : Env M [] F) (c : Raw F) :
    (ScopePath.atNode slices c).satisfies η ↔ ∀ C : M.Carrier .cls, ∃ w,
      CutoffReflection.below M w (c.eval η) ∧ ∀ z, CutoffReflection.mem M z w ↔
        (∃ n : M.Carrier .num, z = M.funcInterp .numeralName (.cons n .nil)) ∧
        M.relInterp .belongs (.cons z (.cons C .nil)) := by
  apply (Formula.satisfies_substituteFree η _ _).trans
  rfl

end LaverWA0.RawCutNumeralSubsets

/-! Foundation at the first represented cutoff implies numerical induction
for classes in that very Henkin structure, including classes defined with a
recursion graph as parameter. The internal numerical argument can be nonstandard. -/
namespace LaverWA0.RawClassInduction
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation

private abbrev isIn {B F} (x : FirstOrder.Term language B F .raw) (C : FirstOrder.Term language B F .cls) :
    Formula language B F := .rel .belongs (.cons x (.cons C .nil))

/-- The predicate is any class supplied to the finite path and applied to
numeral names. Its successor premise remains an ordinary formula. -/
def sentence {F : Ctx} : Form F := .forallE .cls
  ((isIn (nu (.app (σ := language) .zero .nil)) (.bvar .here)).imp
    ((Formula.forallE (σ := language) Kind.num ((isIn (nu (.bvar .here)) (.bvar (.there .here))).imp
      (isIn (nu (.app (σ := language) .succ (.cons (.bvar .here) .nil))) (.bvar (.there .here))))).imp
      (.forallE .num (isIn (nu (.bvar .here)) (.bvar (.there .here))))))

end LaverWA0.RawClassInduction

/-! Instantiate class induction at a formula with the supplied parameters.
The numerical variable ranges over the number sort of the Henkin structure. -/
namespace LaverWA0.RawFormulaInduction

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

private def params {F : Ctx} : Actual (.num :: F) (.num :: .raw :: F)
  | _, .here => .fvar .here
  | _, .there i => .fvar (.there (.there i))

private def image {F : Ctx} (p : Form (.num :: F)) : Form (.raw :: F) :=
  ((Formula.equal (.fvar (.there .here)) (nu (.fvar .here))).conj (inst p params)).existsFreeTop .num

private abbrev name (M : Model) (i : M.Carrier .num) := M.funcInterp .numeralName (.cons i .nil)
private abbrev zero (M : Model) := M.funcInterp .zero .nil
private abbrev succ (M : Model) (i : M.Carrier .num) := M.funcInterp .succ (.cons i .nil)

/-- The class of numeral names whose indices satisfy the given formula
exists with the original raw, class and numerical parameters in scope. -/
theorem represent {F : Ctx} {M : Model} {T : Theory language}
    (classes : Theory.Models M (WithComprehension T)) (inj : Function.Injective (name M))
    (η : Env M [] F) (p : Form (.num :: F)) :
    ∃ C : M.Carrier .cls, ∀ i : M.Carrier .num,
      M.relInterp .belongs (.cons (name M i) (.cons C .nil)) ↔ p.satisfies (η.pushFree i) := by
  obtain ⟨C,mem⟩ := classOfFormula (image p) (classes _ (.classOf _)) η
  refine ⟨C,fun i => (mem _).trans ?_⟩
  apply (Formula.satisfies_existsFreeTop _ _).trans
  have equiv (j : M.Carrier .num) :
      (inst p params).satisfies (((η.pushFree (sort := Kind.raw) (name M i)).pushFree (sort := Kind.num) j)) ↔
        p.satisfies (η.pushFree j) := by
    apply (Formula.satisfies_substituteFree ..).trans
    apply Iff.of_eq
    apply congrArg (fun env => p.satisfies env)
    exact Env.ext (fun v => nomatch v) (fun v => by cases v <;> rfl)
  constructor
  · rintro ⟨j,hj,h⟩
    have same : i = j := inj hj
    exact same ▸ (equiv j).mp h
  · exact fun h => ⟨i,rfl,(equiv i).mpr h⟩

theorem induct {F G : Ctx} {M : Model} {T : Theory language}
    (classes : Theory.Models M (WithComprehension T)) (inj : Function.Injective (name M))
    {ξ : Env M [] G} (ind : RawClassInduction.sentence.satisfies ξ)
    (η : Env M [] F) (p : Form (.num :: F))
    (base : p.satisfies (η.pushFree (zero M)))
    (step : ∀ i : M.Carrier .num, p.satisfies (η.pushFree i) → p.satisfies (η.pushFree (succ M i))) :
    ∀ i : M.Carrier .num, p.satisfies (η.pushFree i) := by
  obtain ⟨C,h⟩ := represent classes inj η p
  exact fun i => (h i).mp (ind C ((h _).mpr base)
    (fun j hj => (h _).mpr (step j ((h _).mp hj))) i)

end LaverWA0.RawFormulaInduction
