import Mathlib.Order.MinMax
import WA0Beeper.Compiler.Bisimulation

/-! Derive the witness property of an actual outer declaration, close its
numerical parameters, and transport the resulting unary property along
every edge of the scope's finite path. -/
namespace LaverWA0.RawTerminalPull

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
variable {F A : Ctx} {T : Theory language} {K : Book F} {Γ : Assumptions F}

private abbrev newest {F s} : Expr (s::F) s := .fvar .here

/-- A marked tuple from the current scope may contain arbitrary numbers
and any raw objects whose smallness has been recorded. -/
def localizedWitness (p : Form (.raw :: A)) (c : Raw F) (σ : Actual A F) : Form F :=
  ((below newest (c.weakenFree Kind.raw)).conj (pullNext p σ)).existsFreeTop Kind.raw

def atWitness {p : Form (.raw::A)} (visible : transparent p = true)
    {c : Raw F} (outer : Record.outer c ∈ K) {σ : Actual A F} (anchors : Anchored K c σ)
    (w : Raw F) (hw : inst p (VariableSubstitution.cons w σ) ∈ Γ) :
    Proof T K Γ (localizedWitness p c σ) := by
  apply Proof.pull outer p visible σ anchors w hw
  exact existsNewest (.andI (.small (.head _)) (.hypothesis (.head _)))

private def shift {s : Kind} (σ : Actual A F) : Actual A (s::F) := fun i => (σ i).weakenFree s

private theorem shiftAnchors {c : Raw F} {σ : Actual A F} (h : Anchored K c σ) (s : Kind) :
    Anchored (liftBook s K) (c.weakenFree s) (shift σ) := by
  intro t i
  cases h i with
  | number => exact .number _
  | marked _ marked => exact .marked _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken s)) marked)

private abbrev valuation {M : Model} (η : Env M [] F) (σ : Actual A F) :=
  η.pullback (Substitution.free_map σ)

private theorem shifted {M : Model} (η : Env M [] F) (σ : Actual A F) {s} (v : M.Carrier s) :
    valuation (η.pushFree v) (shift σ) = valuation η σ := by
  apply Env.ext
  · intro _ i; cases i
  intro t i
  exact FirstOrder.Term.eval_weakenFree η v (σ i)

private theorem localized_spec {M : Model} (η : Env M [] F) (p : Form (.raw::A)) (c : Raw F) (σ : Actual A F) :
    (localizedWitness p c σ).satisfies η ↔ ∃ v : M.Carrier Kind.raw,
      M.relInterp .below (.cons v (.cons (c.eval η) .nil)) ∧ p.satisfies ((valuation η σ).pushFree v) := by
  rw [localizedWitness,Formula.satisfies_existsFreeTop]
  apply exists_congr; intro v
  change (_ ∧ _) ↔ _
  rw [WitnessClosure.pullNext_spec]
  change (M.relInterp .below (.cons v (.cons ((c.weakenFree Kind.raw).eval (η.pushFree v)) .nil)) ∧ _) ↔ _
  rw [FirstOrder.Term.eval_weakenFree]

def law (p : Form (.raw::A)) (c : Raw F) (σ : Actual A F) : Form F :=
  ((pullNext p σ).existsFreeTop Kind.raw).imp (localizedWitness p c σ)

/-- The formula-level witness law follows from the outer declaration and
the localized arguments using a genuine pull inside an existential elimination. -/
noncomputable def terminal {c : Raw F} (out : Record.outer c ∈ K) (p : Form (.raw::A))
    (vis : transparent p = true) {σ : Actual A F} (args : Anchored K c σ) : Proof T K Γ (law p c σ) := by
  apply Proof.impI
  apply Proof.existsE (p := pullNext p σ) (.hypothesis (.head _))
  apply Proof.impE (p := localizedWitness p (c.weakenFree Kind.raw) (shift σ))
  · apply Proof.kernel (ScopeCollection.logic _ ?_)
    intro M η h
    let old : Env M [] F := ⟨η.boundVal,fun i => η.freeVal (.there i)⟩
    have eq : old.pushFree (η.freeVal (.here : Variable (.raw::F) _)) = η := by
      apply Env.ext
      · intro _ i; cases i
      intro t i; cases i <;> rfl
    rw [← eq] at h ⊢
    rw [Formula.satisfies_weakenFree]
    rw [localized_spec] at h ⊢
    rw [FirstOrder.Term.eval_weakenFree,shifted] at h
    exact h
  · apply atWitness vis (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) out)
      (shiftAnchors args _) newest
    have eq : (fun {t} (i : Variable (.raw::A) t) => VariableSubstitution.liftFree Kind.raw σ i) =
        (fun {t} (i : Variable (.raw::A) t) => VariableSubstitution.cons newest (shift σ) i) := by
      funext t i; cases i <;> rfl
    rw [← eq]
    exact .head _

/-- A finite telescope of unrestricted numerical parameters. The body may
contain class quantifiers. Already marked raw parameters may also be supplied
to the open version. -/
inductive Numerical : Ctx → Type where
  | test {A : Ctx} (p : Form (.raw::A)) (visible : transparent p = true) : Numerical A
  | number {A : Ctx} (rest : Numerical (.num::A)) : Numerical A

def Numerical.form : {A F : Ctx} → Numerical A → Raw F → Actual A F → Form F
  | _, _, .test p _, c, σ => law p c σ
  | _, _, .number rest, c, σ =>
    (rest.form (c.weakenFree Kind.num) (VariableSubstitution.liftFree Kind.num σ)).forallFreeTop Kind.num

noncomputable def Numerical.prove (test : Numerical A) (c : Raw F) (out : Record.outer c ∈ K)
    (σ : Actual A F) (h : Anchored K c σ) : Proof T K Γ (test.form c σ) := by
  induction test generalizing F with
  | test p vis => exact terminal out p vis h
  | number _ ih =>
    apply Proof.allI
    apply ih _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.num)) out)
    intro t i
    cases i with
    | here => exact .number _
    | there i => exact shiftAnchors h Kind.num i

def Numerical.holds {M : Model} : {A : Ctx} → Numerical A → M.Carrier Kind.raw → Env M [] A → Prop
  | _, .test p _, c, η => (∃ v : M.Carrier Kind.raw, p.satisfies (η.pushFree v)) →
      ∃ v : M.Carrier Kind.raw, M.relInterp .below (.cons v (.cons c .nil)) ∧ p.satisfies (η.pushFree v)
  | _, .number rest, c, η => ∀ n : M.Carrier Kind.num, rest.holds c (η.pushFree n)

theorem Numerical.spec {M : Model} (p : Numerical A) (c : Raw F) (σ : Actual A F) (η : Env M [] F) :
    (p.form c σ).satisfies η ↔ p.holds (c.eval η) (valuation η σ) := by
  induction p generalizing F with
  | test P vis =>
    change (_ → _) ↔ (_ → _)
    apply imp_congr _ (localized_spec η P c σ)
    rw [Formula.satisfies_existsFreeTop]
    exact exists_congr (fun v => WitnessClosure.pullNext_spec η P σ v)
  | number rest ih =>
    change (Formula.forallFreeTop _ _).satisfies η ↔ _
    rw [Formula.satisfies_forallFreeTop]
    apply forall_congr'; intro n
    rw [ih,FirstOrder.Term.eval_weakenFree]
    apply Iff.of_eq; congr 1
    apply Env.ext
    · intro _ i; cases i
    intro t i
    cases i with
    | here => rfl
    | there j => exact FirstOrder.Term.eval_weakenFree η n (σ j)

def Numerical.unary (test : Numerical []) : Form [Kind.raw] :=
  test.form newest VariableSubstitution.empty

private def variableOnly {B F : Ctx} {t} (x : FirstOrder.Term language B F t) : Prop :=
  (∃ i, x = .bvar i) ∨ ∃ i, x = .fvar i

private abbrev variableImages {Z B F : Ctx} (v : VariableSubstitution language Z B F) :=
  ∀ {t} (i : Variable Z t), variableOnly (v i)

private theorem variableTerm {B F : Ctx} {t} {x : FirstOrder.Term language B F t} (h : variableOnly x) :
    transparentTerm x = true := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl

private theorem wkBound {B F : Ctx} {t} {x : FirstOrder.Term language B F t}
    (h : variableOnly x) (s : Kind) : variableOnly (x.weakenBound s) := by
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

private theorem wkFree {B F : Ctx} {t} {x : FirstOrder.Term language B F t}
    (h : variableOnly x) (s : Kind) : variableOnly (x.weakenFree s) := by
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

section
variable {B G C : Ctx} (l : VariableSubstitution language B C G) (r : VariableSubstitution language F C G)
variable (left : variableImages l) (right : variableImages r)

mutual
private theorem clearTerm (left : variableImages l) (right : variableImages r) {t} (x : FirstOrder.Term language B F t) :
    transparentTerm (x.substituteMapped l r) = transparentTerm x := by
  match x with
  | .bvar i => exact variableTerm (left i)
  | .fvar i => exact variableTerm (right i)
  | .app f xs =>
    have same := clearArgs left right xs
    cases f <;> simp only [FirstOrder.Term.substituteMapped,transparentTerm] <;> exact same
termination_by structural x

private theorem clearArgs (left : variableImages l) (right : variableImages r) {ss} (xs : Arguments language B F ss) :
    transparentArgs (xs.substituteMapped l r) = transparentArgs xs := by
  match xs with
  | .nil => rfl
  | .cons x rest => simp only [Arguments.substituteMapped,transparentArgs,clearTerm left right x,
      clearArgs left right rest]
termination_by structural xs
end

include left right in
theorem clearFormula (p : Formula language B F) :
    transparent (p.substituteMapped l r) = transparent p := by
  induction p generalizing G C with
  | truth | falsum => rfl
  | rel _ xs => exact clearArgs l r left right xs
  | equal _ _ => simp only [Formula.substituteMapped,transparent,clearTerm l r left right]
  | neg _ ih => exact ih _ _ left right
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [Formula.substituteMapped,transparent,ih l r left right,jh l r left right]
  | forallE s p ih | existsE s p ih =>
    apply ih
    · intro t i
      cases i with
      | here => exact .inl ⟨_,rfl⟩
      | there i => exact wkBound (left i) s
    · intro t i; exact wkBound (right i) s
end

theorem transparentRename {B F G : Ctx} (q : Formula language B F) (ρ : VariableRenaming F G) :
    transparent (q.renameFree ρ) = transparent q := by
  change transparent (q.renameMapped _ _) = _
  rw [← Formula.substituteMapped_of_renaming]
  apply clearFormula
  · intro _ i; exact .inl ⟨_,rfl⟩
  · intro _ i; exact .inr ⟨_,rfl⟩

private theorem clearAbstract {B F : Ctx} {s : Kind} (q : Formula language B (s::F)) :
    transparent q.abstractFreeTop = transparent q := by
  apply clearFormula
  · intro _ i; exact .inl ⟨_,rfl⟩
  · intro t i; cases i with
    | here => exact .inl ⟨_,rfl⟩
    | there i => exact .inr ⟨_,rfl⟩

private theorem newVars (s : Kind) {σ : Actual A F} (h : variableImages σ) :
    variableImages (VariableSubstitution.liftFree s σ) := by
  intro t i
  cases i with
  | here => exact .inr ⟨_,rfl⟩
  | there i => exact wkFree (h i) s

private theorem visibleForm (test : Numerical A) {c : Raw F} (hc : variableOnly c) {σ : Actual A F}
    (h : variableImages σ) : transparent (test.form c σ) = true := by
  induction test generalizing F with
  | test p hp =>
    have body : transparent (pullNext p σ) = true :=
      (clearFormula _ _ (fun i => .inl ⟨i,rfl⟩) (newVars _ h) p).trans hp
    change transparent (((pullNext p σ).existsFreeTop _).imp
      (((below newest (c.weakenFree Kind.raw)).conj (pullNext p σ)).existsFreeTop _)) = true
    simp only [transparent,Formula.existsFreeTop,clearAbstract,body,below,transparentArgs,
      transparentTerm,variableTerm (wkFree hc Kind.raw),Bool.and_self]
  | number more ih =>
    change transparent (Formula.forallE Kind.num _) = true
    rw [transparent,clearAbstract]
    exact ih (wkFree hc _) (newVars _ h)

theorem Numerical.visible (test : Numerical []) : transparent test.unary = true :=
  visibleForm test (.inr ⟨_,rfl⟩) (fun i => nomatch i)

private abbrev original : Raw [.raw,.raw] := .fvar (.there .here)

private theorem outerAt (w : RawRequest.Setup) (n : Nat) :
    Record.outer (original.renameFree (oldRef (n+1))) ∈ w.pathBook n := by
  have first : Record.outer (.fvar (.here : Variable [Kind.raw] _)) ∈ w.firstBook := .head _
  have old := List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) first
  have second : Record.outer original ∈ w.secondBook := .tail _ (List.mem_append_right _ old)
  exact List.mem_append_right _ (List.mem_map_of_mem (f := Record.rename (oldRef (n+1))) second)

/-- Universal closure turns the transported witness property into a unary
formula. The source endpoint is the old outer declaration in this same
split book. Graph transfer gives the property at every earlier node. -/
noncomputable def atNode (w : RawRequest.Setup) (n : Nat) (test : Numerical [])
    {Γ} (i : Fin (n+2)) :
    Proof T (w.pathBook n) Γ (ScopePath.atNode test.unary (ScopePath.node original n i)) := by
  apply ScopePath.transport w.secondBook original n test.unary test.visible _ i
  let c := original.renameFree (oldRef (n+1))
  apply Proof.impE (a := test.prove c (outerAt w n) VariableSubstitution.empty (fun i => nomatch i))
  apply Proof.kernel (ScopeCollection.logic _ ?_)
  intro M η h
  have src := (test.spec c _ η).mp h
  apply (Formula.satisfies_substituteFree η _ test.unary).mpr
  apply (test.spec newest _ _).mpr
  have unique : ∀ (a b : Env M [] []), a = b :=
    fun _ _ => Env.ext (fun i => nomatch i) (fun i => nomatch i)
  rw [unique (valuation η VariableSubstitution.empty) Env.empty] at src
  generalize valuation _ _ = arg
  rw [unique arg Env.empty]
  exact src

end LaverWA0.RawTerminalPull

/-! Register one binary witness relation at the terminal declaration. Its
universal, guarded input law is a unary property of the cutoff and can
therefore be carried backwards along the common path graph. -/
namespace LaverWA0.RawTerminalCollection

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (Setup)

private abbrev noFree {F : Ctx} : VariableRenaming ([] : Ctx) F := fun i => nomatch i
abbrev liftTo (B : BinaryDesc []) (F : Ctx) := B.renameFree (noFree (F := F))

/-- The two binders of B are the proposed witness and the input, respectively.
The sole free slot of the whole formula is the cutoff. -/
def law (B : BinaryDesc []) : Form [.raw] :=
  .forallE .raw (.imp (.conj (.rel .below (.cons (.bvar .here) (.cons (.fvar .here) .nil)))
    (.existsE .raw (liftTo B [.raw]))) (.existsE .raw (.conj
      (.rel .below (.cons (.bvar .here) (.cons (.fvar .here) .nil))) (liftTo B [.raw]))))

private abbrev Holds {M : Model} (B : BinaryDesc []) :=
  (WitnessClosure.Registration.mk [] B (Env.empty (M := M))).Holds

private theorem frozen {F : Ctx} {M : Model} (B : BinaryDesc []) (η : Env M [] F) (u v) :
    (WitnessClosure.Registration.mk F (liftTo B F) η).Holds u v ↔ Holds B u v :=
  WitnessClosure.Registration.rename_holds B Env.empty η noFree (fun i => nomatch i) u v

theorem law_spec {F : Ctx} {M : Model} (B : BinaryDesc []) (c : Raw F) (η : Env M [] F) :
    (ScopePath.atNode (law B) c).satisfies η ↔ ∀ u : M.Carrier .raw,
      CutoffReflection.below M u (c.eval η) ∧ (∃ v, Holds B u v) →
        ∃ v, CutoffReflection.below M v (c.eval η) ∧ Holds B u v := by
  apply (Formula.satisfies_substituteFree η _ _).trans
  apply forall_congr'
  intro u

  apply imp_congr
  · exact and_congr Iff.rfl (exists_congr (fun v => frozen B _ u v))
  · apply exists_congr
    intro v
    exact and_congr Iff.rfl (frozen B _ u v)

private theorem lift_rename {F G : Ctx} (B : BinaryDesc []) (f : VariableRenaming F G) :
    (liftTo B F).renameFree f = liftTo B G := by
  change Formula.renameMapped _ _ (Formula.renameMapped _ _ B) = Formula.renameMapped _ _ B
  rw [Formula.renameMapped_comp]
  congr 1
  funext s v
  cases v

/-- Collection accepts its smallness proof as a logical premise. The input
is universally quantified after the relation has been registered. -/
noncomputable def terminal {T F} {K : Book F} {Γ : Assumptions F} {c : Raw F}
    (B : BinaryDesc []) (outer : Record.outer c ∈ K) (reg : Record.registered c (liftTo B F) ∈ K) :
    Proof T K Γ (ScopePath.atNode (law B) c) := by
  let f : VariableRenaming F (.raw::F) := VariableRenaming.weaken Kind.raw
  let c' := c.weakenFree Kind.raw
  have old := List.mem_map_of_mem (f := Record.rename f) outer
  have entry := List.mem_map_of_mem (f := Record.rename f) reg
  change Record.registered c' ((liftTo B F).renameFree f) ∈ liftBook .raw K at entry
  rw [lift_rename] at entry
  let u : Raw (.raw::F) := .fvar .here
  have closed := Proof.allI (K := K) (Γ := Γ) (Proof.collect (T := T) old entry u)
  apply Proof.impE (a := closed)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η h
  apply (law_spec B c η).mpr
  intro x premise
  let now := η.pushFree (sort := Kind.raw) x
  have branch := (Formula.satisfies_forallFreeTop η _).mp h x
  have point : c'.eval now = c.eval η := Term.eval_weakenFree η x c
  have atW := WitnessClosure.atWitness_spec now (liftTo B (.raw::F)) u
  have existsW : (someWitness (liftTo B (.raw::F)) u).satisfies now :=
    (Formula.satisfies_existsFreeTop now _).mpr (premise.2.imp fun v hv =>
      (atW v).mpr ((frozen B now x v).mpr hv))
  have marked : (below u c').satisfies now := by
    change CutoffReflection.below M x (c'.eval now)
    rw [point]
    exact premise.1
  obtain ⟨v,small,hit⟩ := (Formula.satisfies_existsFreeTop now _).mp (branch ⟨marked,existsW⟩)
  refine ⟨v,?_,(frozen B now x v).mp ((atW v).mp hit)⟩
  change CutoffReflection.below M v ((c'.weakenFree Kind.raw).eval (now.pushFree v)) at small
  simpa only [Term.eval_weakenFree,point] using small

private abbrev c : Raw [.raw,.raw] := .fvar (.there .here)

/-- The identical registered relation works at all path nodes. Quantifiers
inside it may range over classes. Visibility excludes hidden path constants. -/
noncomputable def atPoint {T} (w : Setup) (B : BinaryDesc []) (registered : B ∈ w.lowerRelations)
    (visible : transparent B = true) (n : Nat) {Γ} (i : Fin (n+2)) :
    Proof T (w.pathBook n) Γ (ScopePath.atNode (law B) (ScopePath.node c n i)) := by
  let c₀ : Raw [.raw] := .fvar .here
  have e₀ : Record.registered c₀ (B.weakenFree Kind.raw) ∈ w.firstBook := by
    right; right; right
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun R : BinaryDesc [] => Record.registered c₀ (R.weakenFree Kind.raw)) registered)
  have emptyEq : B.weakenFree Kind.raw = liftTo B [.raw] := by
    change Formula.renameMapped _ _ B = Formula.renameMapped _ _ B
    congr 1
    funext s v
    cases v
  rw [emptyEq] at e₀
  have o₀ : Record.outer c₀ ∈ w.firstBook := List.mem_cons_self
  have r₁ := List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) e₀
  have e₁ : Record.registered c (liftTo B [.raw,.raw]) ∈ w.secondBook := by
    apply List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ ?_)))
    change Record.registered c ((liftTo B [.raw]).renameFree (VariableRenaming.weaken Kind.raw)) ∈ _ at r₁
    rwa [lift_rename] at r₁
  have o₁ : Record.outer c ∈ w.secondBook := .tail _ (.tail _ (.tail _
    (List.mem_append_right _ (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) o₀))))
  let dest := c.renameFree (oldRef (n+1))
  have last {r : Record [.raw,.raw]} (h : r ∈ w.secondBook) :
      Record.rename (oldRef (n+1)) r ∈ w.pathBook n := by
    have mem := List.mem_map_of_mem (f := Record.rename (oldRef (n+1))) h
    unfold Setup.pathBook splitBook
    simp only [List.mem_cons,List.mem_append]
    tauto
  have reg := last e₁
  change Record.registered dest ((liftTo B [.raw,.raw]).renameFree (oldRef (n+1))) ∈ _ at reg
  rw [lift_rename] at reg
  have clear : transparent (law B) = true := by
    simp [law,liftTo,transparent,transparentArgs,transparentTerm,RawTerminalPull.transparentRename,visible]
  exact ScopePath.transport w.secondBook c n (law B) clear (terminal B (last o₁) reg) i

end LaverWA0.RawTerminalCollection

/-! The lower declaration can itself represent its entire small region.
This property has just one raw parameter and transfers back along every
edge of the finite path. -/
namespace LaverWA0.RawTerminalRestriction

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (PathNames Setup)

end LaverWA0.RawTerminalRestriction

namespace LaverWA0.RawTerminalRestriction
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawRequest (PathNames Setup)

private abbrev pairArgs {F} (lo hi : Raw F) : Actual [.raw,.raw] F :=
  VariableSubstitution.cons lo (VariableSubstitution.cons hi VariableSubstitution.empty)

private def cuts : Form [.raw,.raw] :=
  .forallE .raw (.imp (.rel .below (.cons (.bvar .here) (.cons (.fvar .here) .nil)))
    (.forallE .cls (.existsE .raw (.conj (.rel .below (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil)))
      (.forallE .raw (.iff (.rel .member (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil)))
        (.conj (.rel .member (.cons (.bvar .here) (.cons (.bvar (.there (.there (.there .here)))) .nil)))
          (.rel .belongs (.cons (.bvar .here) (.cons (.bvar (.there (.there .here))) .nil))))))))))

abbrev classLaw {F} (lo hi : Raw F) := inst cuts (pairArgs lo hi)

/-- Both endpoints of the restriction law follow the common split graph.
The late class stays bound inside the formula at every application of move. -/
def earlier {F T} {K : Book F} {Γ : Assumptions F} {g : Cls F} {x y z : Raw F}
    (left : Record.graph g x y ∈ K) (right : Record.graph g y z ∈ K)
    (after : Proof T K Γ (classLaw y z)) : Proof T K Γ (classLaw x y) := by
  apply Proof.impE (a := after)
  apply Proof.iffR
  apply Proof.move cuts (by decide) (pairArgs x y) (pairArgs y z) (g := g)
  constructor
  · intro s hs
    exact .inl (by simpa using hs)
  · intro v
    cases v with | there v => cases v with | there v => cases v
  · intro v
    cases v with
    | here => exact left
    | there v => cases v with
      | here => exact right
      | there v => cases v

end LaverWA0.RawTerminalRestriction

/-! Extract a finite source derivation once, then discharge its leaves at
a common, possibly longer, finite path. Each leaf uses the names of that
actual path in the same pair of outer declarations. -/
namespace LaverWA0.RawEventualSupport

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawBisimulation (PairTest hereditary)

theorem finiteThreshold {α : Type*} {P : Nat → α → Prop} {n : Nat} (L : List α)
    (leaf : ∀ a ∈ L, ∃ b ≥ n, ∀ N ≥ b, P N a) :
    ∃ b ≥ n, ∀ N ≥ b, ∀ a ∈ L, P N a := by
  induction L with
  | nil => exact ⟨n,le_rfl,by simp⟩
  | cons a as ih =>
    obtain ⟨first,base,atFirst⟩ := leaf a (.head _)
    obtain ⟨rest,_,atRest⟩ := ih (fun t ht => leaf t (.tail _ ht))
    refine ⟨max first rest,base.trans (Nat.le_max_left ..),?_⟩
    intro N big t mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact atFirst N ((Nat.le_max_left ..).trans big)
    · exact atRest N ((Nat.le_max_right ..).trans big) t tail

end LaverWA0.RawEventualSupport

/-! Class-comprehension leaves in one shared path. Give the defining formula
all its old parameters, followed by the actual graph and cutoff parameters.
The hereditary interpretation of raw equality and membership is definable
by the same procedure, including under class quantifiers. -/
namespace LaverWA0.RawEventualLaws

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawEventualSupport
open RawBisimulation (PairTest hereditary)

private abbrev Fml (B : Ctx) := Formula language B []

private def leftVar {F G : Ctx} {s : Kind} : Variable F s → Variable (F ++ G) s
  | .here => .here
  | .there v => .there (leftVar v)

private def rightVar (F : Ctx) {G : Ctx} {s : Kind} (v : Variable G s) : Variable (F ++ G) s :=
  match F with
  | [] => v
  | _ :: rest => .there (rightVar rest v)

def bindParams {F : Ctx} (p : Form F) : Fml F :=
  p.substitute (.map VariableSubstitution.empty (fun i => .bvar i))

private def parameters {M : Model} {F G : Ctx} (ρ : Assignment M F) (σ : Assignment M G) :
    Assignment M (F ++ G) := by
  induction F with
  | nil => exact σ
  | cons t F ih =>
    apply Assignment.push (ρ .here)
    exact ih (fun i => ρ (.there i))

private theorem left_spec {M : Model} {F G : Ctx} (ρ : Assignment M F) (σ : Assignment M G)
    {s} (v : Variable F s) : parameters ρ σ (leftVar v) = ρ v := by
  induction v with
  | here => rfl
  | there v ih => exact ih (fun i => ρ (.there i))

private theorem right_spec {M : Model} {F G : Ctx} (ρ : Assignment M F) (σ : Assignment M G)
    {s} (v : Variable G s) : parameters ρ σ (rightVar F v) = σ v := by
  induction F with
  | nil => rfl
  | cons _ F ih => exact ih (fun i => ρ (.there i))

def openBody {F G : Ctx} (s : RawRequest.PathNames G) (p : Fml F) : Form (F ++ G) :=
  (s.formula p).substitute (.map (fun v => .fvar (leftVar v)) (fun v => .fvar (rightVar F v)))

private def scopedEnv {M : Model} {F G : Ctx} (s : RawRequest.PathNames G)
    (ρ : Assignment M F) (σ : Assignment M G) : Env (s.model M σ) F [] :=
  ⟨ρ,fun i => nomatch i⟩

private theorem open_spec {M : Model} {F G : Ctx} (s : RawRequest.PathNames G) (p : Fml F)
    (ρ : Assignment M F) (σ : Assignment M G) :
    (openBody s p).satisfies (⟨(fun i => nomatch i),parameters ρ σ⟩ : Env M [] _) ↔
      p.satisfies (scopedEnv s ρ σ) := by
  apply (Formula.satisfies_substitute ..).trans
  let η : Env M F G := ⟨ρ, σ⟩
  have h : (⟨(fun i => nomatch i),parameters ρ σ⟩ : Env M [] _).pullback
      (.map (fun v => .fvar (leftVar v)) (fun v => .fvar (rightVar F v))) = η := by
    apply Env.ext
    · exact fun v => left_spec ρ σ v
    · exact fun v => right_spec ρ σ v
  rw [h]
  exact s.formula_spec η p

theorem bind_spec {M : Model} {F : Ctx} (p : Form F) (η : Env M F [])
    (θ : Env M [] F) (same : ∀ {t} (i : Variable F t), η.boundVal i = θ.freeVal i) :
    (bindParams p).satisfies η ↔ p.satisfies θ := by
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.of_eq
  apply congrArg (fun ξ => p.satisfies ξ)
  apply Env.ext
  · intro _ i; cases i
  · exact same

/-- The defining class for the rebound formula can use all original
parameters and all the actual path names. -/
theorem classAt {M : Model} {F G : Ctx} (s : RawRequest.PathNames G)
    (p : Fml (.raw :: F)) (σ : Assignment M G)
    (ax : (comprehension (openBody s p)).TrueIn M) (ρ : Assignment M F) :
    ∃ C : M.Carrier .cls, ∀ x : M.Carrier .raw,
      M.relInterp .belongs (.cons x (.cons C .nil)) ↔
        p.satisfies (scopedEnv s (Assignment.push x ρ) σ) := by
  obtain ⟨C,hC⟩ := classOfFormula (openBody s p) ax ⟨(fun i => nomatch i),parameters ρ σ⟩
  exact ⟨C,fun x => (hC x).trans (open_spec s p (Assignment.push x ρ) σ)⟩

end LaverWA0.RawEventualLaws

/-! A shared path supplies adjacent transfer for every closed pure-set formula.
Its quantifiers are still relativized to the two different cutoffs. -/
namespace LaverWA0.RawEventualStage

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawRequest (Setup)

/-- All raw and numerical inputs to the primitive numeral-membership rule
are bound inside this statement, including nonstandard numerical inputs. -/
def numeralLaw (F : Ctx) : Form F :=
  let x : Raw (.num::.raw::F) := .fvar (.there .here)
  let n : Expr (.num::.raw::F) .num := .fvar .here
  (((member x (nu n)).iff (numeralMembers x n)).forallFreeTop Kind.num).forallFreeTop Kind.raw

def numeralProof {F T} {K : Book F} {Γ : Assumptions F} : Proof T K Γ (numeralLaw F) :=
  .allI (.allI (.nuMembers _ _))

theorem numeralSpec {M : Model} {F : Ctx} (η : Env M [] F) :
    (numeralLaw F).satisfies η ↔ ∀ z : M.Carrier .raw, ∀ n : M.Carrier .num,
      CutoffReflection.mem M z (M.funcInterp .numeralName (.cons n .nil)) ↔
        ∃ k, z = M.funcInterp .numeralName (.cons k .nil) ∧ ScopeNumerals.Less M k n := by
  apply (Formula.satisfies_forallFreeTop η _).trans
  apply forall_congr'; intro x
  apply (Formula.satisfies_forallFreeTop (η.pushFree x) _).trans
  apply forall_congr'; intro n
  apply iff_congr Iff.rfl
  exact ScopeNumerals.members_spec ((η.pushFree x).pushFree n) _ _

abbrev relation := RawRelationCodes.classPairs RawRelationCodes.coordinates

theorem readSame {F} (s : RawRequest.PathNames F) (M : Model) (ρ : Assignment M F) :
    RawBisimulation.read (s.model M ρ) relation = RawBisimulation.read M relation := by
  funext c x y
  apply propext
  exact (RawRelationCodes.read_spec (s.model M ρ) _ c x y).trans
    (Iff.rfl.trans (RawRelationCodes.read_spec M RawRelationCodes.coordinates c x y).symm)

end LaverWA0.RawEventualStage

/-! Hereditary leaves in the actual shared path. Quotient equality and
membership congruence hold at every length. Base extensionality requires
only that two distinguishable small names have a small distinguishing test. -/
namespace LaverWA0.RawEventualHeredity

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation RawEventualSupport
open RawRelationCodes (classPairs coordinates)

abbrev relation := classPairs coordinates

private abbrev slots {F : Ctx} (x y : Raw F) : Actual [Kind.raw,.raw] F :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)

private def eqOpen : Form [Kind.raw,.raw] :=
  (equalityPattern relation).substitute (.map
    (slots (.fvar .here) (.fvar (.there .here))) VariableSubstitution.empty)

/-- Hereditary equality at two raw terms in an arbitrary source scope. -/
def nameEquality {F : Ctx} (x y : Raw F) : Form F := inst eqOpen (slots x y)

theorem nameEquality_spec {M : Model} {F : Ctx} (η : Env M [] F) (x y : Raw F) :
    (nameEquality x y).satisfies η ↔
      Equal (CutoffReflection.mem M) (read M relation) (x.eval η) (y.eval η) := by
  apply (Formula.satisfies_substituteFree ..).trans
  apply (Formula.satisfies_substitute ..).trans
  apply Iff.trans _ (equalityPattern_spec M relation (x.eval η) (y.eval η))
  apply Iff.of_eq
  apply congrArg (fun e => (equalityPattern relation).satisfies e)
  apply Env.ext
  · intro _ i
    cases i with | here => rfl | there j => cases j with | here => rfl | there k => cases k
  · intro _ i; cases i

/-- One simultaneous move gives functionality on representatives actually
recorded at this key, and reflects equality as well. Both raw operands can
be arbitrary terms in the current scope. -/
def recordedFunctionality {T F} {K : Book F} {Γ : Assumptions F} {g : Cls F}
    {x x' y y' : Raw F} (first : Record.graph g x y ∈ K) (second : Record.graph g x' y' ∈ K) :
    Proof T K Γ ((nameEquality x x').iff (nameEquality y y')) := by
  apply Proof.move eqOpen (by decide) (slots x x') (slots y y') (g := g)
  constructor
  · intro t occurs
    rcases List.mem_cons.mp occurs with rfl | rest
    · exact Or.inl rfl
    · exact Or.inl (List.mem_singleton.mp rest)
  · intro i; cases i with | there j => cases j with | there k => cases k
  · intro i
    cases i with
    | here => exact first
    | there j => cases j with | here => exact second | there k => cases k

private abbrev v {B F : Ctx} (i : Variable B .raw) : FirstOrder.Term language B F .raw := .bvar i
private def mem {B F} (x p : FirstOrder.Term language B F .raw) : Formula language B F :=
  .rel .member (.cons x (.cons p .nil))

/-- Register this one binary relation before splitting. For input p it
asks for a witness which distinguishes two actual members of p. -/
def distinction : BinaryDesc [] :=
  let x := v (F := []) (.there .here : Variable [Kind.raw,.raw,.raw,.raw] .raw)
  let y := v (F := []) (.here : Variable [Kind.raw,.raw,.raw,.raw] .raw)
  let z := v (F := []) (.there (.there .here) : Variable [Kind.raw,.raw,.raw,.raw] .raw)
  let p := v (F := []) (.there (.there (.there .here)) : Variable [Kind.raw,.raw,.raw,.raw] .raw)
  .existsE .raw (.existsE .raw ((mem x p).conj ((mem y p).conj
    (.neg ((binary (membershipPattern relation) z x).iff (binary (membershipPattern relation) z y))))))

/-- Local unordered pairs, stated only at the terminal cutoff's one free
raw slot. No label for a path or a graph occurs in this formula. -/
def smallPairs : Form [.raw] :=
  let small {B : Ctx} (x : FirstOrder.Term language B [.raw] .raw) : Formula language B [.raw] :=
    .rel .below (.cons x (.cons (.fvar .here) .nil))
  .forallE .raw ((small (v .here)).imp (.forallE .raw ((small (v .here)).imp
    (.existsE .raw ((small (v .here)).conj (.forallE .raw
      ((mem (v .here) (v (.there .here))).iff
        ((Formula.equal (v .here) (v (.there (.there (.there .here))))).disj
          (.equal (v .here) (v (.there (.there .here))))))))))))


end LaverWA0.RawEventualHeredity

/-! One registered relation makes all discrepancies with a von Neumann
numeral visible below the first cutoff. Its definition is independent of
the numeral, the path length, and the objects subsequently compared. -/
namespace LaverWA0.RawEventualCalibration

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation
open RawRequest (Setup)
open RawEventualStage (relation)

/-- For input a, seek a raw member that is inequivalent to every numeral. -/
def foreignMember : BinaryDesc [] :=
  .conj (.rel .member (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil)))
    (.forallE .num (.neg (binary (equalityPattern relation) (.bvar (.there .here)) (nu (.bvar .here)))))

abbrev zero := ArithmeticPath.lawSentence (ArithmeticPath.Law.zero (s := ArithmeticPath.canonical))
abbrev successor := ArithmeticPath.lawSentence (ArithmeticPath.Law.succ (s := ArithmeticPath.canonical))


end LaverWA0.RawEventualCalibration

/-! Replay a finite numerical derivation whose actual support consists of
the translated instances proved here. The same declaration, split key and
cutoffs are used throughout, including in the premises of a cut. -/
namespace LaverWA0.RawSharedPath

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawRequest (Setup)
open RawBisimulation (hereditary)
open RawEventualStage (relation)

abbrev theory := WithComprehension ScopeArithmetic.PA

end LaverWA0.RawSharedPath
