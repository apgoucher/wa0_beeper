import WA0Beeper.Compiler.Logic
import WA0Beeper.Compiler.Terminal

/-! Numeral names preserve and reflect equality. Both implications
use the equation supplied by the caller, then return a checked equation
of the other sort at the current assignment. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value)
open MoveEntryReserve (idle)
open ScopeSupportFibres (Name)

variable {F : Ctx} {K : Book F} {Γ : Assumptions F}

theorem numTransparent (n : Expr F .num) : valueTerm n = true :=
  valueTerm_all n

theorem nuTransparent (n : Expr F .num) : valueTerm (nu n) = true := by
  exact valueTerm_all _

theorem nu_eval {w : Nat} (x : Tuple w F) (n : Expr F .num) :
    (nu n).eval (dataEnv (empty w) x) =
      Value.raw (.numeral (n.eval (numericalEnv (empty w) x))) := by
  rw [nu,FirstOrder.Term.eval,Arguments.eval,number_eval]
  rfl

private theorem nu_eq {w : Nat} (x : Tuple w F) (m n : Expr F .num) :
    (nu m).eval (dataEnv (empty w) x) = (nu n).eval (dataEnv (empty w) x) ↔
      m.eval (dataEnv (empty w) x) = n.eval (dataEnv (empty w) x) := by
  rw [nu_eval,nu_eval,number_eval,number_eval]
  exact ⟨fun h => congrArg Value.number (Name.numeral.inj (Value.raw.inj h)),
    fun h => congrArg (fun i => Value.raw (.numeral i)) (Value.number.inj h)⟩

private theorem equalMap {i j : Kind} (t u : Expr F i) (a b : Expr F j)
    (ht : valueTerm t = true) (hu : valueTerm u = true)
    (ha : valueTerm a = true) (hb : valueTerm b = true)
    (map : ∀ w (x : Tuple w F),
      t.eval (dataEnv (empty w) x) = u.eval (dataEnv (empty w) x) →
      a.eval (dataEnv (empty w) x) = b.eval (dataEnv (empty w) x)) :
    Open declarations K Γ (.imp (.equal t u) (.equal a b)) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [] 0 (.mark (.call 1 [0])),?_⟩
  intro w V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨_,_,rfl,equation,_⟩ := tail.uncons
  refine Checked.equate (β := empty w) (σ := x) (j := 1) t u ht hu rfl equation ?_
  intro same
  refine Checked.dataEq (β := empty w) (σ := x) a b ha hb (map w x same) ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem nuInjective (m n : Expr F .num) :
    Open declarations K Γ (.iff (.equal (nu m) (nu n)) (.equal m n)) := by
  apply iffPair.mpr
  apply pairIn
  · exact equalMap _ _ _ _ (nuTransparent m) (nuTransparent n) (numTransparent m)
      (numTransparent n) (fun _ x => (nu_eq x m n).mp)
  · exact equalMap _ _ _ _ (numTransparent m) (numTransparent n) (nuTransparent m)
      (nuTransparent n) (fun _ x => (nu_eq x m n).mpr)

end LaverWA0.MoveLive.Source

/-! Literal members of numeral names. On introduction the number in the
receipt is the existential witness. On elimination both numerical
witnesses are read from the incoming evidence. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value)
open MoveEntryReserve (idle)
open MovePullFunding (Base)

local notation "tab" => WA0Beeper.tables
variable {F : Ctx} {K : Book F} {Γ : Assumptions F}
    {m V : Nat} {s : Base m V} {E : Evidence m V}

private abbrev top {F : Ctx} : Expr (.num :: F) .num := .fvar .here
private abbrev number (x : Tuple m F) (n : Expr F .num) : Nat :=
  n.eval (numericalEnv (empty m) x)

private theorem push (x : Tuple m F) (i : Nat) :
    numericalEnv (empty m) (cons (.number i) x) =
    (numericalEnv (empty m) x).pushFree (sort := Kind.num) (show NumericalEndpoint.standardModel.Carrier .num from i) :=
  Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)

private theorem oldNumber (x : Tuple m F) (i : Nat) (n : Expr F .num) :
    number (cons (.number i) x) (n.weakenFree Kind.num) = number x n := by
  unfold number
  rw [push,FirstOrder.Term.eval_weakenFree]

private theorem lessPositive (x : Tuple m F) (a b : Expr F .num) (h : number x a < number x b) :
    Positive (read (numLess a b) (empty m) x) := by
  have ar : Arithmetic (numLess a b) := ⟨rfl,rfl⟩
  rw [positive_read ar,ScopeNumerals.less_spec]
  change ∃ i : Nat, number x a + (i + 1) = number x b
  exact ⟨number x b - number x a - 1,by omega⟩

private abbrev parts (u : Raw F) (n : Expr F .num) : Form (.num::F) :=
  (.conj (.equal (u.weakenFree Kind.num) (nu top)) (numLess top (n.weakenFree Kind.num)))

private theorem membership (x : Tuple m F) (u : Raw F) (n : Expr F .num)
    (ok : valueTerm u = true) :
    (atForm m (member u (nu n))).run x = .mem (raw x u) (.raw (.numeral (number x n))) := by
  rw [read_member _ _ _ ok (nuTransparent n)]
  exact congrArg (Ty.mem (raw x u)) (nu_eval x n)

private theorem forward (u : Raw F) (n : Expr F .num) (ok : valueTerm u = true) :
    Open declarations K Γ ((member u (nu n)).imp (numeralMembers u n)) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [] 0 (.grant (.mark (.join (.wrap (.call 1 [0]))))),?_⟩
  intro m V _ x s E vs keep live _ _ frame
  obtain ⟨k,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨v,rest,rfl,receipt,_⟩ := g.uncons
  change E s ((atForm m (member u (nu n))).run x) v at receipt
  rw [membership x u n ok] at receipt
  refine Checked.memberOfNumeral (k := 1) rfl receipt ?_
  intro i hit bound
  let y : Tuple m (.num::F) := cons (.number i) x
  have pos := lessPositive y top (n.weakenFree Kind.num) (by
    exact lt_of_lt_of_eq bound (oldNumber x i n).symm)
  have eq : raw y (u.weakenFree Kind.num) = raw y (nu top) := by
    rw [raw_lift x (.number i) u,hit]
    exact (nu_eval y top).symm
  refine Checked.grant pos ?_
  intro G _ old order
  let t : Raw (.num :: F) := u.weakenFree Kind.num
  let b : Raw (.num :: F) := nu top
  change t.eval (dataEnv (empty m) y) = b.eval (dataEnv (empty m) y) at eq
  refine Checked.dataEq (i := Kind.raw) (β := empty m) (σ := y) t b
    (clearLift u ok Kind.num) (nuTransparent top) eq ?_
  intro H _ step equation
  refine Checked.join equation (step _ _ _ order) ?_
  intro J stable up both
  have h := stable.convert both (read_abstract tab (parts u n) (empty m) x (.number i)).symm
  refine Checked.wrap (p := (parts u n).abstractFreeTop) (β := empty m) (σ := x)
    (.number i) trivial h ?_
  intro R _ back witness
  exact Checked.call rfl rfl (back _ _ _ (up _ _ _ (step _ _ _ (old _ _ _ caller)))) (.ret witness)

private def sum (a : Expr F .num) : Expr (.num::F) .num :=
  .app (σ := language) .add (.cons (a.weakenFree Kind.num)
    (.cons (.app (σ := language) .succ (.cons top .nil)) .nil))

private theorem useLess (x : Tuple m F) (a b : Expr F .num) {v : Cell} {xs : List Cell}
    {next : Op} (h : E s (read (numLess a b) (empty m) x) v)
    (body : ∀ (G : Evidence m V), (∀ w T c, E w T c → G w T c) → number x a < number x b →
      ∀ w, Checked tab (fun _ _ => False) G s next (w :: xs)) :
    Checked tab (fun _ _ => False) E s (.openWitness (.shuffle [] 0 next)) (v :: xs) := by
  let p := Formula.equal (sum a) (b.weakenFree Kind.num)
  refine Checked.openWitness (p := p.abstractFreeTop) (β := empty m) (σ := x) h ?_
  intro G stable old y w _ value
  cases y with
  | number i =>
    let z : Tuple m (.num::F) := cons (.number i) x
    have equation := stable.convert value (read_abstract tab p (empty m) x (.number i))
    refine Checked.equate (β := empty m) (σ := z) (j := 0) (sum a) (b.weakenFree Kind.num)
      (numTransparent _) (numTransparent _) rfl equation ?_
    intro eq
    rw [number_eval,number_eval] at eq
    have e : number z (a.weakenFree Kind.num) + (i+1) = number z (b.weakenFree Kind.num) :=
      Value.number.inj eq
    unfold z at e
    rw [oldNumber,oldNumber] at e
    exact body G old (by omega) w

private theorem backward (u : Raw F) (n : Expr F .num) (ok : valueTerm u = true) :
    Open declarations K Γ ((numeralMembers u n).imp (member u (nu n))) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [1,0] 2 (.openWitness (.fields (.shuffle [] 0
    (.shuffle [1] 2 (.openWitness (.shuffle [] 0 (.literal (.call 2 [0])))))))),?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨v,rest,rfl,someMember,_⟩ := g.uncons
  change E s (.kont ((atForm m (member u (nu n))).run x)) k at caller
  rw [membership x u n ok] at caller
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.openWitness (p := (parts u n).abstractFreeTop) (β := empty m) (σ := x)
    someMember ?_
  intro G stable old y w _ inst
  cases y with
  | number i =>
    let z : Tuple m (.num::F) := cons (.number i) x
    have pair := stable.convert inst (read_abstract tab (parts u n) (empty m) x (.number i))
    refine Checked.fields pair ?_
    intro H _ before l r eq order
    refine Checked.equate (β := empty m) (σ := z) (j := 0) (u.weakenFree Kind.num) (nu top)
      (clearLift u ok Kind.num) (nuTransparent _) rfl eq ?_
    intro same
    have hit : raw x u = .raw (.numeral i) :=
      (raw_lift x (.number i) u).symm.trans (same.trans (nu_eval z top))
    rw [hit] at caller
    refine Checked.shuffle (ys := [r]) rfl ?_
    refine useLess z top (n.weakenFree Kind.num) order ?_
    intro J step bound _
    have lt : i < number x n := by
      unfold z at bound
      exact lt_of_lt_of_eq bound (oldNumber x i n)
    refine Checked.literal lt ?_
    intro R _ up receipt
    exact Checked.call rfl rfl (up _ _ _ (step _ _ _ (before _ _ _ (old _ _ _ caller)))) (.ret receipt)

theorem nuMembers (u : Raw F) (n : Expr F .num) (ok : valueTerm u = true) :
    Open declarations K Γ (.iff (member u (nu n)) (numeralMembers u n)) :=
  iffPair.mpr (pairIn (forward u n ok) (backward u n ok))

end LaverWA0.MoveLive.Source

/-! Every numeral is small at each active cutoff. Its name has empty
support even when its numerical argument depends on the assignment. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within)
open ScopeSupportFibres (Position)

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {c : Raw F} {q : Form F}

private theorem numeralWithin {m : Nat} (x : Tuple m F) (n : Expr F .num) (p : Position m) :
    Within p (raw x (nu n)) := by
  unfold raw nu
  rw [FirstOrder.Term.eval,Arguments.eval,number_eval]
  intro _ h; cases h

/-- Prove the extra mark in each future assignment, so the child's
program, reserve and stack can be used unchanged. -/
theorem withNuSmall (active : ActiveCut K c) (n : Expr F .num)
    (body : Open declarations (.small (nu n) c :: K) Γ q) : Open declarations K Γ q := by
  obtain ⟨r,L,code,run⟩ := body
  refine ⟨r,L,code,?_⟩
  intro m V wide x s E vs keep live money book frame
  refine run m V wide x s E vs keep live money ?_ frame
  intro fs t rows a member
  rcases List.mem_cons.mp member with rfl | old
  · have cut : IsCut V (raw ((space m F).act fs x) c) := by
      cases active with
      | declaration h => exact (book fs t rows _ h).1
      | outer h => exact (book fs t rows _ h).1
      | path h => exact book fs t rows _ h
    obtain ⟨p,e⟩ := cut
    exact .inr ⟨p,e,numeralWithin ((space m F).act fs x) n p⟩
  · exact book fs t rows a old

end LaverWA0.MoveLive.Source

/-! Compile all scoped rules with one common interpretation of the
book and hypotheses. The only parameter is a compiler for sentences
selected by the nonlogical theory. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open RawSharedPath (theory)

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {p : Form F}

variable {T : Theory language}

private theorem arguments_all {A : Ctx} (ρ : Actual A F) : ClearArgs ρ :=
  fun _ => valueTerm_all _

theorem compile (leaf : Leaves T) (d : Proof T K Γ p) :
    Open declarations K Γ p := by
  induction d with
  | kernel d => exact inScope (kernel leaf d)
  | hypothesis h => exact hypothesis h
  | nuInjective m n => exact nuInjective m n
  | nuMembers x n => exact nuMembers x n (valueTerm_all _)
  | small h => exact small _ _ (valueTerm_all _) (valueTerm_all _) h
  | descriptor h x => exact descriptor h x (valueTerm_all _) (valueTerm_all _)
  | andI _ _ l r => exact pairIn l r
  | andL _ ih => exact (pairOut ih).1
  | andR _ ih => exact (pairOut ih).2
  | iffI _ _ l r => exact iffPair.mpr (pairIn l r)
  | iffL _ ih => exact (pairOut (iffPair.mp ih)).1
  | iffR _ ih => exact (pairOut (iffPair.mp ih)).2
  | impI _ ih => exact arrowIn ih
  | impE _ _ f a => exact arrowOut f a
  | allI _ ih => exact universalIn declarations_lift ih
  | allE _ x ih => exact universalOut ih x (valueTerm_all _)
  | existsI x _ ih => exact witnessIn x (valueTerm_all _) ih
  | existsE _ _ l r => exact witnessOut declarations_lift l r
  | withNuSmall cut n _ ih => exact withNuSmall cut n ih
  | outer a D rs _ ih => exact outer a (valueTerm_all _) D rs ih
  | nested h mark D rs _ ih => exact nested h mark (valueTerm_all _) (valueTerm_all _) D rs ih
  | pull h p _ ρ anchor w given _ ih =>
    exact pull h (valueTerm_all _) p ρ (arguments_all _) anchor w (valueTerm_all _) given ih
  | collect h reg u => exact collect h reg (valueTerm_all _) u (valueTerm_all _)
  | split lo hi lt n _ ih => exact split lo hi lt (valueTerm_all _) n ih
  | graphTotal h m _ ih => exact graphTotal h m (valueTerm_all _) ih
  | withFixedEdge h m _ ih => exact withFixedEdge h m ih
  | graph h => exact graph h (valueTerm_all _) (valueTerm_all _) (valueTerm_all _)
  | fixed h m e => exact fixed h m e (valueTerm_all _) (valueTerm_all _) (valueTerm_all _)
  | move p _ l r edges => exact moveProof p l r edges (arguments_all _) (arguments_all _) (valueTerm_all _)

  | rawSmall u a => exact rawSmall u a (valueTerm_all _) (valueTerm_all _)
  | belowTrans u a c => exact belowTrans u a c (valueTerm_all _) (valueTerm_all _) (valueTerm_all _)
  | remember h _ ih => exact remember h (valueTerm_all _) (valueTerm_all _) ih
  | takeEdge key token _ ih => exact takeEdge key token (valueTerm_all _) (valueTerm_all _) (valueTerm_all _) ih

/-- The class comprehension schema uses unguarded membership. The descriptor
can have free parameters of all three sorts and bound class variables. -/
def ClassLeaf : Prop :=
  ∀ {J : Ctx} (D : Form (.raw::J)), Open declarations [] [] (comprehension D)

theorem allLeaves (classes : ClassLeaf) : Leaves theory := by
  intro a h
  cases h with
  | number ax _ => exact paLeaves ax
  | classOf D => exact classes D

theorem compileAll (classes : ClassLeaf) (d : Proof theory K Γ p) :
    Open declarations K Γ p :=
  compile (allLeaves classes) d

end LaverWA0.MoveLive.Source
