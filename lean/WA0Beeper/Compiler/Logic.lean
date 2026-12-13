import WA0Beeper.Compiler.Collection

/-! Disjunction in the three Hilbert axiom shapes. Each body moves
the newest argument above the result caller, leaving the earlier
hypotheses in place. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryReserve (idle)

variable {F : Ctx}

theorem leftIn (p q : Form F) :
    Open declarations [] [] (p.imp (p.disj q)) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [1,0] 2 (.inl (.call 1 [0])),?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.inl (T := (atForm m q).run x) value ?_)
  intro G _ old choice
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret choice)

theorem rightIn (p q : Form F) :
    Open declarations [] [] (q.imp (p.disj q)) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [1,0] 2 (.inr (.call 1 [0])),?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.inr (S := (atForm m p).run x) value ?_)
  intro G _ old choice
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret choice)

/-- Both branches receive the same result caller. After opening the
disjunction the left function is at slot three and the right at two. -/
theorem casesOut (p q r : Form F) :
    Open declarations [] [] ((p.imp r).imp ((q.imp r).imp ((p.disj q).imp r))) := by
  apply arrowIn
  apply arrowIn
  apply arrowIn
  refine ⟨0,idle,.shuffle [1,0] 2 (.cases (.call 3 [0,1]) (.call 2 [0,1])),?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,t⟩ := frame.uncons
  obtain ⟨v,_,rfl,choice,t⟩ := t.uncons
  obtain ⟨_,_,rfl,right,t⟩ := t.uncons
  obtain ⟨_,_,rfl,left,_⟩ := t.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.cases choice ?_ ?_)
  · intro G _ old _ value
    exact Checked.call rfl rfl (old _ _ _ left) (.imp value (old _ _ _ caller))
  · intro G _ old _ value
    exact Checked.call rfl rfl (old _ _ _ right) (.imp value (old _ _ _ caller))

end LaverWA0.MoveLive.Source

/-! A proof with no book or hypotheses can be run in a different
assignment. Its code and reserve stay fixed while the type of its
result caller is converted at the supplied assignment. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)
open MovePullFunding (Base)

variable {F G : Ctx} {i : Kind} {a : Form F}

private theorem changeFree {b : Form G} (d : Open declarations [] [] a)
    (pull : ∀ m (x : Tuple m G) {V : Nat} (s : Base m V), (space m G).live x s →
      ∃ y : Tuple m F, (space m F).live y s ∧
        Conv WA0Beeper.tables (read b (empty m) x) (read a (empty m) y)) :
    Open declarations [] [] b := by
  obtain ⟨r,L,code,run⟩ := d
  refine ⟨r,L,code,?_⟩
  intro m V wide x s E vs keep live money _ frame
  obtain ⟨y,ok,cv⟩ := pull m x s live
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  exact run m V wide y s E (k::rest) keep ok money (fun _ _ _ _ h => nomatch h)
    (.cons (keep.convert caller (.kont cv)) tail)

theorem freeSubst (ρ : VariableSubstitution language F [] G)
    (h : ∀ {s} (j : Variable F s), valueTerm (ρ j) = true)
    (d : Open declarations [] [] a) : Open declarations [] [] (a.substituteFree ρ) := by
  apply changeFree d
  intro m x V s live
  let y : Tuple m F := fun j => (arg m (ρ j) (h j)).run x
  refine ⟨y,fun {_} j => (arg m (ρ j) (h j)).live live,?_⟩
  exact read_subst WA0Beeper.tables a (.free_map ρ) ⟨fun _ => rfl,h⟩
    (Env.ext (fun _ => rfl) (fun _ => rfl))

/-- The weakened formula ignores its newest slot. Supply a value live
at every frontier, including when the unused slot has class sort. -/
theorem strengthen (d : Open declarations [] [] (a.weakenFree i)) :
    Open declarations [] [] a := by
  apply changeFree d
  intro m x V s live
  let c : MoveEntryOwner.Value m i :=
    (MoveEntryTerms.constant (MoveEntryOwner.env WA0Beeper.tables m F) i).run x
  refine ⟨cons c x,?_,(read_lift WA0Beeper.tables a (empty m) x c).symm⟩
  intro _ j
  cases j with
  | here =>
    cases i with
    | num => trivial
    | raw => exact fun _ h => nomatch h
    | cls => exact fun j => nomatch j
  | there k => exact live k

theorem inScope {K : Book F} {Γ : Assumptions F} (d : Open declarations [] [] a) :
    Open declarations K Γ a := by
  obtain ⟨r,L,code,run⟩ := d
  refine ⟨r,L,.shuffle [0] (Γ.length+1) code,?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply buildOfProduces
  intro x s live _ E k keep money caller
  exact run m V wide x s E [k] keep live (money.change (fun _ _ => ⟨trivial,trivial⟩)) (fun _ _ _ _ h => nomatch h)
    (.cons caller .nil)

end LaverWA0.MoveLive.Source

/-! The five quantifier axioms of the Hilbert calculus. Specialization
and witness introduction compute a transparent term at the current
assignment. Distribution and elimination use the fresh variable. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)
open MoveEntryReserve (idle)
open MoveFundedCutRows (budget)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx}

private theorem readTop {m : Nat} {i : Kind} (body : Formula language [i] F)
    (term : Expr F i) (ht : valueTerm term = true) (x : Tuple m F) :
    Conv tab (read (body.instantiateTop term) (empty m) x)
      (read body (cons ((arg m term ht).run x) (empty m)) x) := by
  apply read_subst tab body (.instantiateTop term)
  · exact ⟨fun j => by cases j with | here => exact ht | there => rfl,fun _ => rfl⟩
  · exact Env.ext (fun j => by cases j <;> rfl) (fun _ => rfl)

theorem allSpec (i : Kind) (body : Formula language [i] F) (term : Expr F i)
    (ht : valueTerm term = true) :
    Open declarations [] [] (.imp (.forallE i body) (body.instantiateTop term)) := by
  apply arrowIn
  refine ⟨0,idle,.call 1 [0],?_⟩
  intro m V _ x s E vs keep live _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,fn,_⟩ := tail.uncons
  have result := keep.convert caller (.kont (readTop body term ht x))
  exact Checked.call rfl rfl fn (.spec ((arg m term ht).run x) ((arg m term ht).live live) result)

/-- Invoke a lifted universal at the newly introduced variable. The
result caller receives the body in the full extended assignment. -/
private theorem useNewest {i : language.SortSymbol} {K : Book (i::F)}
    {Γ : Assumptions (i::F)} {p : Form (i::F)}
    (h : Open declarations K Γ ((p.forallFreeTop i).weakenFree i)) :
    Open declarations K Γ p := by
  obtain ⟨r,L,code,d⟩ := h
  let given := (p.forallFreeTop i).weakenFree i
  refine ⟨max r (formulaRank given + 1),budget L idle,
    .alloc (.call 0 [1]) (List.range (Γ.length+1)) (skip code),?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine bind (S := atForm m given) (Γ := (atForm m p).kont :: stack m Γ)
    (by change formulaRank given + 1 ≤ V; omega) ((d m V (by omega)).weaken _) ?_
  intro x s E vs keep live _ _ frame
  obtain ⟨v,_,rfl,value,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  let y := x (s := i) .here
  let σ : Tuple m F := fun j => x (.there j)
  have split : Eq (α := Tuple m (i::F)) (cons y σ) x := by
    funext _ j; cases j <;> rfl
  have same (a : Form (i::F)) : read a (empty m) (cons y σ) = read a (empty m) x :=
    congrArg (fun ts : Tuple m (i::F) => read a (empty m) ts) split
  have start := read_lift tab (p.forallFreeTop i) (empty m) σ y
  have finish := read_abstract tab p (empty m) σ y
  rw [same] at start finish
  have fn := keep.convert value start
  have result := keep.convert caller (.kont finish.symm)
  exact Checked.call rfl rfl fn (.spec y (live .here) result)

theorem allDist (i : Kind) (antecedent consequent : Form (i::F)) :
    Open declarations [] [] (.imp ((antecedent.imp consequent).forallFreeTop i)
      (.imp (antecedent.forallFreeTop i) (consequent.forallFreeTop i))) := by
  apply arrowIn
  apply arrowIn
  apply universalIn (p := consequent) declarations_lift
  exact arrowOut (useNewest (p := antecedent.imp consequent) (hypothesis (.tail _ (.head _))))
    (useNewest (p := antecedent) (hypothesis (.head _)))

theorem allVac (i : Kind) (formula : Form F) :
    Open declarations [] [] (.imp formula ((formula.weakenFree i).forallFreeTop i)) := by
  apply arrowIn
  apply universalIn (p := formula.weakenFree i) declarations_lift
  exact hypothesis (.head _)

theorem someIntro (i : Kind) (body : Formula language [i] F) (term : Expr F i)
    (ht : valueTerm term = true) :
    Open declarations [] [] (.imp (body.instantiateTop term) (.existsE i body)) := by
  apply arrowIn
  refine ⟨0,idle,.shuffle [1,0] 2 (.wrap (.call 1 [0])),?_⟩
  intro m V _ x s E vs keep live _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  have proof := keep.convert value (readTop body term ht x)
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.wrap (p := body) (β := empty m) (σ := x) ((arg m term ht).run x)
    ((arg m term ht).live live) proof ?_
  intro G _ old witness
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret witness)

theorem someElim (i : Kind) (body : Form (i::F)) (conclusion : Form F) :
    Open declarations [] [] (.imp ((body.imp (conclusion.weakenFree i)).forallFreeTop i)
      (.imp (body.existsFreeTop i) conclusion)) := by
  apply arrowIn
  apply arrowIn
  refine witnessOut (p := body) declarations_lift (hypothesis (.head _)) ?_
  exact arrowOut (useNewest (p := body.imp (conclusion.weakenFree i))
    (hypothesis (.tail _ (.tail _ (.head _))))) (hypothesis (.head _))

end LaverWA0.MoveLive.Source

/-! A PA axiom can be returned to the current caller in any scope.
Its numerical test is independent of the surrounding assumptions. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryReserve (idle)
open MoveEntryOwner (Tuple)
open private LaverWA0.MoveLive.numericalEnv_empty from WA0Beeper.Compiler.Types

private theorem paInScope {m : Nat} {F : Ctx} {p : Sentence language} (h : ScopeArithmetic.PA p)
    (σ : Tuple m F) : Positive (read (.fromSentence p) (empty m) σ) := by
  have ar : Arithmetic (Formula.fromSentence (free := F) p) :=
    (arithmetic_rename p .emptyFree).mpr (ScopeArithmetic.supported h)
  rw [positive_read ar,Formula.satisfies_fromSentence]
  have yes := (positive_read (ScopeArithmetic.supported h)).mp (pa_positive (m := m) h)
  rwa [LaverWA0.MoveLive.numericalEnv_empty] at yes

theorem pa {M : Meaning} {F : Ctx} {K : Book F} {Γ : Assumptions F}
    {p : Sentence language} (h : ScopeArithmetic.PA p) :
    Open M K Γ (.fromSentence p) := by
  refine ⟨0,idle,.shuffle [0] (Γ.length+1) returnFact,?_⟩
  intro m V _
  have size : (stack m Γ).length = Γ.length := List.length_map _
  rw [← size]
  apply buildOfProduces
  intro x s _ _
  exact returnPositive (paInScope (m := m) (F := F) h x)

end LaverWA0.MoveLive.Source

/-! Structural compilation for the Hilbert kernel. All term
instances compile. The parameter supplies only nonlogical axioms. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryReserve (idle)
open MoveFundedCutRows (budget)
open MoveEntryOwner (Tuple)

variable {F : Ctx} {p : Form F}

theorem equalSelf {i : Kind} (t : Expr F i) : Open declarations [] [] (.equal t t) := by
  refine ⟨0,idle,.mark (.call 1 [0]),?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  refine Checked.refl (β := empty m) (σ := x) t ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem equalSub (i : Kind) (l r : Expr F i) (p : Formula language [i] F)
    (hl : valueTerm l = true) (hr : valueTerm r = true) :
    Open declarations [] [] (.imp (.equal l r) ((p.instantiateTop l).imp (p.instantiateTop r))) := by
  apply arrowIn
  apply arrowIn
  refine ⟨0,idle,.shuffle [] 0 (.call 0 [1]),?_⟩
  intro m V _ x s E vs keep _ _ _ frame
  obtain ⟨_,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,value,h⟩ := g.uncons
  obtain ⟨_,_,rfl,eq,_⟩ := h.uncons
  refine Checked.equate (β := empty m) (σ := x) (j := 2) l r hl hr rfl eq ?_
  intro agree
  have old := LaverWA0.MoveLive.Source.readTop p l hl x
  have next := LaverWA0.MoveLive.Source.readTop p r hr x
  change (arg m l hl).run x = (arg m r hr).run x at agree
  rw [agree] at old
  exact Checked.call rfl rfl caller (.ret (keep.convert (keep.convert value old) next.symm))

theorem truth (F : Ctx) : Open (F := F) declarations [] [] .truth := by
  refine ⟨0,idle,returnFact,?_⟩
  intro m V _ x s E vs keep _ paid _ frame
  obtain ⟨_,rest,rfl,caller,tail⟩ := frame.uncons
  have e : [] = rest := by cases tail; rfl
  subst rest
  have pos : Positive (read (.truth : Form F) (empty m) x) :=
    (positive_read (β := empty m) (σ := x) (p := .truth) trivial).mpr trivial
  exact returnPositive pos E _ keep (paid.change (fun _ _ => trivial)) caller

private theorem negFalse {m : Nat} (x : Tuple m F) :
    Negative (read (.falsum : Form F) (empty m) x) :=
  (negative_read (β := empty m) (σ := x) (p := .falsum) trivial).mpr id

theorem fromFalse (p : Form F) : Open declarations [] [] (.imp .falsum p) := by
  apply arrowIn
  refine ⟨0,idle,.challenge 1,?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,absurd,_⟩ := g.uncons
  exact Checked.challenge rfl absurd (negFalse x)

theorem contradict (p q : Form F) : Open declarations [] [] (p.imp (p.neg.imp q)) := by
  apply arrowIn
  apply arrowIn
  refine ⟨0,idle,.call 1 [2],?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,neg,h⟩ := g.uncons
  obtain ⟨_,_,rfl,val,_⟩ := h.uncons
  exact Checked.call rfl rfl neg (.ret val)

theorem explode (p q : Form F) : Open declarations [] [] (p.neg.imp (p.imp q)) := by
  apply arrowIn
  apply arrowIn
  refine ⟨0,idle,.call 2 [1],?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,val,h⟩ := g.uncons
  obtain ⟨_,_,rfl,neg,_⟩ := h.uncons
  exact Checked.call rfl rfl neg (.ret val)

theorem refute (p : Form F) : Open declarations [] [] ((p.imp .falsum).imp p.neg) := by
  apply arrowIn
  refine ⟨formulaRank p + 1,budget idle idle,
    .alloc (skip (.grant (.call 2 [1,0]))) (List.range 2) (.call 1 [0]),?_⟩
  intro m V wide
  apply negI (S := atForm m p) (Γ := [atForm m (p.imp .falsum)]) wide
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,v,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,f,_⟩ := g.uncons
  refine Checked.grant (positive_kont.mpr (negFalse x)) ?_
  intro G _ old caller
  exact Checked.call rfl rfl (old _ _ _ f) (.imp (old _ _ _ v) caller)

theorem escape (p : Form F) : Open declarations [] [] ((p.neg.imp p).imp p) := by
  apply arrowIn
  refine ⟨0,idle,.call 1 [0,0],?_⟩
  intro m V _ x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,k,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,f,_⟩ := g.uncons
  exact Checked.call rfl rfl f (.imp k k)

/-- With result caller k and cases g,f, save a refutation a ↦ f(a,k)
and pass it to g with the same k. -/
theorem twoCases (p q : Form F) :
    Open declarations [] [] ((p.imp q).imp ((p.neg.imp q).imp q)) := by
  apply arrowIn
  apply arrowIn
  refine ⟨formulaRank p + 1,budget idle idle,
    .alloc (.call 3 [0,1]) (List.range 3) (.call 2 [0,1]),?_⟩
  intro m V wide
  refine saveBody (S := (atForm m p).kont)
    (Γ := [(atForm m q).kont, atForm m (p.neg.imp q), atForm m (p.imp q)]) wide
    (fun _ => trivial) ?_ ?_
  · intro x s E vs _ _ _ _ frame args input
    obtain ⟨_,_,rfl,k,g⟩ := frame.uncons
    obtain ⟨_,_,rfl,_,h⟩ := g.uncons
    obtain ⟨_,_,rfl,f,_⟩ := h.uncons
    change Supply E s (.kont _) args at input
    cases input with
    | ret a => exact Checked.call rfl rfl f (.imp a k)
  · intro x s E vs _ _ _ _ frame
    obtain ⟨_,_,rfl,esc,g⟩ := frame.uncons
    obtain ⟨_,_,rfl,k,h⟩ := g.uncons
    obtain ⟨_,_,rfl,fn,_⟩ := h.uncons
    exact Checked.call rfl rfl fn (.imp esc k)

theorem logical (a : HilbertBaseAxiom language p) :
    Open declarations [] [] p := by
  cases a with
  | implication_distribution p q r =>
    apply arrowIn; apply arrowIn; apply arrowIn
    exact arrowOut (arrowOut (p := p) (q := q.imp r) (hypothesis (by simp)) (hypothesis (by simp)))
      (arrowOut (p := p) (hypothesis (by simp)) (hypothesis (by simp)))
  | self_implication p | weakening p _ =>
    exact arrowIn (arrowIn (hypothesis (.tail _ (.head _))))
  | contradiction p q => exact contradict p q
  | classical p => exact escape p
  | explosion p q => exact explode p q
  | case_analysis p q => exact twoCases p q
  | truth_intro => exact truth _
  | falsum_elimination p => exact fromFalse p
  | negation_intro p => exact refute p
  | negation_elimination p => exact contradict p .falsum
  | conjunction_intro p q =>
    exact arrowIn (arrowIn (pairIn (hypothesis (.tail _ (.head _))) (hypothesis (.head _))))
  | conjunction_elim_left p q =>
    exact arrowIn (pairOut (p := p) (q := q) (hypothesis (.head _))).1
  | conjunction_elim_right p q =>
    exact arrowIn (pairOut (p := p) (q := q) (hypothesis (.head _))).2
  | disjunction_intro_left p q => exact leftIn p q
  | disjunction_intro_right p q => exact rightIn p q
  | disjunction_elimination p q r => exact casesOut p q r
  | biconditional_intro p q =>
    apply arrowIn; apply arrowIn; apply iffPair.mpr
    exact pairIn (hypothesis (.tail _ (.head _))) (hypothesis (.head _))
  | biconditional_elim_left p q =>
    apply arrowIn
    exact (pairOut (iffPair.mp (hypothesis (.head _)))).1
  | biconditional_elim_right p q =>
    apply arrowIn
    exact (pairOut (iffPair.mp (hypothesis (.head _)))).2
  | forall_specialization i b t => exact allSpec i b t (valueTerm_all _)
  | forall_distribution i l r => exact allDist i l r
  | vacuous_forall i p => exact allVac i p
  | exists_introduction i b t => exact someIntro i b t (valueTerm_all _)
  | exists_elimination i b q => exact someElim i b q
  | equality_substitution i l r b => exact equalSub i l r b (valueTerm_all _) (valueTerm_all _)
  | equality_reflexivity t => exact equalSelf t

/-- The theory contributes code only at its own axioms. -/
def Leaves (T : Theory language) : Prop :=
  ∀ {a : Sentence language}, T a → Open declarations [] [] a

private theorem liftSentence {a : Sentence language} (d : Open declarations [] [] a) :
    Open declarations [] [] (Formula.fromSentence (free := F) a) := by
  cases F with
  | nil => exact d
  | cons i G =>
    let r : VariableRenaming ([] : Ctx) (i::G) := VariableRenaming.empty
    change Open declarations [] [] (a.renameFree r)
    have eq : a.renameFree r = a.substituteFree (VariableSubstitution.of_renaming r) :=
      (@Formula.substituteMapped_of_renaming language [] [] (i::G) r a).symm
    rw [eq]
    exact freeSubst (VariableSubstitution.of_renaming r) (fun _ => rfl) d

theorem kernel {T : Theory language} (leaf : Leaves T) (d : HilbertDerivation T F p) :
    Open declarations [] [] p := by
  induction d with
  | logical_axiom a => exact logical a
  | theory_axiom h => exact liftSentence (leaf h)
  | modus_ponens _ _ l r => exact arrowOut r l
  | forall_generalization _ ih => exact universalIn declarations_lift ih
  | free_strengthening _ ih => exact strengthen ih
  | free_substitution ρ _ ih => exact freeSubst ρ (fun _ => valueTerm_all _) ih

theorem paLeaves : Leaves ScopeArithmetic.PA := fun {_} h => pa (F := []) h

end LaverWA0.MoveLive.Source
