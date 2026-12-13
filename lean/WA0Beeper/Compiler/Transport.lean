import WA0Beeper.Compiler.Witnesses

/-! The key in a graph premise is checked at its point of use.
A returned token and the active path may have reached that key by
different routes. Only the active path pays for a subsequent move. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple)
open MovePullFunding (Base)
open MoveEntryReserve (Credit idle)
open MoveStructuralCutTransport (Program)
open MoveGraphRadiusKey (Key route represent)
open MoveLiveNest (IsSmallAt)
open ScopeCalculus (ActiveKey)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {G : Cls F} {u v c : Raw F}
    {q : Form F} {m V : Nat} {s : Base m V} {x : Tuple m F}
    {k : Key m} {L : Program}

theorem edgeOf (book : BookAt K x s) (record : Record.graph G u v ∈ K) :
    ∃ k : Key m, cls x G = .graph k ∧ Edge tab k (raw x u) (raw x v) :=
  localFact book record

theorem edgeOrigin (record : Record.graph G u v ∈ K) (hit : cls x G = .graph k)
    (money : Credit tab L s ((declarations.context K m V).permit x)) :
    Credit tab L s (fun fs => ∃ j : Key m, k = route tab fs j) :=
  money.change fun _ h => links_iff.mp h.2 _ record _ rfl _ hit

theorem graph (record : Record.graph G u v ∈ K) (hg : valueTerm G = true)
    (hu : valueTerm u = true) (hv : valueTerm v = true) :
    Open declarations K Γ (edge G u v) := by
  refine ⟨0,idle,.mark (.call 1 [0]),?_⟩
  intro m V _ x s E vs _ _ _ book frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  obtain ⟨b,eq,rel⟩ := edgeOf (x := x) book record
  refine Checked.certify (graphAtom (σ := x) hg hu hv eq rel) ?_
  intro H _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem addEdge (book : BookAt K x s) (rel : Graph (cls x G) (raw x u) (raw x v)) :
    BookAt (.graph G u v :: K) x s := by
  intro fs t rows a mem
  rcases List.mem_cons.mp mem with rfl | old
  · obtain ⟨j,eq,e⟩ := rel
    change Graph (cls ((space m F).act fs x) G)
      (raw ((space m F).act fs x) u) (raw ((space m F).act fs x) v)
    rw [cls_move,raw_move,raw_move,eq]
    exact ⟨_,rfl,e.keep fs⟩
  · exact book fs t rows a old

theorem addEdgePay {r : Record F} (haveR : r ∈ K) (same : label r = some G)
    (money : Credit tab L s ((declarations.context K m V).permit x)) (u v : Raw F) :
    Credit tab L s ((declarations.context (.graph G u v :: K) m V).permit x) :=
  money.change fun _ h => ⟨h.1,links_iff.mp h.2 r haveR G same,h.2⟩

theorem takeEdge (key : ActiveKey K G) (token : edge G u v ∈ Γ)
    (hg : valueTerm G = true) (hu : valueTerm u = true) (hv : valueTerm v = true)
    (child : Open declarations (.graph G u v :: K) Γ q) : Open declarations K Γ q := by
  obtain ⟨r,L,code,d⟩ := child
  obtain ⟨c,active⟩ := key
  refine ⟨r,L,.shuffle [] 0 code,?_⟩
  intro m V wide σ t E vs keep live paid book frame
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  have found := List.mem_map_of_mem (f := fun a : Family (space m F) => a.run σ)
    (List.mem_map_of_mem (f := atForm m) token)
  obtain ⟨j,w,lookup,value⟩ := tail.cellAt found
  refine Checked.consult (p := edge G u v) (β := empty m) (σ := σ)
    (xs := k::rest) (j := j+1) lookup value ?_
  intro known
  have rel := graphOut (σ := σ) hg hu hv known
  exact d m V wide σ t E _ keep live (addEdgePay active rfl paid u v)
    (addEdge (G := G) (u := u) (v := v) book rel) frame

theorem withFixedEdge (fixes : Record.fixes G c ∈ K) (small : Record.small u c ∈ K)
    (child : Open declarations (.graph G u u :: K) Γ q) : Open declarations K Γ q := by
  obtain ⟨r,L,code,d⟩ := child
  refine ⟨r,L,code,?_⟩
  intro m V wide x t E vs keep live paid book frame
  have fixed : Fixed V (cls x G) (raw x c) := localFact book fixes
  have mark : IsSmallAt V (raw x u) (raw x c) := localFact book small
  exact d m V wide x t E vs keep live (addEdgePay fixes rfl paid u u)
    (addEdge (G := G) (u := u) (v := u) book (fixed _ mark)) frame

private theorem interior (hg : valueTerm G = true)
    (live : (space m F).live x s) (hit : cls x G = .graph k) :
    k.radius < s.coords 0 ∧ k.radius.val < m := by
  have room : Live s (cls x G) := (arg m G hg).live live
  rw [hit] at room
  change k.radius < s.coords 0 at room
  exact ⟨room,Nat.lt_trans room (Nat.lt_of_le_of_lt ((s.rows 0).trans s.bounded) s.inside)⟩

theorem fixed (fixes : Record.fixes G c ∈ K) (small : Record.small u c ∈ K)
    (record : Record.graph G u v ∈ K) (hg : valueTerm G = true)
    (hu : valueTerm u = true) (hv : valueTerm v = true) :
    Open declarations K Γ (.equal u v) := by
  refine ⟨0,idle,.mark (.call 1 [0]),?_⟩
  intro m V _ x s E vs _ live _ book frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  have now : Fixed V (cls x G) (raw x c) := localFact book fixes
  have mark : IsSmallAt V (raw x u) (raw x c) := localFact book small
  obtain ⟨k,hit,eq⟩ := now _ mark
  obtain ⟨b,e,edge⟩ := edgeOf (x := x) book record
  cases Value.graph.inj (e.symm.trans hit)
  have room := (interior (s := s) (x := x) hg live hit).2
  have same := (eq.redeem room (represent _).symm).1.trans
    (edge.redeem room (represent _).symm).1.symm
  refine Checked.dataEq (β := empty m) (σ := x) u v hu hv same ?_
  intro H _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

theorem graphTotal (total : Record.total G c ∈ K) (mark : Record.small u c ∈ K)
    (hg : valueTerm G = true)
    (body : Open declarations (.graph (G.weakenFree Kind.raw) (u.weakenFree Kind.raw) newest ::
        liftBook .raw K) (liftHyps .raw Γ) (q.weakenFree Kind.raw)) :
    Open declarations K Γ q := by
  obtain ⟨r,L,code,d⟩ := body
  refine ⟨r,L,code,?_⟩
  intro m V wide x s E vs keep live paid book frame
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  have ok : Total V (cls x G) (raw x c) := localFact book total
  have small : IsSmallAt V (raw x u) (raw x c) := localFact book mark
  obtain ⟨y,b,hit,rel⟩ := ok _ small
  obtain ⟨low,room⟩ := interior (s := s) (x := x) hg live hit
  have young := raise (rel.redeem room (represent _).symm).2 low.le
  obtain ⟨lifted,under⟩ := declarations_lift (K := K) (x := x) (s := s) y live young book
  have prev : Record.total (G.weakenFree Kind.raw) (c.weakenFree Kind.raw) ∈ liftBook .raw K :=
    List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) total
  have newEdge : Graph (cls (cons y x) (G.weakenFree Kind.raw))
      (raw (cons y x) (u.weakenFree Kind.raw)) (raw (cons y x) newest) := by
    rw [cls_lift x y G,raw_lift x y u]
    exact ⟨b,hit,rel⟩
  exact d m V wide (cons y x) s E (k::rest) keep (extendLive (s := s) (x := x) (y := y) live young)
    (addEdgePay prev rfl (paid.change under) _ _) (addEdge lifted newEdge)
    (.cons (keep.convert caller (.kont (read_lift tab q (empty m) x y).symm))
      (liftFrame (Γ := Γ) keep x y tail))

end LaverWA0.MoveLive.Source

/-! A graph instruction pays for the common row prefix of the two
operands. Higher rows of the destination come from the left route.
The corrected words agree on complete graph outputs, including any
captured descriptors, because each correction fixes the raw interval. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Within rename rename_append obj)
open MoveEntryReserve (Credit)
open MoveEntryPort (Rows)
open MoveGraphRadiusKey (Key key route route_key)
open MovePullFunding (Base)
open MoveReserve (through rebase through_mono through_gap_iff)
open private LaverWA0.MoveGraphWordAlignment.fixedAfter from WA0Beeper.Compiler.Funding

variable {A : BinaryFamily} {m V r : Nat}

/-- Even if the prepared word omitted a zero actor, include it
explicitly in the route used to transport the evidence. -/
private theorem includeActor {s : MoveAccessTrace.State m (r+1)} {J : Position m} {a : Nat}
    (p : MoveGraphWordAlignment.Prepared A s J a) (z : Position m) :
    through A (p.corrections ++ [a]) z = through A p.fs z := by
  rcases p.split with e | ⟨rfl,e⟩
  · rw [e]
  · rw [e]
    have h : through A (p.corrections ++ [0]) z =
        through A p.corrections (ScopeSupportFibres.move A m 0 z) := List.foldr_append ..
    rw [h,MoveCallable.zeroKey]

private theorem fixedOutput {z w : Position m} {fs : List Nat}
    (h : ∀ i < z, through A fs i = i) (hs : List Nat)
    {y : Obj m} (live : Within w y) (low : w < through A hs z) :
    rename A (fs.map (rebase A m hs)) y = y :=
  MoveEntryCollect.fixed (Z := obj A m) (z := y) (p := w) live (fs.map (rebase A m hs))
    (fun i hi => LaverWA0.MoveGraphWordAlignment.fixedAfter h hs i (hi.trans low))

theorem relayGraph {s : Base m V} {k : Key m} (wide : r ≤ V) (live : k.radius < s.coords 0)
    (pay : Credit A (MoveRebasedRelay.program r) s (fun fs => ∃ j : Key m, k = route A fs j)) :
    ∃ (t : Base m V) (f g : List Nat), Rows A f s t r ∧ Rows A g s t r ∧
      t.budget < s.budget ∧ ∀ x y, Edge A k x y → rename A f x = rename A g y := by
  obtain ⟨b,hs,eq,due,label,hit⟩ := pay
  have small : label.radius < b.coords 0 := by
    have lo := live
    rw [hit,MoveEntryGraph.radius,eq.row] at lo
    exact lt_of_not_ge (fun le => lo.not_ge (through_mono A hs le))
  let idx : Fin (r+1) → Fin (V+1) := fun i => ⟨i.val,i.isLt.trans_le (Nat.succ_le_succ wide)⟩
  let short : Base m r := ⟨b.head,b.budget,fun i => b.coords (idx i),fun i => b.rows (idx i),
    fun i j lt => b.ordered (show idx i < idx j from lt),b.bounded,b.inside⟩
  let a := label.residue.val
  let l := MoveGraphWordAlignment.prepare (A := A) short.valid b.head short.rows a
    (label.residue.isLt.trans_le (Nat.pow_le_pow_right (by decide) (small.le.trans (b.rows 0)))) due
  let f := (l.corrections ++ [a]).map (rebase A m hs)
  let g := l.gs.map (rebase A m hs)
  have left (z : Position m) : through A f (through A hs z) = through A hs (through A l.fs z) := by
    unfold f
    rw [LaverWA0.MoveStoredBody.word_square,includeActor l]
  let bound := through A hs l.bound
  have drop : through A f bound < s.budget := by
    have spend : through A l.fs l.bound < b.budget := l.left
    unfold bound
    rw [eq.budget,left]
    apply (through_gap_iff A hs spend).2
    apply Nat.lt_of_le_of_lt (through_mono A hs spend.le)
    rw [← eq.budget]
    exact s.inside
  have inside : (through A f bound).val < m := Nat.lt_trans drop s.inside
  have fits (i) : s.coords i ≤ bound := by
    rw [eq.row]
    exact through_mono A hs ((b.rows i).trans l.above.le)
  let t : Base m V := ⟨through A f bound,through A f bound,
    fun i => through A f (s.coords i),fun i => through_mono A f (fits i),
    fun i _ lt => (through_gap_iff A f (s.ordered lt)).2
      (Nat.lt_of_le_of_lt (through_mono A f (fits i)) inside),le_rfl,inside⟩
  refine ⟨t,f,g,fun _ _ => rfl,?_,drop,?_⟩
  · intro i hi
    change through A f (s.coords i) = through A g (s.coords i)
    unfold g
    rw [eq.row,left,LaverWA0.MoveStoredBody.word_square]
    exact congrArg (through A hs) (l.rows ⟨i.val,Nat.lt_succ_of_le hi⟩)
  · intro x y edge
    have same : k = key k.radius (rebase A m hs a) := by
      rw [hit,MoveEntryGraph.radius]
      exact (congrArg (route A hs) (MoveGraphRadiusKey.represent label).symm).trans (route_key ..)
    have room : k.radius.val < m := Nat.lt_trans live
      (Nat.lt_of_le_of_lt ((s.rows 0).trans s.bounded) s.inside)
    obtain ⟨image,low⟩ := edge.redeem room same
    have below : k.radius < through A hs (short.state.world.coord 0) := by
      change k.radius < through A hs (b.coords 0)
      rw [← eq.row]
      exact live
    have fixed := fixedOutput l.leftFixed hs low below
    have other := fixedOutput l.rightFixed hs low below
    unfold f g
    rw [List.map_append,List.map_cons,List.map_nil,rename_append,← image,fixed,other]

end LaverWA0.MoveLive

/-! A single graph lookup selects both routes for the entire formula.
The incoming evidence and the result caller travel separately. Their
types agree before any quantifier in the formula is opened. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value rename)
open MovePullFunding (Base)
open MoveEntryReserve (Credit)
open MoveEntryPort (Rows)

local notation "tab" => WA0Beeper.tables

variable {F A : Ctx} {K : Book F} {Γ : Assumptions F} {G : Cls F}
  {l r : Actual A F} {m V : Nat}

private theorem occurs {i : Kind} (j : Variable A i) : i ∈ A := by
  induction j with
  | here => exact .head _
  | there _ ih => exact .tail _ ih

private theorem rigid (f g : List Nat) (v : Value m .num) :
    rename tab f v = rename tab g v := by
  cases v
  rfl

private def Transfer (K : Book F) (l r : Actual A F) (d : Nat) : Prop :=
  ∀ {m V : Nat} (x : Tuple m F) (s : Base m V), d ≤ V →
    (space m F).live x s → BookAt K x s →
    Credit tab (MoveRebasedRelay.program d) s ((declarations.context K m V).permit x) →
    ∃ (t : Base m V) (f g : List Nat), Rows tab f s t d ∧ Rows tab g s t d ∧
      t.budget < s.budget ∧
      Eq (α := Tuple m A) ((space m A).act f (arguments l x)) ((space m A).act g (arguments r x))

private theorem Transfer.reverse {d : Nat} (h : Transfer K l r d) : Transfer K r l d := by
  intro m V x s wide live book money
  obtain ⟨t,f,g,left,right,drop,same⟩ := h x s wide live book money
  exact ⟨t,g,f,right,left,drop,same.symm⟩

private theorem fromEdges (aligned : Matched K G l r) (hg : valueTerm G = true)
    (j : Variable A Kind.raw) (d : Nat) : Transfer K l r d := by
  intro m V x s wide live book money
  obtain ⟨k,hit,_⟩ := edgeOf (K := K) (x := x) (s := s) book (aligned.actualEdge j)
  have valid : Live s (cls x G) := (arg m G hg).live live
  rw [hit] at valid
  change k.radius < s.coords 0 at valid
  have credit := edgeOrigin (K := K) (x := x) (s := s) (aligned.actualEdge j) hit money
  obtain ⟨t,f,g,left,right,drop,meet⟩ :=
    relayGraph (A := tab) (k := k) (r := d) wide valid credit
  refine ⟨t,f,g,left,right,drop,?_⟩
  funext i a
  cases i with
  | cls => rcases aligned.profile _ (occurs a) with bad | bad <;> cases bad
  | num =>
    change rename tab f ((l a).eval (dataEnv (empty m) x)) =
      rename tab g ((r a).eval (dataEnv (empty m) x))
    rw [aligned.sameNat a]
    exact rigid f g _
  | raw =>
    obtain ⟨b,other,edge⟩ := edgeOf (K := K) (x := x) (s := s) book (aligned.actualEdge a)
    have eq : b = k := Value.graph.inj (other.symm.trans hit)
    subst b
    exact meet (raw x (l a)) (raw x (r a)) edge

/-- The body is entered with the actual argument and a formal caller.
The same slot is passed on after the two signatures have been aligned. -/
private theorem moveOne (p : Form A) (hl : ClearArgs l) (hr : ClearArgs r)
    (h : Transfer K l r (formulaRank p + 1)) :
    Open declarations K Γ (.imp (inst p l) (inst p r)) := by
  apply arrowIn
  refine ⟨formulaRank p + 1,MoveRebasedRelay.program (formulaRank p + 1),
    .declare (.call 0 [1]),?_⟩
  intro m V wide x s E vs keep live money book frame
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  obtain ⟨t,f,g,left,right,drop,same⟩ := h x s wide live book money
  have source : E s ((atForm m p).run (arguments l x)) v :=
    keep.convert value (read_inst p l hl x)
  have target : E s (.kont ((atForm m p).run (arguments r x))) k :=
    keep.convert caller (.kont (read_inst p r hr x))
  have field := keep.move (t := t) (fs := f) source (by
    rw [(atForm m p).height (arguments l x)]
    exact fun i hi => left i (Nat.le_succ_of_le hi))
  have next := keep.move (t := t) (fs := g) target (by
    rw [Ty.rank,(atForm m p).height (arguments r x)]
    exact right)
  have matchType := ((atForm m p).act f (arguments l x)).trans
    ((congrArg (atForm m p).run same).trans ((atForm m p).act g (arguments r x)).symm)
  rw [matchType] at field
  exact Checked.advance drop (Checked.call rfl rfl next (.ret field))

theorem moveProof {G : Cls F} (p : Form A) (l r : Actual A F)
    (aligned : Matched K G l r) (hl : ClearArgs l) (hr : ClearArgs r)
    (hg : valueTerm G = true) :
    Open declarations K Γ (.iff (inst p l) (inst p r)) := by
  apply iffPair.mpr
  by_cases has : Nonempty (Variable A Kind.raw)
  · obtain ⟨j⟩ := has
    have h : Transfer K l r (formulaRank p + 1) := fromEdges aligned hg j (formulaRank p + 1)
    exact pairIn (moveOne p hl hr h) (moveOne p hr hl h.reverse)
  · have same : @l = @r := by
      funext i a
      cases i with
      | num => exact aligned.sameNat a
      | raw => exact (has ⟨a⟩).elim
      | cls => rcases aligned.profile _ (occurs a) with bad | bad <;> cases bad
    subst r
    exact pairIn (arrowIn (hypothesis (.head _))) (arrowIn (hypothesis (.head _)))

end LaverWA0.MoveLive.Source
