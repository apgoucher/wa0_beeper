import WA0Beeper.Compiler.Allocation

/-! Recover the cutoff's origin from the same route as the credit.
The proof field can come from a later call. Its only requirements
are its type and the access granted by the current frame. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple Within rename obj)
open MovePullFunding (Base request Funded)
open MoveEntryPort (Rows)
open MoveEntryReserve (Credit)
open MoveStructuralCutTransport (Program)
open MoveReserve (through through_mono)
open ScopeSupportFibres (Position)
open MoveLiveNest (origin guardAt IsSmallAt)

variable {m V r : Nat} {s t : Base m V} {L : Program} {f g : List Nat}
  {A : BinaryFamily} {X : Space A m} {C : Context X V} {x : X.carrier}
  {z : Position m} {E : Evidence m V} {T : Ty m}

/-- The caller and the whole captured assignment travel by f. The
field on g crosses just the rows through its own type rank. -/
structure WitnessHop (C : Context X V) (x : X.carrier) (s t : Base m V)
    (p : Position m) (r : Nat) (L : Program) (f g : List Nat) : Prop where
  kept : Rows A f s t V
  sent : Rows A g s t r
  drop : t.budget < s.budget
  hits : through A f p = s.coords 0
  fixes : ∀ z < s.coords 0, through A g z = z
  agree : ∀ z < p, through A g z = through A f z
  paid : Credit A L t (C.permit (X.act f x))

theorem witnessStep (less : z < s.coords 0)
    (pay : Credit A (request r L) s (fun gs => C.permit x gs ∧ origin A z gs)) :
    ∃ t f g, WitnessHop C x s t z r L f g := by
  obtain ⟨b,fs,eq,due,permit,p,rfl⟩ := pay
  have lt : p < b.coords 0 := by
    by_contra! bad
    rw [eq.row] at less
    exact less.not_ge (through_mono A fs bad)
  let cover : Funded A (request r L) fs s.state :=
    ⟨b,due,eq.head,eq.budget,eq.row⟩
  let layout := MovePullFunding.place cover s.valid lt
  let next := MovePullFunding.resume cover s.valid lt
  have beq : through A fs next.base.budget = through A layout.fs layout.bound :=
    next.image.budget.symm
  have safe : (through A fs next.base.budget).val < m := by
    rw [beq]
    exact Nat.lt_trans layout.oldBudget s.inside
  obtain ⟨t,image⟩ := MoveEntryReserve.image next.base fs safe
  have rows (i) : t.coords i = through A layout.fs (s.coords i) := by
    rw [image.row,← next.coords]
    change through A layout.fs (min (s.coords i) layout.bound) = _
    rw [min_eq_left ((s.rows i).trans layout.above.le)]
  refine ⟨t,layout.fs,layout.gs,fun i _ => rows i,?_,?_,
    layout.hits less,layout.below,layout.anchored,?_⟩
  · intro i hi
    exact (rows i).trans (layout.rows i hi (s.rows i)).symm
  · rw [image.budget,beq]
    exact layout.oldBudget
  · exact ⟨next.base,fs,image,next.paid,
      C.replay x fs (MovePullFunding.original cover p).left permit⟩

theorem Frame.lookup {Ts : List (Ty m)} {vs : List Cell}
    (frame : Frame E s Ts vs) (j : Nat) (h : Ts[j]? = some T) :
    ∃ v, vs[j]? = some v ∧ E s T v := by
  induction frame generalizing j with
  | nil => simp at h
  | cons head _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst T
      exact ⟨_,rfl,head⟩
    | succ j => exact ih j h

namespace Source

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {c : Raw F} {σ : Tuple m F}

abbrev WitnessStep (K : Book F) (σ : Tuple m F) (s t : Base m V)
    (z : Position m) (r : Nat) (L : Program) (f g : List Nat) :=
  WitnessHop (declarations.context K m V) σ s t z r L f g

theorem witnessSite (hc : valueTerm c = true) (active : Record.outer c ∈ K)
    (live : (space m F).live σ s) (book : BookAt K σ s)
    (money : Credit tab (request r L) s ((declarations.context K m V).permit σ)) :
    ∃ z t f g, guardAt V (raw σ c) = some z ∧ z < s.coords 0 ∧ WitnessStep K σ s t z r L f g := by
  have cut : IsCut V (raw σ c) := (localFact book active).1
  obtain ⟨p,hit⟩ := cut
  have low := MoveLiveNest.guardAt_live (V := V) (c := raw σ c) ((arg m c hc).live live) hit
  obtain ⟨w,f,g,step⟩ := witnessStep (C := declarations.context K m V) (x := σ) (r := r) (L := L)
    low (money.change (fun _ h => ⟨h,origins_iff.mp h.1 _ active c rfl p hit⟩))
  exact ⟨p,w,f,g,hit,low,step⟩

theorem receiveWitness {y : Obj m} (step : WitnessStep K σ s t z r L f g)
    (hit : guardAt V (raw σ c) = some z) (live : Within (s.coords 0) y) :
    rename tab g y = y ∧ Within (t.coords 0) y ∧
    IsSmallAt V y (raw ((space m F).act f σ) c) := by
  have same : rename tab g y = y := MoveEntryCollect.fixed (Z := obj tab m) (z := y) live g step.fixes
  have remains : Within (t.coords 0) (rename tab g y) :=
    step.sent.live (X := obj tab m) (x := y) live
  rw [same] at remains
  refine ⟨same,remains,.inr ⟨s.coords 0,?_,live⟩⟩
  rw [raw_move,MoveLiveNest.guardAt_rename,hit,Option.map_some,step.hits]

end Source
end LaverWA0.MoveLive

/-! The witness slot stays open while the retained environment moves.
Both copies of the original evidence can be used by the child. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj rename env)
open MovePullFunding (Base request)
open MoveLiveNest (guardAt IsSmallAt)
open ScopeSupportFibres (Position)
open MoveStructuralCutTransport (Program)

local notation "tab" => WA0Beeper.tables

variable {F A : Ctx} {K : Book F} {Γ : Assumptions F} {c : Raw F}
    {m V : Nat} {s t : Base m V} {z : Position m} {E : Evidence m V}
    {σ : Tuple m F} {L : Program} {f g : List Nat}

def ClearArgs (ρ : Actual A F) : Prop := ∀ {i} (j : Variable A i), valueTerm (ρ j) = true

def arguments (ρ : Actual A F) (σ : Tuple m F) : Tuple m A :=
  fun j => (ρ j).eval (dataEnv (empty m) σ)

theorem arguments_move (ρ : Actual A F) (ok : ClearArgs ρ) (σ : Tuple m F) (fs : List Nat) :
    Eq (α := Tuple m A) (arguments ρ ((space m F).act fs σ)) ((space m A).act fs (arguments ρ σ)) := by
  funext i j
  exact (arg m (ρ j) (ok j)).commute fs σ

theorem read_inst (p : Form A) (ρ : Actual A F) (ok : ClearArgs ρ) (σ : Tuple m F) :
    Conv tab (read (inst p ρ) (empty m) σ) (read p (empty m) (arguments ρ σ)) :=
  read_subst tab p (.free_map ρ) ⟨fun _ => rfl,ok⟩ (Env.ext (fun _ => rfl) (fun _ => rfl))

theorem read_next (p : Form (.raw::A)) (ρ : Actual A F) (ok : ClearArgs ρ)
    (σ : Tuple m F) (y : Obj m) :
    Conv tab (read (pullNext p ρ) (empty m) (cons y σ))
      (read p (empty m) (cons y (arguments ρ σ))) := by
  apply read_subst tab p (.free_map (VariableSubstitution.liftFree Kind.raw ρ))
  · refine ⟨fun _ => rfl,?_⟩
    intro i j
    cases j with
    | here => rfl
    | there k => exact clearLift _ (ok k) Kind.raw
  · have e : dataEnv (empty m) (cons y σ) =
        (dataEnv (empty m) σ).pushFree (sort := Kind.raw) (show (dataModel m).Carrier .raw from y) :=
      Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)
    refine Env.ext (fun _ => rfl) ?_
    intro i j
    cases j with
    | here => rfl
    | there k =>
      change ((ρ k).weakenFree Kind.raw).eval (dataEnv (empty m) (cons y σ)) = _
      rw [e,FirstOrder.Term.eval_weakenFree]
      rfl

/-- Localisation certifies every parameter at the guard itself.
The witness hole and arbitrary classes in the outer scope are excluded. -/
theorem anchoredLive {ρ : Actual A F} (anchor : Anchored K c ρ) (book : BookAt K σ s)
    (hit : guardAt V (raw σ c) = some z) : (env tab m A).live (arguments ρ σ) z := by
  suffices ∀ {i : Kind} (a : Expr F i), Localized K c a →
      Within z (a.eval (dataEnv (empty m) σ)) from fun {_} j => this (ρ j) (anchor j)
  intro i a loc
  cases loc with
  | number n => rw [number_eval]; trivial
  | marked a h =>
    have small : IsSmallAt V (raw σ a) (raw σ c) := localFact book h
    exact (MoveLiveNest.small_iff hit).mp small

theorem transportProof {p : Form (.raw::A)} {ρ : Actual A F}
    {w : Raw F} {v : Cell} (ok : ClearArgs ρ) (hw : valueTerm w = true)
    (keep : Keeps tab E) (support : (env tab m A).live (arguments ρ σ) z)
    (low : z < s.coords 0) (step : WitnessStep K σ s t z (formulaRank p) L f g)
    (fixed : rename tab g (raw σ w) = raw σ w)
    (value : E s (read (inst p (VariableSubstitution.cons w ρ)) (empty m) σ) v) :
    E t (read (pullNext p ρ) (empty m) (cons (raw σ w) ((space m F).act f σ))) v := by
  have clear : ClearArgs (VariableSubstitution.cons w ρ) := by
    intro i j
    cases j with
    | here => exact hw
    | there k => exact ok k
  let τ : Tuple m A := arguments ρ σ
  have typed : E s ((atForm m p).run (cons (raw σ w) τ)) v :=
    keep.convert value (read_subst tab p (.free_map (VariableSubstitution.cons w ρ))
      (β' := empty m) (σ' := cons (raw σ w) τ) ⟨fun _ => rfl,clear⟩
      (Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)))
  have moved := keep.move (t := t) (fs := g) typed (by rw [(atForm m p).height (cons (raw σ w) τ)]; exact step.sent)
  have same : Eq (α := Tuple m A) ((space m A).act g τ) (arguments ρ ((space m F).act f σ)) :=
    (MoveEntryCollect.supported (Z := env tab m A) (z := τ) support f g step.agree
      (fun _ h => step.fixes _ (h.trans low))).trans (arguments_move ρ ok σ f).symm
  have align : Eq (α := (space m (.raw::A)).carrier)
      (@Space.act tab m (space m (.raw::A)) g (cons (raw σ w) τ))
      (cons (raw σ w) (arguments ρ ((space m F).act f σ))) := by
    refine (cons_map tab g (raw σ w) τ).trans ?_
    rw [fixed]
    exact congrArg (fun x : Tuple m A => @cons m _ Kind.raw (raw σ w) x) same
  have used := ((atForm m p).act g (cons (raw σ w) τ)).trans (congrArg (atForm m p).run align)
  exact keep.convert (used ▸ moved : E t ((atForm m p).run (cons (raw σ w) (arguments ρ ((space m F).act f σ)))) v) (read_next p ρ ok ((space m F).act f σ) (raw σ w)).symm

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

theorem recordWitness {y : Obj m} (parent : Within (s.coords 0) (raw σ c))
    (live : (space m F).live σ s) (book : BookAt K σ s)
    (young : Within (s.coords 0) y) (small : IsSmallAt V y (raw σ c)) :
    BookAt (.small newest (c.weakenFree Kind.raw) :: liftBook .raw K) (cons y σ) s := by
  intro fs t rows a h
  rcases List.mem_cons.mp h with rfl | old
  · have after := small.keep parent (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have ok : HoldsAt (cons (rename tab fs y) ((space m F).act fs σ)) t
        (.small newest (c.weakenFree Kind.raw)) := by
      change IsSmallAt V (rename tab fs y)
        (raw (cons (rename tab fs y) ((space m F).act fs σ)) (c.weakenFree Kind.raw))
      rw [raw_lift ((space m F).act fs σ) (rename tab fs y) c,raw_move]
      exact after
    exact (congrArg (fun z : Tuple m (.raw::F) =>
      HoldsAt z t (.small newest (c.weakenFree Kind.raw))) (cons_map tab fs y σ)).symm ▸ ok
  · exact (declarations_lift (K := K) (x := σ) (s := s) y live young book).1 fs t rows a old

/-- The field number is fixed by the derivation. The original stack and
its moved copy of this very field remain available in the child. -/
theorem pull {q : Form F} (active : Record.outer c ∈ K) (hc : valueTerm c = true)
    (p : Form (.raw::A)) (ρ : Actual A F) (clear : ClearArgs ρ) (anchor : Anchored K c ρ)
    (w : Raw F) (hw : valueTerm w = true)
    (given : inst p (VariableSubstitution.cons w ρ) ∈ Γ)
    (body : Open declarations (.small newest (c.weakenFree Kind.raw) :: liftBook .raw K)
        (pullNext p ρ :: liftHyps .raw Γ) (q.weakenFree Kind.raw)) :
    Open declarations K Γ q := by
  obtain ⟨r,L,code,child⟩ := body
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp given
  refine ⟨max r (formulaRank p + 2),request (formulaRank p) L,
    .declare (.shuffle [0,j+1] 1 code),?_⟩
  intro m V wide x s E vs keep live money book frame
  obtain ⟨k,rest,rfl,_,tail⟩ := frame.uncons
  have lookup : (types (X := space m F) x (stack m Γ))[j]? =
      some ((atForm m (inst p (VariableSubstitution.cons w ρ))).run x) := by
    simp [types,stack,found]
  obtain ⟨v,index,stored⟩ := tail.lookup j lookup
  obtain ⟨z,t,f,g,hit,low,step⟩ := witnessSite (σ := x) hc active live book money
  have witness : Within (s.coords 0) (raw x w) := (arg m w hw).live live
  obtain ⟨fixed,young,mark⟩ := receiveWitness step hit witness
  have proof := transportProof (p := p) (w := w) (σ := x) clear hw keep
    (anchoredLive anchor book hit) low step fixed stored
  let τ : Tuple m F := (space m F).act f x
  have valid : (space m F).live τ t := (space m F).keep (x := x) live step.kept
  have saved := (declarations.context K m V).keep live book step.kept
  have owner : Within (t.coords 0) (raw τ c) := (arg m c hc).live valid
  have newBook := recordWitness (K := K) (σ := τ) owner valid saved young mark
  have moved := frame.keep keep step.kept
  rw [types_act] at moved
  obtain ⟨_,_,e,caller,old⟩ := moved.uncons
  cases e
  refine Checked.advance step.drop (Checked.shuffle (ys := [k,v]) ?_ ?_)
  · simp [fetch,index]
  · exact child m V (by omega) (cons (raw x w) τ) t E (k::v::rest) keep
      (extendLive (s := t) (x := τ) (y := raw x w) valid young)
      (step.paid.change (fun _ h => ⟨liftOrigins (raw x w) h.1,liftLinks (raw x w) h.2⟩)) newBook
      (.cons (keep.convert caller (.kont (read_lift tab q (empty m) τ (raw x w)).symm))
        (.cons proof (liftFrame (Γ := Γ) keep τ (raw x w) old)))

end LaverWA0.MoveLive.Source
