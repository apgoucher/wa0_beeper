import Mathlib.Data.Fin.Tuple.Basic
import WA0Beeper.Compiler.Owners

/-! A nested name retains the old working vector and descriptor
parameters. Its membership guard is the old parent's boundary p.
The decoder is critical at p, even when p is below every working row. -/
namespace LaverWA0.MoveLiveNest

open WA0Beeper.FiniteTable (BinaryFamily act act_strict_below_cap signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff rebase square)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveInheritedReserve (stage)
open MoveFundedCutRows (budget)
open MoveEntryReserve (Credit idle image)
open MoveEntryPort (Rows Space routed)
open MoveEntryDecoder (VectorAt moved)
open MoveLive (high)

variable {A : BinaryFamily} {m V r : Nat} {s t : Base m V}
    {p : Position m} {q : VectorAt m V} {L : Program} {a : Nat}
    {permit : List Nat → Prop}

/-- A single decoder works on the whole lower prefix. The spare row
covers the decoder's second image of the first working row. -/
structure Handle (A : BinaryFamily) (p : Position m) (q : VectorAt m V)
    (r : Nat) (s : Base m V) (a : Nat) : Prop where
  crit : signature m a = p.val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → s.coords i = move A m a (q i)
  spare : ∃ j : Fin (V+1), r+2 ≤ j.val ∧ move A m a (s.coords 0) < s.coords j

theorem Handle.keep {fs : List Nat} (h : Handle A p q r s a)
    (rows : Rows A fs s t V) :
    Handle A (through A fs p) (moved A fs q) r t (rebase A m fs a) := by
  refine ⟨MoveDecodedReserve.signatureAfter fs a p h.crit,?_,?_⟩
  · intro i hi
    rw [rows i (Nat.le_of_lt_succ i.isLt),h.row i hi]
    exact (square A fs a (q i)).symm
  · obtain ⟨j,hj,room⟩ := h.spare
    refine ⟨j,hj,?_⟩
    rw [rows j (Nat.le_of_lt_succ j.isLt),rows 0 (Nat.zero_le _),square]
    apply (through_gap_iff A fs room).2
    apply Nat.lt_of_le_of_lt (through_mono A fs room.le)
    rw [← rows j (Nat.le_of_lt_succ j.isLt)]
    exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside

def origin (A : BinaryFamily) (p : Position m) (fs : List Nat) : Prop :=
  ∃ z, p = through A fs z

def replay (A : BinaryFamily) (m : Nat) (a : Nat) (fs : List Nat) : Prop :=
  ∃ term, routed A m fs [term] = [a]

private def liftProfile (L : Program) : Program := .cut (.split 2 L) idle

def profile (L : Program) : Program := .cut (.split 2 (budget L idle)) idle

/-- Fund the first push at a coordinate that need not be a working
row. The reserve route carries a preimage for the guard alone. -/
private theorem liftGuard (low : p ≤ s.coords 0)
    (paid : Credit A (liftProfile L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ t f, t.budget < s.budget ∧ signature m f = p.val ∧
      s.head < move A m f p ∧ (∀ i, move A m f (t.coords i) < t.head) ∧
      Rows A [f] s t V ∧
      Credit A L t (fun fs => permit fs ∧ origin A p fs ∧ replay A m f fs) := by
  obtain ⟨b,fs,eq,due,allow,z,hit⟩ := paid
  have zp : z ≤ b.coords 0 := by
    rw [hit,eq.row] at low
    apply le_of_not_gt
    intro lt
    have room : (through A fs (b.coords 0)).val < m := by
      rw [← eq.row]
      exact Nat.lt_of_le_of_lt ((s.rows 0).trans s.bounded) s.inside
    exact low.not_gt ((through_gap_iff A fs lt).mpr room)
  let C := max b.head.val (idle.need (stage A m) b.head.val)
  let K := C + 1
  let advance := stage A m (2^K)
  let H := advance (advance K)
  let T := max H (L.need (stage A m) H) + 1
  change max (C+2) (advance (advance T)+1+1) ≤ b.budget.val at due
  have inside := b.inside
  have last : advance (advance T) + 1+1 ≤ b.budget.val := (Nat.le_max_right ..).trans due
  have dec : T < b.budget.val := by
    have a1 : T < advance T := MoveInheritedReserve.stage_lt A m (2^K) T
    have a2 : advance T < advance (advance T) := MoveInheritedReserve.stage_lt A m (2^K) _
    omega
  have ht : H < T := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have hn : b.head.val < K := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have kmax : K ≤ m := by change C+1 ≤ m; omega
  have zk : z.val < K := (show z.val ≤ b.head.val from zp.trans (b.rows 0)).trans_lt hn
  let a := 2^K - 2^z.val
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) zk
  have pos := Nat.two_pow_pos z.val
  have apos : 0 < a := by dsimp [a]; omega
  have small : a < 2^K := by dsimp [a]; omega
  obtain ⟨term,depth,eval⟩ := positiveKey apos
  have key : term.eval (A m) = a :=
    (eval A m).trans (Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) kmax)))
  have bound {x y : Nat} (h : x ≤ y) : act A m a x < advance y := by
    rw [← key]
    exact MoveInheritedReserve.acted term (depth.le.trans small.le) h
  have lowRow (i : Fin (V+1)) : (move A m a (b.coords i)).val < advance K :=
    bound ((show (b.coords i).val ≤ b.head.val from b.rows i).trans hn.le)
  have room (i : Fin (V+1)) : (move A m a (b.coords i)).val < H :=
    (lowRow i).trans (MoveInheritedReserve.stage_lt A m (2^K) _)
  obtain ⟨critical,target⟩ := MoveExactCutoffAction.exactHit A zk kmax
  have ltM := dec.trans inside
  let work : Base m V :=
    ⟨⟨H,(ht.trans ltM).trans (Nat.lt_succ_self _)⟩,⟨T,ltM.trans (Nat.lt_succ_self _)⟩,
      fun i => move A m a (b.coords i),fun i => (room i).le,
      fun i j lt => act_strict_below_cap A m a _ _ (b.ordered lt) ((room j).trans (ht.trans ltM)),
      ht.le,ltM⟩
  have gap : b.head < move A m a z := hn.trans_eq target.symm
  have twice (i) : move A m a (work.coords i) < work.head := bound (lowRow i).le
  have under {x : Position m} (le : x ≤ b.budget) : (through A fs x).val < m := by
    refine Nat.lt_of_le_of_lt (through_mono A fs le) ?_
    rw [← eq.budget]
    exact s.inside
  have less : work.budget < b.budget := dec
  obtain ⟨t,et⟩ := image (A := A) work fs (under less.le)
  refine ⟨t,rebase A m fs a,?_,?_,?_,?_,?_,work,fs,et,
    (Nat.le_max_right ..).trans (Nat.le_succ _),allow,⟨z,hit⟩,term,?_⟩
  · rw [et.budget,eq.budget]
    exact (through_gap_iff A fs less).2 (under less.le)
  · rw [hit]
    exact MoveDecodedReserve.signatureAfter fs a z critical
  · rw [eq.head,hit,square]
    exact (through_gap_iff A fs gap).2 (under b.bounded)
  · intro i
    rw [et.row,et.head,square]
    exact (through_gap_iff A fs (twice i)).2
      (under ((twice i).le.trans (work.bounded.trans less.le)))
  · intro i _
    rw [et.row,eq.row]
    exact (square A fs a (b.coords i)).symm
  · simp only [routed,MovePullReplay.word,List.map_cons,List.map_nil,
      LaverWA0.MoveGuardedInherited.Resume.routed,MoveStoredBody.keyName_eval,key]

/-- The second push may change high rows while acting trivially on
every old parameter after the first transport. The fresh declaration
uses p as guard and s.coords as its own saved vector. -/
structure Allocation (A : BinaryFamily) (r : Nat) (L : Program)
    (permit : List Nat → Prop) (s t : Base m V) (p : Position m) (f g : Nat) : Prop where
  drop : t.budget < s.budget
  rows : Rows A [g,f] s t V
  key : Handle A p s.coords r t f
  above : s.head < move A m f p
  below : move A m f p ≤ t.coords 0
  upper : (t.coords 0).val ≤ signature m g
  highUpper : (t.coords (high V)).val ≤ signature m g
  spare : ∃ (j : Fin (V+1)) (b : Position m), j.val = r+2 ∧ b < t.coords j ∧
    ∀ i : Fin (V+1), i.val ≤ r+1 → move A m f (t.coords i) < b
  paid : Credit A L t (fun fs => permit fs ∧ origin A p fs ∧ replay A m f fs)

theorem allocate (wide : r + 2 ≤ V) (low : p ≤ s.coords 0)
    (paid : Credit A (profile L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ t f g, Allocation A r L permit s t p f g := by
  let j : Fin (V+1) := ⟨r+2,Nat.lt_succ_of_le wide⟩
  obtain ⟨w,f,first,crit,above,twice,rows,money⟩ :=
    liftGuard (L := budget L idle) low paid
  obtain ⟨t,v,g,second,_,cover⟩ := MoveEntryDouble.push money j
  have zero : (0 : Fin (V+1)) < j := Fin.lt_def.mpr (Nat.succ_pos _)
  have same (i : Fin (V+1)) (hi : i < j) : t.coords i = w.coords i :=
    (second.low i hi).trans (second.rightRows i)
  have room : move A m f (t.coords 0) < t.coords j := by
    rw [same 0 zero]
    exact ((twice 0).trans_le cover).trans second.edge
  have highlt : high V < j := by
    change min 1 V < r+2
    omega
  have key : Handle A p s.coords r t f := by
    refine ⟨crit,?_,j,le_rfl,room⟩
    intro i hi
    exact (same i (Fin.lt_def.mpr (Nat.lt_succ_of_le hi))).trans
      (rows i (Nat.le_of_lt_succ i.isLt))
  refine ⟨t,f,g,second.leftDrop.trans first,?_,key,above,?_,?_,?_,?_,second.running⟩
  · intro i hi
    exact (second.leftRows i).trans (congrArg (move A m g) (rows i hi))
  · rw [key.row 0 (Nat.zero_le _)]
    exact through_mono A [f] low
  · rw [second.critical,same 0 zero]
    exact (w.ordered zero).le
  · rw [second.critical,same _ highlt]
    exact (w.ordered highlt).le
  · refine ⟨j,w.head,rfl,cover.trans_lt second.edge,?_⟩
    intro i hi
    rw [same i (Fin.lt_def.mpr (Nat.lt_succ_of_le hi))]
    exact twice i

variable {f g : Nat}

theorem Allocation.fits (h : Allocation A r L permit s t p f g) (i : Fin (V+1)) :
    s.coords i < move A m f p :=
  (s.rows i).trans_lt h.above

theorem Allocation.belowStrict (h : Allocation A r L permit s t p f g)
    (low : p < s.coords 0) : move A m f p < t.coords 0 := by
  have top := h.key.row 0 (Nat.zero_le _)
  have interior : (move A m f (s.coords 0)).val < m := by
    rw [← top]
    exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
  rw [top]
  exact act_strict_below_cap A m f _ _ low interior

theorem Allocation.live {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords 0)) :
    X.live (X.act [f] x) (t.coords 0) := by
  have zero := h.key.row 0 (Nat.zero_le _)
  rw [zero]
  apply X.keep ok
  change (move A m f (s.coords 0)).val < m
  rw [← zero]
  exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside

theorem Allocation.agree {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords 0)) :
    X.act [g,f] x = X.act [f] x := by
  rw [show [g,f] = [g] ++ [f] from rfl,X.append]
  exact X.fix (h.live ok) g h.upper

theorem Allocation.liveHigh {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords (high V))) :
    X.live (X.act [f] x) (t.coords (high V)) := by
  have source := h.key.row (high V) (by change min 1 V ≤ r+1; omega)
  rw [source]
  refine X.keep ok [f] ?_
  change (move A m f (s.coords (high V))).val < m
  rw [← source]
  exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside

theorem Allocation.agreeHigh {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords (high V))) :
    X.act [g,f] x = X.act [f] x := by
  rw [show [g,f] = [g] ++ [f] from rfl,X.append]
  exact X.fix (h.liveHigh ok) g h.highUpper

end LaverWA0.MoveLiveNest

/-! Reserve the last coordinate of a nested name for the member guard.
The first remains the bound for all captures, including later classes.
Every previously allocated handle in the context is transported on the
same route as the context and caller. -/
namespace LaverWA0.MoveLiveNest

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono rebase square)
open MoveEntryOwner (Value Obj Tuple Within rename env obj)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (Credit Image image)
open MoveEntryDecoder (VectorAt moved)
open MoveEntryTwiceTrace (Entry)
open MoveStructuralCutTransport (Program)
open MoveLive (high)

variable {A : BinaryFamily} {m V r : Nat} {s t u : Base m V}
    {p : Position m} {q : VectorAt m V} {L : Program} {a b f g : Nat}
    {F : Ctx} {σ : Tuple m F} {D : Desc F} {x : Obj m}
    {permit : List Nat → Prop}

/-- The middle rows encode the decoder. The first coordinate bounds
the captured assignment, and the last controls membership. -/
def vector (p : Position m) (q : VectorAt m V) : VectorAt m (V+2) :=
  Fin.cons (α := fun _ => Position m) (q (high V)) (Fin.snoc q p)

theorem vector_first : vector p q 0 = q (high V) := by
  simp [vector]

theorem vector_last : vector p q (Fin.last _) = p := by
  change vector p q (Fin.last (V+1)).succ = _
  simp [vector]

theorem vector_row (i : Fin (V+1)) : vector p q i.castSucc.succ = q i := by simp [vector]

def nested (p : Position m) (q : VectorAt m V) (D : Desc F) (σ : Tuple m F) :=
  Value.marked (vector p q) D σ

theorem rename_nested (A : BinaryFamily) (fs : List Nat) :
    rename A fs (nested p q D σ) =
      nested (through A fs p) (moved A fs q) D ((env A m F).act fs σ) := by
  unfold nested
  rw [MoveEntryOwner.rename_owner]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp only [vector_first,moved]
  | succ i => cases i using Fin.lastCases <;> simp [vector,moved]

theorem recover {p' : Position m} {q' : VectorAt m V} {τ : Tuple m F}
    (same : nested p q D σ = nested p' q' D τ) :
    p = p' ∧ q = q' ∧ Eq (α := Tuple m F) σ τ := by
  simp only [nested,Value.marked.injEq,heq_eq_eq] at same
  have hv := same.2.2.1
  refine ⟨by simpa only [vector_last] using congrFun hv (Fin.last _),?_,same.2.2.2.2⟩
  funext i
  simpa only [vector_row] using congrFun hv i.castSucc.succ

theorem nested_live {h : Position m} (lt : p < h) (fit : ∀ i, q i < h)
    (caps : ∀ {i} (j : Variable F i), Within (q (high V)) (σ j)) :
    Within h (nested p q D σ) := by
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [vector_first]; exact fit _
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [vector] using lt
      | cast i => simpa only [vector_row] using fit i
  · rw [vector_first]
    exact caps

/-- The captures use the whole old assignment. The designated old
subject is small for the new owner. The owner itself is small for the
transported parent. Its descriptor is read under the decoded assignment
at the new endpoint. -/
theorem birth (D : Desc F) (σ : Tuple m F)
    (wide : r + 2 ≤ V) (low : p < s.coords 0)
    (small : Within p x) (live : Within (s.coords 0) x)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j))
    (paid : Credit A (profile L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ t f g, Allocation A r L permit s t p f g ∧
      Within p (rename A [g,f] x) ∧
      Within (through A [g,f] p) (nested p s.coords D σ) ∧
      Within (t.coords 0) (nested p s.coords D σ) ∧
      Eq (α := Tuple m F) ((env A m F).act [g,f] σ) ((env A m F).act [f] σ) := by
  obtain ⟨t,f,g,h⟩ := allocate wide low.le paid
  have lp := low.trans (h.fits 0)
  have strict := h.belowStrict low
  refine ⟨t,f,g,h,?_,?_,nested_live (lp.trans strict)
    (fun j => (h.fits j).trans strict) caps,h.agreeHigh (X := env A m F) (x := σ) caps⟩
  · have eq : rename A [g,f] x = x :=
      (h.agree (X := obj A m) (x := x) live).trans (small.fix f h.key.crit.ge)
    rwa [eq]
  · have eq : through A [g,f] p = move A m f p :=
      Fin.ext (WA0Beeper.FiniteTable.fixes_below_signature A m g _
        (Nat.lt_of_lt_of_le strict h.upper))
    rw [eq]
    exact nested_live lp h.fits caps

/-- Renaming a captured class commutes with rebasing its decoder.
The same equation holds for raw names, recursively through their
captures, and for a graph's public key. -/
theorem rename_rebase {i : Kind} (A : BinaryFamily) (fs : List Nat) (a : Nat)
    (x : Value m i) :
    rename A [rebase A m fs a] (rename A fs x) = rename A fs (rename A [a] x) := by
  induction x with
  | number => rfl
  | raw u =>
    apply congrArg Value.raw
    cases u with
    | numeral => rfl
    | cutoff p => exact congrArg ScopeSupportFibres.Name.cutoff (square A fs a p)
    | slice q n k =>
      cases q with
      | none => rfl
      | some p => exact congrArg (fun t => ScopeSupportFibres.Name.slice (some t) n k) (square A fs a p)
  | graph k => exact congrArg Value.graph (MoveGraphRadiusKey.route_square A fs a k)
  | marked q D σ ih =>
    simp only [rename]
    congr 1
    · funext j; exact square A fs a _
    · funext s j; exact ih j
  | classOf D σ ih =>
    simp only [rename]
    congr 1
    funext s j; exact ih j

theorem env_rebase (A : BinaryFamily) (fs : List Nat) (a : Nat) (σ : Tuple m F) :
    let X := env A m F
    Eq (α := Tuple m F) (X.act [rebase A m fs a] (X.act fs σ)) (X.act fs (X.act [a] σ)) := by
  intro X
  funext i j
  exact rename_rebase A fs a _

/-- The token keeps only the decoding rows. The spare belongs to
the opener, whose capture and lookup routes may be entirely different. -/
structure Saved (A : BinaryFamily) (p : Position m) (q : VectorAt m V)
    (r : Nat) (u : Base m V) (b : Nat) : Prop where
  crit : signature m b = p.val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → u.coords i = move A m b (q i)

theorem Saved.keep {fs : List Nat} (h : Saved A p q r u b)
    (rows : Rows A fs u t (r+1)) :
    Saved A (through A fs p) (moved A fs q) r t (rebase A m fs b) := by
  refine ⟨MoveDecodedReserve.signatureAfter fs b p h.crit,?_⟩
  intro i hi
  rw [rows i hi,h.row i hi]
  exact (square A fs b (q i)).symm

/-- At an opening, the private field moves by a and the caller by a*b.
The last two equations concern all captured parameters, including
those created too late to fit below p. -/
theorem relay {i : Fin (V+1)} (key : Handle A p q r s a) (saved : Saved A p q r u b)
    (edge : u.budget < s.coords 0) (slot : Entry s t i) (rank : i.val = r+1)
    (x : Obj m) (guard : Within p x) (σ : Tuple m F) :
    let f := rebase A m [a] b
    let X := env A m F
    ∃ w, Image A [f] t w ∧ w.budget < s.budget ∧ Rows A [a] u w r ∧
      rename A [f] x = rename A [a] x ∧
      Eq (α := Tuple m F) (X.act [f] (X.act [a] σ)) (X.act [a] (X.act [b] σ)) := by
  intro f X
  have agree (j : Fin (V+1)) (hj : j.val ≤ r+1) :
      move A m f (s.coords j) = move A m a (u.coords j) := by
    rw [key.row j hj,saved.row j hj]
    exact square A [a] b (q j)
  obtain ⟨j,_,spare⟩ := key.spare
  have under : move A m f t.budget < s.budget := by
    apply lt_of_le_of_lt (through_mono A [f] slot.edge.le)
    change move A m f (s.coords i) < _
    rw [agree i rank.le]
    exact lt_of_le_of_lt (through_mono A [a] (((u.rows i).trans u.bounded).trans edge.le))
      (spare.trans_le ((s.rows j).trans s.bounded))
  obtain ⟨w,eq⟩ := image t [f] (A := A) (Nat.lt_trans under s.inside)
  refine ⟨w,eq,by rw [eq.budget]; exact under,?_,?_,env_rebase A [a] b σ⟩
  · intro k hk
    rw [eq.row,← slot.low k (Fin.lt_def.mpr (by omega))]
    exact agree k (by omega)
  · have h := rename_rebase A [a] b x
    rw [guard.fix a key.crit.ge,guard.fix b saved.crit.ge,guard.fix a key.crit.ge] at h
    exact h.trans (guard.fix a key.crit.ge).symm

/-- At fixed width V a vector with V+3 coordinates has a guard at the end.
Older outer owners have V+1 coordinates and retain row zero as guard. -/
def guardAt (V : Nat) : Obj m → Option (Position m)
  | .raw (.cutoff p) => some p
  | .raw _ => none
  | @Value.marked _ n _ q _ _ => some (if n = V+2 then q (Fin.last n) else q 0)

theorem guardAt_outer : guardAt V (.marked q D σ) = some (q 0) := by simp [guardAt]
theorem guardAt_nested : guardAt V (nested p q D σ) = some p := by
  simp [nested,guardAt,vector_last]

theorem guardAt_rename (A : BinaryFamily) (fs : List Nat) (c : Obj m) :
    guardAt V (rename A fs c) = (guardAt V c).map (through A fs) := by
  cases c with
  | raw u => cases u <;> rfl
  | marked q D σ =>
    simp only [rename,guardAt,Option.map_some]
    split <;> rfl

variable {c y : Obj m} {z : Position m} {fs : List Nat}

theorem guardAt_live (live : Within z c) (hit : guardAt V c = some p) : p < z := by
  cases c with
  | raw u =>
    cases u with
    | numeral | slice => contradiction
    | cutoff i =>
      have eq : i = p := Option.some.inj hit
      exact eq ▸ live i rfl
  | marked q D σ =>
    simp only [guardAt,Option.some.injEq] at hit
    subst p
    split <;> exact live.1 _

def IsSmallAt (V : Nat) (x c : Obj m) : Prop :=
  MoveEntryDecoder.numeralLt x c ∨ ∃ p, guardAt V c = some p ∧ Within p x

theorem small_iff (hit : guardAt V c = some p) :
    IsSmallAt V x c ↔ Within p x := by
  refine ⟨?_,fun h => .inr ⟨p,hit,h⟩⟩
  rintro (⟨_,_,_,rfl,_⟩ | ⟨z,h,mark⟩)
  · contradiction
  · exact Option.some.inj (h.symm.trans hit) ▸ mark

theorem IsSmallAt.keep (h : IsSmallAt V x c) (ok : Within (s.coords 0) c)
    (rows : Rows A fs s t 0) : IsSmallAt V (rename A fs x) (rename A fs c) := by
  rcases h with num | ⟨p,hit,good⟩
  · exact .inl num.keep
  have safe : (through A fs p).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono A fs (guardAt_live ok hit).le)
    rw [← rows 0 le_rfl]
    exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
  exact .inr ⟨through A fs p,by rw [guardAt_rename,hit]; rfl,good.keep fs safe⟩

private theorem up {i : Kind} {v : Value m i} (h : Within p v) (le : p ≤ z) :
    Within z v := by
  induction v with
  | number => trivial
  | raw => exact fun _ e => lt_of_lt_of_le (h _ e) le
  | graph => exact lt_of_lt_of_le h le
  | marked => exact ⟨fun j => lt_of_lt_of_le (h.1 j) le,h.2⟩
  | classOf _ _ ih => exact fun j => ih j (h j)

theorem IsSmallAt.trans (h : IsSmallAt V x y) (k : IsSmallAt V y c) : IsSmallAt V x c := by
  rcases k with ⟨j,l,rfl,rfl,jl⟩ | ⟨z,hit,mark⟩
  · rcases h with ⟨i,j',rfl,eq,ij⟩ | ⟨_,bad,_⟩
    · cases eq
      exact .inl ⟨_,_,rfl,rfl,ij.trans jl⟩
    · contradiction
  · apply (small_iff hit).mpr
    rcases h with ⟨_,_,rfl,_⟩ | ⟨p,hp,inside⟩
    · exact fun _ impossible => nomatch impossible
    · exact up inside (guardAt_live mark hp).le

/-- Nested allocation from a live parent and a smallness mark. The
new declaration stores the original captures, with their decoded
image equal to the child's transported assignment. -/
theorem birthAt (D : Desc F) (σ : Tuple m F)
    (wide : r + 2 ≤ V) (parent : Within (s.coords 0) c)
    (hit : guardAt V c = some p) (small : IsSmallAt V x c)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j))
    (paid : Credit A (profile L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ t f g, Allocation A r L permit s t p f g ∧
      IsSmallAt V (rename A [g,f] x) (nested p s.coords D σ) ∧
      IsSmallAt V (nested p s.coords D σ) (rename A [g,f] c) ∧
      Within (t.coords 0) (nested p s.coords D σ) ∧
      Eq (α := Tuple m F) ((env A m F).act [g,f] σ) ((env A m F).act [f] σ) := by
  have low := guardAt_live parent hit
  have prev := (small_iff hit).mp small
  obtain ⟨t,f,g,h,lower,upper,live,same⟩ :=
    birth D σ wide low prev (up prev low.le) caps paid
  exact ⟨t,f,g,h,(small_iff guardAt_nested).mpr lower,
    .inr ⟨_,by rw [guardAt_rename,hit]; rfl,upper⟩,live,same⟩

end LaverWA0.MoveLiveNest
