import WA0Beeper.Compiler.Funding
import WA0Beeper.Compiler.Calculus

/-! The semantic view of a live entry retains all rows, including the
ones above the next call. The payment is made at the original layout.
It is available again after every finite admissible transport. -/
namespace LaverWA0.MoveEntryReserve
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveInheritedReserve (stage)

variable {A : BinaryFamily} {m V : Nat} {s t u : Base m V} {fs gs : List Nat}

structure Image (A : BinaryFamily) (fs : List Nat) (s t : Base m V) : Prop where
  budget : t.budget = through A fs s.budget
  head : t.head = through A fs s.head
  row : ∀ i, t.coords i = through A fs (s.coords i)

theorem Image.id (s : Base m V) : Image A [] s s := ⟨rfl,rfl,fun _ => rfl⟩

theorem Image.thenMap (a : Image A fs s t) (b : Image A gs t u) :
    Image A (gs ++ fs) s u := by
  constructor
  · rw [b.budget,a.budget]; simp [through,List.foldr_append]
  · rw [b.head,a.head]; simp [through,List.foldr_append]
  · intro i; rw [b.row,a.row]; simp [through,List.foldr_append]

theorem image (s : Base m V) (fs : List Nat) (h : (through A fs s.budget).val < m) :
    ∃ t, Image A fs s t := by
  let t : Base m V := ⟨through A fs s.head,through A fs s.budget,
    fun i => through A fs (s.coords i),fun i => through_mono A fs (s.rows i),
    fun i _ lt => (through_gap_iff A fs (s.ordered lt)).2
      (Nat.lt_of_le_of_lt (through_mono A fs ((s.rows i).trans s.bounded)) h),
    through_mono A fs s.bounded,h⟩
  exact ⟨t,rfl,rfl,fun _ => rfl⟩

/-- A permission may require provenance along the very route that
transports the reserve. Both sides of a cut retain that route. -/
def Credit (A : BinaryFamily) (L : Program) (t : Base m V) (permit : List Nat → Prop) : Prop :=
  ∃ s fs, Image A fs s t ∧ L.need (stage A m) s.head.val ≤ s.budget.val ∧ permit fs

abbrev Paid (A : BinaryFamily) (L : Program) (t : Base m V) : Prop :=
  Credit A L t (fun _ => True)

theorem Credit.keep {L} {P Q : List Nat → Prop} (p : Credit A L s P) (a : Image A fs s t)
    (route : ∀ gs, P gs → Q (fs ++ gs)) : Credit A L t Q := by
  obtain ⟨b,gs,h,f,yes⟩ := p
  exact ⟨b,_,h.thenMap a,f,route gs yes⟩

theorem Credit.change {L} {P Q : List Nat → Prop} (p : Credit A L s P)
    (sub : ∀ gs, P gs → Q gs) : Credit A L s Q := by
  obtain ⟨b,gs,h,f,yes⟩ := p
  exact ⟨b,gs,h,f,sub gs yes⟩

def idle : Program := .block (.body 0 0)

/-- The saved world and the running world need agree only below the
pivot. The former can have an entirely different remaining reserve. -/
structure Save (A : BinaryFamily) (s t u : Base m V) (row : Fin (V+1)) (actor : Nat)
    (L R : Program) (permit : List Nat → Prop) : Prop where
  running : Credit A L t permit
  saved : Credit A R u permit
  leftDrop : t.budget < s.budget
  edge : u.budget < t.coords row
  rightRows : ∀ i, u.coords i = s.coords i
  leftRows : ∀ i, t.coords i = move A m actor (s.coords i)
  low : ∀ i, i < row → t.coords i = u.coords i
  critical : signature m actor = (s.coords row).val

end LaverWA0.MoveEntryReserve

/-! At the chosen row, an allocation pays for a second application
of its actor. Both images fit under the same working head. -/
namespace LaverWA0.MoveEntryDouble

open WA0Beeper.FiniteTable (BinaryFamily act act_strict_below_cap)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff rebase square)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveInheritedReserve (stage)
open MoveFundedCutRows (budget)
open MoveEntryReserve (Credit Save image)

variable {A : BinaryFamily} {m V : Nat} {s : Base m V}

theorem push {L R : Program} {permit : List Nat → Prop}
    (p : Credit A (budget L R) s permit) (row : Fin (V+1)) :
    ∃ t u actor, Save A s t u row actor L R permit ∧ move A m actor (t.coords row) < t.head ∧ s.head ≤ u.budget := by
  obtain ⟨b,fs,eq,paid,allow⟩ := p
  let C := max b.head.val (R.need (stage A m) b.head.val)
  let K := C+1
  let advance := stage A m (2^K)
  let H := advance K
  let T := max H (L.need (stage A m) H) + 1
  change max (C+2) (advance T+1+1) ≤ b.budget.val at paid
  have first : C+2 ≤ b.budget.val := (Nat.le_max_left ..).trans paid
  have last : advance T + 1+1 ≤ b.budget.val := (Nat.le_max_right ..).trans paid
  have dec : T < b.budget.val := by
    have lt : T < advance T := MoveInheritedReserve.stage_lt A m (2^K) T
    omega
  have inside := b.inside
  have ltM := dec.trans inside
  have hT : H < T := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have headK : b.head.val < K := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have cap : K ≤ m := by change C+1 ≤ m; omega
  let z := (b.coords row).val
  have zK : z < K := (show z ≤ b.head.val from b.rows row).trans_lt headK
  let a := 2^K - 2^z
  have pos := Nat.two_pow_pos z
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) zK
  have apos : 0 < a := by dsimp [a]; omega
  have small : a < 2^K := by dsimp [a]; omega
  obtain ⟨term,depth,eval⟩ := positiveKey apos
  have key : term.eval (A m) = a :=
    (eval A m).trans (Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) cap)))
  have bound {x : Nat} (hx : x ≤ K) : act A m a x < H := by
    rw [← key]
    exact MoveInheritedReserve.acted term (depth.le.trans small.le) hx
  obtain ⟨crit,hit⟩ := MoveExactCutoffAction.exactHit A zK cap
  have coords (i : Fin (V+1)) : (move A m a (b.coords i)).val < H :=
    bound ((show (b.coords i).val ≤ b.head.val from b.rows i).trans headK.le)
  let work : Base m V :=
    ⟨⟨H,(hT.trans ltM).trans (Nat.lt_succ_self _)⟩,⟨T,ltM.trans (Nat.lt_succ_self _)⟩,
      fun i => move A m a (b.coords i),fun i => (coords i).le,
      fun i j lt => act_strict_below_cap A m a _ _ (b.ordered lt) ((coords j).trans (hT.trans ltM)),
      hT.le,ltM⟩
  let held : Base m V :=
    ⟨b.head,⟨C,by omega⟩,b.coords,b.rows,b.ordered,Nat.le_max_left ..,by change C < m; omega⟩
  have edge : held.budget < work.coords row := by
    change C < act A m a z
    exact (Nat.lt_succ_self C).trans_eq hit.symm
  have twice : move A m a (work.coords row) < work.head := by
    change act A m a (act A m a z) < H
    change act A m a z = K at hit
    rw [hit]
    exact bound le_rfl
  have drop : held.budget < b.budget := by change C < b.budget.val; omega
  have under {x : Position m} (le : x ≤ b.budget) : (through A fs x).val < m := by
    refine Nat.lt_of_le_of_lt (through_mono A fs le) ?_
    rw [← eq.budget]
    exact s.inside
  have less : work.budget < b.budget := dec
  obtain ⟨t,et⟩ := image (A := A) work fs (under less.le)
  obtain ⟨u,eu⟩ := image (A := A) held fs (under drop.le)
  refine ⟨t,u,rebase A m fs a,?_,?_,?_⟩
  · refine ⟨⟨work,fs,et,(Nat.le_max_right ..).trans (Nat.le_succ _),allow⟩,
      ⟨held,fs,eu,Nat.le_max_right ..,allow⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [et.budget,eq.budget]
      exact (through_gap_iff A fs less).2 (under less.le)
    · rw [eu.budget,et.row]
      exact (through_gap_iff A fs edge).2 (under drop.le)
    · intro i
      exact (eu.row i).trans (eq.row i).symm
    · intro i
      rw [et.row,eq.row,square]
    · intro i hi
      rw [et.row,eu.row]
      apply congrArg (through A fs)
      exact Fin.ext (WA0Beeper.FiniteTable.fixes_below_signature A m a _
        ((show (b.coords i).val < z from b.ordered hi).trans_eq crit.symm))
    · rw [eq.row]
      exact MoveDecodedReserve.signatureAfter fs a (b.coords row) crit
  · rw [et.row,et.head,square]
    exact (through_gap_iff A fs twice).2
      (under (twice.le.trans (work.bounded.trans less.le)))
  · rw [eq.head,eu.budget]
    exact through_mono A fs (show b.head ≤ held.budget from Nat.le_max_left ..)

end LaverWA0.MoveEntryDouble

namespace LaverWA0.MoveEntryReserve

open WA0Beeper.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

variable {A : BinaryFamily} {m V : Nat} {s : Base m V}

/-- Allocate from an inherited payment, without asking the saved body
to predict what transports or arguments will precede its invocation. -/
theorem save {L R : Program} {permit : List Nat → Prop} (p : Credit A (budget L R) s permit) (row : Fin (V+1)) :
    ∃ t u actor, Save A s t u row actor L R permit := by
  obtain ⟨t,u,a,saved,_,_⟩ := MoveEntryDouble.push p row
  exact ⟨t,u,a,saved⟩

end LaverWA0.MoveEntryReserve

/-! Evidence is tested at the entry that uses it. A negative value
retains a paid world and a contract for every admissible future image.
The positive argument is supplied only at that future entry. -/
namespace LaverWA0.MoveEntryPort

open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position)
open MoveReserve (through)
open MovePullFunding (Base)

structure Space (A : BinaryFamily) (m : Nat) where
  carrier : Type
  act : List Nat → carrier → carrier
  nil : ∀ x, act [] x = x
  append : ∀ gs fs x, act (gs ++ fs) x = act gs (act fs x)
  live : carrier → Position m → Prop
  keep : ∀ {x p}, live x p → ∀ fs, (through A fs p).val < m →
    live (act fs x) (through A fs p)
  fix : ∀ {x p}, live x p → ∀ a, p.val ≤ signature m a → act [a] x = x

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
    {s t : Base m V} {fs : List Nat} {x : X.carrier}

def Rows (A : BinaryFamily) (fs : List Nat) (s t : Base m V) (r : Nat) :=
  ∀ i : Fin (V+1), i.val ≤ r → t.coords i = through A fs (s.coords i)

theorem Rows.live {r} (h : Rows A fs s t r) (ok : X.live x (s.coords 0)) :
    X.live (X.act fs x) (t.coords 0) := by
  have eq := h 0 (Nat.zero_le _)
  rw [eq]
  apply X.keep ok
  rw [← eq]
  exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside

/-- Replay a word from the saved program on its current route. -/
abbrev routed (A : BinaryFamily) (m : Nat) (fs : List Nat) (ts : List Term) :=
  (MovePullReplay.word A m fs ts).map (·.eval (A m))

/-- A substitution transports an assignment and preserves its support bound. -/
structure Sub (X Y : Space A m) where
  run : X.carrier → Y.carrier
  commute : ∀ fs x, run (X.act fs x) = Y.act fs (run x)
  live : ∀ {x p}, X.live x p → Y.live (run x) p

end LaverWA0.MoveEntryPort

/-! A closed command needs one funded entry. Its profile and width
are fixed before the table is chosen. The initial assignment is live
at row zero and the initial hypothesis context is empty. -/
namespace LaverWA0.MoveEntryRoot
open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveStructuralCutTransport (Program)
open MoveInheritedReserve (stage)
open MovePullFunding (Base)
open MoveEntryReserve (Paid Image idle)

/-- The extra cut is only a numerical bound. Its right side pays for
the actual program and the maximum reserves space for every row. -/
theorem threshold (A : BinaryFamily) (J V : Nat) (L : Program) :
    ∃ h, ∀ m, (∀ p, (A m).FirstZero 1 p → 2^h ≤ p) →
      ∃ s : Base m V, Paid A L s ∧ ∀ i, (s.coords i).val = J + i.val := by
  obtain ⟨h,cover⟩ := MoveStructuralCutTransport.threshold A (.cut idle L) (J+V)
  refine ⟨h,?_⟩
  intro m large
  obtain ⟨B,inside,room⟩ := cover m large
  have bound : max (J+V) (L.need (stage A m) (J+V)) + 2 ≤ B.val :=
    (Nat.le_max_left ..).trans room
  have top : J+V ≤ B.val := by omega
  let head : Position m := ⟨J+V,by omega⟩
  let coords (i : Fin (V+1)) : Position m := ⟨J+i.val,by omega⟩
  have rows (i : Fin (V+1)) : coords i ≤ head :=
    Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) J
  have ordered : StrictMono coords := fun _ _ lt => Nat.add_lt_add_left lt J
  let s : Base m V := ⟨head,B,coords,rows,ordered,top,inside⟩
  have paid : L.need (stage A m) (J+V) ≤ B.val := by omega
  exact ⟨s,⟨s,[],Image.id s,paid,trivial⟩,fun _ => rfl⟩

end LaverWA0.MoveEntryRoot

/-! Raw arguments range over names supported below the current first
row. The allocator moves that row, leaving every old argument fixed.
Only active outer cutoffs require a preimage on the reserve route. -/
namespace LaverWA0.MoveEntryRaw

open WA0Beeper.FiniteTable (BinaryFamily fixes_below_signature)
open ScopeSupportFibres (Name Position rename support)
open MoveReserve (through through_gap_iff through_mono)
open MoveEntryPort (Space)

variable {m : Nat}
abbrev Raw (m : Nat) := Name (Position m)

def Fits (u : Raw m) (p : Position m) : Prop := ∀ q ∈ support u, q < p

theorem fixed (u : Raw m) (f : Position m → Position m) (h : ∀ q ∈ support u, f q = q) :
    rename f u = u := by
  cases u with
  | numeral => rfl
  | cutoff p => exact congrArg Name.cutoff (h _ rfl)
  | slice q n k =>
    cases q with
    | none => rfl
    | some p => exact congrArg (fun t => Name.slice (some t) n k) (h p rfl)

def names (A : BinaryFamily) (m : Nat) : Space A m where
  carrier := Raw m
  act fs u := rename (through A fs) u
  nil u := fixed u _ (fun _ _ => rfl)
  append gs fs u := by
    have e : ∀ p : Position m, through A (gs ++ fs) p = through A gs (through A fs p) :=
      fun _ => by simp [through,List.foldr_append]
    cases u with
    | numeral => rfl
    | cutoff p => exact congrArg Name.cutoff (e p)
    | slice p n k => cases p <;> simp [rename,e]
  live := Fits
  keep {x p} ok fs room q h := by
    rw [ScopeSupportFibres.support_rename] at h
    change (support x).map (through A fs) = some q at h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (through_gap_iff A fs (ok z hz)).2
      (Nat.lt_of_le_of_lt (through_mono A fs (ok z hz).le) room)
  fix {x p} ok a h := fixed x _ fun q hq =>
    Fin.ext (fixes_below_signature A m a q (Nat.lt_of_lt_of_le (ok q hq) h))

end LaverWA0.MoveEntryRaw

namespace LaverWA0.MoveEntryPull

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through)
open MoveEntryPort (Space)

variable {A : BinaryFamily} {m : Nat}

/-- Free parameters outside the witness hole can be tuples of any
length. Agreement is required only on their support. -/
def Supported (Z : Space A m) (z : Z.carrier) (p : Position m) : Prop :=
  ∀ f g, (∀ i < p, through A g i = through A f i) →
    (∀ i < p, through A g i = i) → Z.act g z = Z.act f z

end LaverWA0.MoveEntryPull

/-! Registration for the collection rule. The declaration retains the
support bound of its captured parameters at the cutoff itself. Neither
the marked first argument nor the witness needs to exist at declaration. -/
namespace LaverWA0.MoveEntryCollect
open WA0Beeper.FiniteTable (BinaryFamily signature signature_le signature_lt_act le_act)
open ScopeSupportFibres (Position)
open MoveReserve (through)
open MoveEntryPull (Supported)
open MoveEntryPort (Space)

variable {A : BinaryFamily} {m : Nat} {Z : Space A m}

/-- Fixedness of a whole word below the activation point implies
fixedness of the original captured assignment at each single step. -/
theorem fixed {p : Position m} {z : Z.carrier} (live : Z.live z p)
    (fs : List Nat) (h : ∀ i < p, through A fs i = i) : Z.act fs z = z := by
  induction fs with
  | nil => exact Z.nil _
  | cons a fs ih =>
    have tail (i : Position m) (lt : i < p) : through A fs i = i := by
      apply le_antisymm
      · exact (le_act A m a _ (Nat.le_of_lt_succ (through A fs i).isLt)).trans_eq
          (congrArg Fin.val (h i lt))
      · suffices ∀ js : List Nat, i ≤ through A js i from this fs
        intro js
        induction js with
        | nil => exact le_rfl
        | cons g js sub => exact sub.trans (le_act A m g _ (Nat.le_of_lt_succ (through A js i).isLt))
    have high : p.val ≤ signature m a := by
      by_contra! lo
      let i : Position m := ⟨signature m a,Nat.lt_succ_of_le (signature_le ..)⟩
      have act := signature_lt_act A m a (Nat.lt_of_lt_of_le lo (Nat.le_of_lt_succ p.isLt))
      have e := h i lo
      change ScopeSupportFibres.move A m a (through A fs i) = i at e
      rw [tail i lo] at e
      exact act.ne (congrArg Fin.val e).symm
    rw [show a::fs = [a] ++ fs from rfl,Z.append,ih tail]
    exact Z.fix live a high

theorem supported {p : Position m} {z : Z.carrier} (live : Z.live z p) :
    Supported Z z p :=
  fun f g agree fix => (fixed live g fix).trans
    (fixed live f (fun i hi => (agree i hi).symm.trans (fix i hi))).symm

end LaverWA0.MoveEntryCollect

/-! An assignment exposes just the graph's public key. -/
namespace LaverWA0.MoveEntryGraph

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveReserve (through through_mono)
open MoveGraphRadiusKey (Key route route_key)
open MoveEntryPort (Space)

variable {m : Nat}

theorem radius (A : BinaryFamily) (fs : List Nat) (k : Key m) :
    (route A fs k).radius = through A fs k.radius := by
  conv_lhs => rw [← MoveGraphRadiusKey.represent k,route_key]
  rfl

def keys (A : BinaryFamily) (m : Nat) : Space A m where
  carrier := Key m
  act := route A
  nil _ := rfl
  append _ _ _ := List.foldr_append ..
  live k p := k.radius < p
  keep ok fs room := by
    rw [radius]
    exact (MoveReserve.through_gap_iff A fs ok).2
      (Nat.lt_of_le_of_lt (through_mono A fs ok.le) room)
  fix ok a h := MoveGraphRadiusKey.fixed A a _ (Nat.lt_of_lt_of_le ok h)

end LaverWA0.MoveEntryGraph

/-! The shared key and path are part of the assignment. Their
permissions travel with the same route as the invocation budget. -/
namespace LaverWA0.MoveEntryPath

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryPort (routed)
open MoveGraphRadiusKey (Key route)

variable {m : Nat}

theorem keySquare (A : BinaryFamily) (fs : List Nat) (ts : List Term) (k : Key m) :
    ∃ j, route A (routed A m fs ts) (route A fs k) = route A fs j := by
  induction ts with
  | nil => exact ⟨k,rfl⟩
  | cons t ts ih =>
    obtain ⟨j,h⟩ := ih
    refine ⟨MoveGraphRadiusKey.transport A (t.eval (A m)) j,?_⟩
    change MoveGraphRadiusKey.transport A
      ((LaverWA0.MoveGuardedInherited.Resume.routed A m fs t).eval (A m))
      (route A (routed A m fs ts) (route A fs k)) = _
    rw [h]
    simp only [LaverWA0.MoveGuardedInherited.Resume.routed,MoveStoredBody.keyName_eval]
    exact MoveGraphRadiusKey.route_square ..

end LaverWA0.MoveEntryPath

namespace LaverWA0.MoveEntryTwiceTrace

open MovePullFunding (Base)

variable {m V : Nat} {w b : Base m V} {i : Fin (V+1)}

/-- A saved entry has a strict budget edge and accepts arguments at
every lower row. -/
structure Entry (w b : Base m V) (i : Fin (V+1)) : Prop where
  edge : b.budget < w.coords i
  low : ∀ j, j < i → w.coords j = b.coords j

theorem Entry.drop (e : Entry w b i) : b.budget < w.budget :=
  e.edge.trans_le ((w.rows i).trans w.bounded)

end LaverWA0.MoveEntryTwiceTrace
