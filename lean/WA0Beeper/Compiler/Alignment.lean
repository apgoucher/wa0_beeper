import Mathlib.Order.MinMax
import Mathlib.Tactic.ByContra
import WA0Beeper.Compiler.Routing

/-!
# Funding finite actions and aligning two routes

For each bound on term depth, a stage dominates the possible actions
on the current head. Stability of finite actions then gives a bound
for each finite profile before the table is chosen. The alignment
lemma spends one additional action per unequal row, preserving the
agreement on all lower rows already matched.
-/
namespace LaverWA0.MoveInheritedReserve

open WA0Beeper.FiniteTable (BinaryFamily act act_mono)
open WA0Beeper.LDTerm (level)

private def terms : Nat → List Term
  | 0 => [.gen]
  | n+1 => .gen :: (terms n).flatMap (fun a => (terms n).map (.app a))

private theorem term_mem (t : Term) (n : Nat) : t ∈ terms n ↔ t.depth ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> simp [terms,WA0Beeper.LDTerm.depth]
  | succ n ih =>
    cases t with
    | gen => simp [terms,WA0Beeper.LDTerm.depth]
    | app l r => simp [terms,WA0Beeper.LDTerm.depth,List.mem_flatMap,List.mem_map,ih]

private def maxOn (xs : List Term) (f : Term → Nat) := xs.foldr (fun t => max (f t)) 0

private theorem le_maxOn {xs : List Term} {t : Term} (h : t ∈ xs) (f : Term → Nat) :
    f t ≤ maxOn xs f := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_max_left ..
    · exact (ih tail).trans (Nat.le_max_right ..)

private theorem maxOn_le {xs : List Term} {k} {f : Term → Nat} (h : ∀ t ∈ xs, f t ≤ k) :
    maxOn xs f ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact max_le (h a List.mem_cons_self) (ih (fun t mem => h t (List.mem_cons_of_mem _ mem)))

/-- One coordinate beyond the current boundary and every action on it that
the source instruction may select. All the tests are in the current table. -/
def stage (A : BinaryFamily) (m D x : Nat) : Nat :=
  max (x+1) (maxOn (terms D) (fun t => act A m (t.eval (A m)) x + 1))

theorem stage_lt (A : BinaryFamily) (m D x : Nat) : x < stage A m D x := Nat.le_max_left ..

theorem acted {A : BinaryFamily} {m D x y : Nat} (t : Term) (depth : t.depth ≤ D) (under : x ≤ y) :
    act A m (t.eval (A m)) x < stage A m D y :=
  Nat.lt_of_le_of_lt (act_mono A m _ under)
    ((le_maxOn ((term_mem t D).mpr depth) (fun k => act A m (k.eval (A m)) y + 1)).trans (Nat.le_max_right ..))

def iterate (s : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => s (iterate s x n)

theorem grows {s : Nat → Nat} (up : ∀ x, x < s x) {x d : Nat} : x ≤ iterate s x d := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (up _).le

/-- During a split the caller is transported once, the graph composition
uses two successive actions, a grade-d body can allocate d times and
transport d times, and dispatch applies the receiver action once. -/
structure Boundaries where
  input : Nat
  graph : Nat
  saved : Nat
  active : Nat

def boundaries (s : Nat → Nat) (d index : Nat) : Boundaries :=
  let input := s index
  let graph := s (s input)
  let saved := iterate s (graph+d) d
  ⟨input,graph,saved,s saved⟩

def required (s : Nat → Nat) (d index : Nat) := (boundaries s d index).active + 1

/-- An explicit pre-table numerical bound when a period modulus is given.
Its lower bound x+1 also accounts for a physical allocation. -/
def staticStage (w : Nat → Nat) (D x : Nat) :=
  max (x+1) (level w (max D (2^x)+1))

private theorem static_lt (w : Nat → Nat) (D x : Nat) : x < staticStage w D x := Nat.le_max_left ..

section Uniform

variable {A : BinaryFamily} {w : Nat → Nat}
  (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p)
include period

private theorem stage_dom {m D x y : Nat} (under : x ≤ y) (ok : staticStage w D y ≤ m) :
    stage A m D x ≤ staticStage w D y := by
  apply max_le (Nat.succ_le_succ under |>.trans (Nat.le_max_left ..))
  apply maxOn_le
  intro t ht
  obtain ⟨lo,exactAt⟩ := stableActionsAt A w period D y t ((term_mem ..).mp ht) x under
  rw [exactAt m ((Nat.le_max_right ..).trans ok)]
  exact lo.trans_le (Nat.le_max_right ..)

private theorem iter_dom {m D x y count : Nat} (under : x ≤ y)
    (ok : iterate (staticStage w D) y count ≤ m) :
    iterate (stage A m D) x count ≤ iterate (staticStage w D) y count := by
  induction count with
  | zero => exact under
  | succ c ih =>
    have enough : iterate (staticStage w D) y c ≤ m := (static_lt w D _).le.trans ok
    exact stage_dom period (ih enough) ok

/-- Both numerical tests can be performed before m and all assignments
are selected. The evaluator's own finite calculation can only be smaller. -/
theorem required_bounded {m D d index : Nat} (enough : required (staticStage w D) d index ≤ m) :
    required (stage A m D) d index ≤ required (staticStage w D) d index := by
  let S := staticStage w D
  let T := stage A m D
  let P := boundaries S d index
  have savedBound : P.graph + d ≤ P.saved := grows (static_lt w D)
  have upper : P.saved < P.active := static_lt w D _
  have mid : S P.input < P.graph := static_lt w D _
  have earlier : P.input < S P.input := static_lt w D _
  change P.active + 1 ≤ m at enough
  have first : T index ≤ P.input := stage_dom period le_rfl (show P.input ≤ m by omega)
  have second : T (T index) ≤ S P.input := stage_dom period first (show S P.input ≤ m by omega)
  have graph : T (T (T index)) ≤ P.graph := stage_dom period second (show P.graph ≤ m by omega)
  have saved : (boundaries T d index).saved ≤ P.saved := iter_dom period (Nat.add_le_add_right graph d) (show P.saved ≤ m by omega)
  exact Nat.succ_le_succ (stage_dom period saved (show P.active ≤ m by omega))

end Uniform

/-- Reserve for a scoped body described by an arbitrary numerical requirement
at the destination. The destination input bound covers every intermediate
path node as well as every transported input. -/
def splitNeed (s next : Nat → Nat) (J N : Nat) : Nat :=
  let after := iterate s J N
  let b := max after (next after) + 1
  iterate s b N + 1

/-- Finite reserve requests. A split counts its own edges and retains its
whole child's profile. Alternatives are decided after allocating the reserve. -/
inductive Profile where
  | body (depth grade : Nat)
  | graph (depth grade : Nat)
  | either (left right : Profile)
  | split (edges : Nat) (child : Profile)

def Profile.need (s : Nat → Nat → Nat) : Profile → Nat → Nat
  | .body D d, J => iterate (s D) (J+d) d
  | .graph D d, J => required (s D) d J
  | .either l r, J => max (l.need s J) (r.need s J)
  | .split N c, J => splitNeed (s (2^J)) (c.need s) J N

private theorem stage_dom₂ {A : BinaryFamily} {w : Nat → Nat}
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p) {m D E x y : Nat}
    (depth : D ≤ E) (under : x ≤ y) (ok : staticStage w E y ≤ m) :
    stage A m D x ≤ staticStage w E y := by
  apply max_le (Nat.succ_le_succ under |>.trans (Nat.le_max_left ..))
  apply maxOn_le
  intro t ht
  obtain ⟨lo,exactAt⟩ := stableActionsAt A w period E y t (((term_mem ..).mp ht).trans depth) x under
  rw [exactAt m ((Nat.le_max_right ..).trans ok)]
  exact lo.trans_le (Nat.le_max_right ..)

private theorem iter_dom₂ {A : BinaryFamily} {w : Nat → Nat}
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p) {m D E x y count : Nat}
    (depth : D ≤ E) (under : x ≤ y) (ok : iterate (staticStage w E) y count ≤ m) :
    iterate (stage A m D) x count ≤ iterate (staticStage w E) y count := by
  induction count with
  | zero => exact under
  | succ c ih =>
    have enough : iterate (staticStage w E) y c ≤ m := (static_lt w E _).le.trans ok
    exact stage_dom₂ period depth (ih enough) ok

private theorem stage_mono (A : BinaryFamily) (m D : Nat) : Monotone (stage A m D) := by
  intro x y le
  apply max_le ((Nat.succ_le_succ le).trans (Nat.le_max_left ..))
  apply maxOn_le
  intro t ht
  exact acted t ((term_mem ..).mp ht) le

theorem iter_mono {s : Nat → Nat} (mono : Monotone s) (count : Nat) :
    Monotone (fun x => iterate s x count) := by
  induction count with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => mono (ih h)

theorem stage_mono₂ (A : BinaryFamily) (m : Nat) {D E x y : Nat} (rank : D ≤ E)
    (le : x ≤ y) : stage A m D x ≤ stage A m E y := by
  apply max_le ((Nat.succ_le_succ le).trans (Nat.le_max_left ..))
  apply maxOn_le
  intro t ht
  exact acted t (((term_mem ..).mp ht).trans rank) le

private theorem iter_mono₂ (A : BinaryFamily) (m count : Nat) {D E x y : Nat}
    (rank : D ≤ E) (le : x ≤ y) :
    iterate (stage A m D) x count ≤ iterate (stage A m E) y count := by
  induction count with
  | zero => exact le
  | succ k ih => exact stage_mono₂ A m rank ih

/-- A split inherits monotonicity from its arbitrary child cost. -/
theorem splitNeed_mono (A : BinaryFamily) (m n : Nat) {f : Nat → Nat} (h : Monotone f) :
    Monotone (fun J => splitNeed (stage A m (2^J)) f J n) := by
  intro J K le
  have powers : 2^J ≤ 2^K := Nat.pow_le_pow_right (by decide) le
  have post := iter_mono₂ A m n powers le
  exact Nat.succ_le_succ (iter_mono₂ A m n powers (Nat.succ_le_succ (max_le_max post (h post))))

/-- The resumed body may select its actual smaller input ceiling. -/
theorem Profile.need_mono (A : BinaryFamily) (m : Nat) (tree : Profile) :
    Monotone (tree.need (stage A m)) := by
  induction tree with
  | body D d => exact fun _ _ le => iter_mono (stage_mono ..) d (Nat.add_le_add_right le d)
  | graph D d =>
    intro J K le
    have mono := stage_mono A m D
    exact Nat.succ_le_succ (mono (iter_mono mono d (Nat.add_le_add_right (mono (mono (mono le))) d)))
  | either l r il ir => exact fun _ _ le => max_le_max (il le) (ir le)
  | split N c ih => exact splitNeed_mono A m N ih

/-- Splitting can fund an arbitrary child cost satisfying the same
period bound, including the cost of a dynamically installed cut. -/
theorem splitNeed_bounded {A : BinaryFamily} {w : Nat → Nat}
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p)
    {m J K : Nat} (N : Nat) {f g : Nat → Nat}
    (ih : ∀ {u v}, u ≤ v → g v ≤ m → f u ≤ g v) (le : J ≤ K)
    (room : splitNeed (staticStage w (2^K)) g K N ≤ m) :
    splitNeed (stage A m (2^J)) f J N ≤ splitNeed (staticStage w (2^K)) g K N := by
  let s := staticStage w (2^K)
  let t := stage A m (2^J)
  let past := iterate s K N
  let next := g past
  let b := max past next + 1
  have space : b ≤ iterate s b N := grows (static_lt w _)
  change iterate s b N + 1 ≤ m at room
  have lo : past < b := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have hi : next < b := Nat.lt_succ_of_le (Nat.le_max_right ..)
  have D : 2^J ≤ 2^K := Nat.pow_le_pow_right (by decide) le
  have transport : iterate t J N ≤ past := iter_dom₂ period D le (show past ≤ m by omega)
  have child := ih transport (show next ≤ m by omega)
  exact Nat.succ_le_succ (iter_dom₂ period D (Nat.succ_le_succ (max_le_max transport child))
    (show iterate s b N ≤ m by omega))

/-- Read this bound outside the table. It dominates the evaluator's requirement
even when successive splits calculate different concrete child indices. -/
theorem Profile.need_bounded {A : BinaryFamily} {w : Nat → Nat}
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p) (tree : Profile)
    {m J K : Nat} (le : J ≤ K) (room : tree.need (staticStage w) K ≤ m) :
    tree.need (stage A m) J ≤ tree.need (staticStage w) K := by
  induction tree generalizing J K with
  | body D d => exact iter_dom period (Nat.add_le_add_right le d) room
  | graph D d =>
    apply Nat.le_trans _ (required_bounded period room)
    let s := stage A m D
    have mono := stage_mono A m D
    have graph : s (s (s J)) ≤ s (s (s K)) := mono (mono (mono le))
    exact Nat.succ_le_succ (mono (iter_mono mono d (Nat.add_le_add_right graph d)))
  | either l r il ir =>
    change max (l.need (staticStage w) K) (r.need (staticStage w) K) ≤ m at room
    exact max_le_max (il le ((Nat.le_max_left ..).trans room)) (ir le ((Nat.le_max_right ..).trans room))
  | split N c ih => exact splitNeed_bounded period N (fun le room => ih le room) le room

end LaverWA0.MoveInheritedReserve

namespace LaverWA0.MoveExactCutoffAction

open WA0Beeper (FiniteTable)
open WA0Beeper.FiniteTable

/-- In the table of degree z+1, the row ending the length-2^p block
below the midpoint starts with the successive integers up to that midpoint. -/
private theorem rowPrefix (A : BinaryFamily) {p z : Nat} (lt : p < z)
    (k : Nat) (positive : 0 < k) (upto : k ≤ 2^p) :
    (A (z+1)).mul (2^z-2^p) k = 2^z-2^p+k := by
  let a := 2^z-2^p
  have hp := Nat.two_pow_pos p
  have hzp := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have total : a+2^p = 2^z := Nat.sub_add_cancel hzp.le
  have divisor : 2^p ∣ a := Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) (Nat.dvd_refl _)
  have room : 2^z < 2^(z+1) := Nat.pow_lt_pow_succ (by decide)
  change (A (z+1)).mul a k = a+k
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      rw [(A (z+1)).mul_one,Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨q,hq⟩ := (A z).exists_firstZero (a+k)
      have small := period_bound (A z) (x := a+k) (by omega) hq
      obtain ⟨s,_,qs⟩ := period_is_power_two A z (a+k) q hq
      have slt : s < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^s < 2^p)
      obtain ⟨q',hq'⟩ := (A (z+1)).exists_firstZero (a+k)
      have dd : q' ∣ a := by
        rcases period_stays_or_doubles (A (z+1)) (A z) hq' hq with eq | eq
        · rw [eq,qs]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 slt.le) divisor
        · rw [eq,qs, Nat.mul_comm, ←Nat.pow_succ]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 slt) divisor
      obtain ⟨j,aj⟩ := dd
      have aligned := (A (z+1)).periodic_multiple hq'.2.1 j 1
      rw [← aj] at aligned
      rw [(A (z+1)).row_recurrence,ih (by omega) (by omega),aligned,(A (z+1)).mul_one,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- The literal actor 2^z-2^p sends p to exactly z at any degree m ≥ z. -/
theorem exactHit (A : BinaryFamily) {p z m : Nat} (lt : p < z) (cap : z ≤ m) :
    let a := 2^z-2^p
    signature m a = p ∧ act A m a p = z := by
  intro a
  have pw := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have entry : (A (z+1)).mul a (2^p) = 2^z :=
    (rowPrefix A lt _ (Nat.two_pow_pos p) le_rfl).trans (Nat.sub_add_cancel pw.le)
  have proj := (A (z+1)).projection (A z) (Nat.pow_dvd_pow 2 (Nat.le_succ z)) a (2^p)
  rw [entry,Nat.mod_self] at proj
  have lo := (le_act_iff A m a p z cap).mpr proj.symm
  have image : act A m a p = z := by
    by_cases eq : z = m
    · exact Nat.le_antisymm ((act_le A m a p).trans_eq eq.symm) lo
    · by_contra! bad
      have hi := (le_act_iff A m a p (z+1) (by omega)).mp (by omega)
      rw [entry] at hi
      exact (Nat.ne_of_gt (Nat.two_pow_pos z)) hi
  refine ⟨?_,image⟩
  have lower := (le_signature m a p (lt.le.trans cap)).mpr
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) (Nat.dvd_refl _)))
  by_contra! bad
  have fixed := fixes_below_signature A m a p (by omega)
  omega

end LaverWA0.MoveExactCutoffAction

/-! Align two routed environments on finitely many ordered reference rows.
Each unequal pair costs one action on the side with the smaller image.
Coordinates already matched, including the raw-data boundary, stay fixed. -/
namespace LaverWA0.MovePullRowAlignment

open WA0Beeper.FiniteTable
open ScopeSupportFibres (Position move)
open MoveInheritedReserve (stage iterate stage_lt)
open MoveReserve (through)

variable {A : BinaryFamily} {m : Nat}

def advance (A : BinaryFamily) (m J : Nat) := stage A m (2^J) J

abbrev ceiling (A : BinaryFamily) (m J n : Nat) := iterate (advance A m) J n

abbrev post (A : BinaryFamily) (ts : List Term) (x : Position m) : Position m :=
  through A (ts.map (·.eval (A m))) x

theorem exactTerm {p z : Position m} (lt : p < z) :
    ∃ t : Term, t.depth < 2^z.val ∧ signature m (t.eval (A m)) = p.val ∧ move A m (t.eval (A m)) p = z ∧
      ∀ x : Position m, x < p → move A m (t.eval (A m)) x = x := by
  let a := 2^z.val - 2^p.val
  have powers := Nat.pow_lt_pow_right (by decide : 1 < 2) (show p.val < z.val from lt)
  have pos := Nat.two_pow_pos p.val
  have sm : a < 2^z.val := by dsimp [a]; omega
  obtain ⟨term,depth,eq⟩ := positiveKey (a := a) (by dsimp [a]; omega)
  have cap : z.val ≤ m := Nat.le_of_lt_succ z.isLt
  have key : term.eval (A m) = a := (eq A m).trans (Nat.mod_eq_of_lt
    (sm.trans_le (Nat.pow_le_pow_right (by decide) cap)))
  obtain ⟨critical,hit⟩ := MoveExactCutoffAction.exactHit A (p := p.val) (z := z.val) lt cap
  refine ⟨term,depth.trans sm,key ▸ critical,Fin.ext (key ▸ hit),?_⟩
  intro x hx
  exact Fin.ext (fixes_below_signature A m _ x.val (by rw [key,critical]; exact hx))

/-- The initial actions are already reflected in the input row images.
The extra terms on each side fix the common raw boundary and everything
below it. Their action on any incoming position up to J has one majorant. -/
structure Aligned (A : BinaryFamily) {m : Nat} (F G : List Nat) (row : Nat → Position m)
    (boundary : Position m) (J n : Nat) where
  left : List Term
  right : List Term
  count : left.length + right.length ≤ n
  leftDepth : ∀ t ∈ left, t.depth ≤ 2^(ceiling A m J n)
  rightDepth : ∀ t ∈ right, t.depth ≤ 2^(ceiling A m J n)
  leftBound : ∀ x : Position m, x.val ≤ J → (post A left x).val ≤ ceiling A m J n
  rightBound : ∀ x : Position m, x.val ≤ J → (post A right x).val ≤ ceiling A m J n
  leftFixed : ∀ x ≤ boundary, post A left x = x
  rightFixed : ∀ x ≤ boundary, post A right x = x
  agree : ∀ i ≤ n, post A left (through A F (row i)) = post A right (through A G (row i))

/-- A reserve coordinate may be higher than all the data coordinates used
to select the correcting words. Reuse the term depth and word length of
the same emitted code to bound its action there. -/
theorem wordBound (A : BinaryFamily) {m D n b : Nat} (ts : List Term) (len : ts.length ≤ n)
    (depth : ∀ t ∈ ts, t.depth ≤ D) (x : Position m) (hx : x.val ≤ b) :
    (post A ts x).val ≤ iterate (stage A m D) b n := by
  induction n generalizing ts with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst ts; exact hx
  | succ n ih =>
    cases ts with
    | nil => exact hx.trans (MoveInheritedReserve.grows (stage_lt A m D))
    | cons t ts =>
      exact (MoveInheritedReserve.acted t (depth _ (.head _))
        (ih ts (by simpa using len) (fun u h => depth _ (.tail _ h)))).le

private def Aligned.swap {F G : List Nat} {row : Nat → Position m} {boundary : Position m} {J n : Nat} (r : Aligned A F G row boundary J n) :
    Aligned A G F row boundary J n :=
  ⟨r.right,r.left,Nat.add_comm .. ▸ r.count,r.rightDepth,r.leftDepth,r.rightBound,r.leftBound,
    r.rightFixed,r.leftFixed,fun i hi => (r.agree i hi).symm⟩

private abbrev full (ts : List Term) (fs : List Nat) := ts.map (·.eval (A m)) ++ fs

private theorem full_at (A : BinaryFamily) {m} (ts : List Term) (fs : List Nat) (x : Position m) :
    through A (full (m := m) (A := A) ts fs) x = post A ts (through A fs x) :=
  List.foldr_append ..

/-- Raise the smaller next image. Any previous equal image lies strictly
below it. Equal source coordinates would already agree on the next row. -/
private noncomputable def raiseLeft {F G : List Nat} {row : Nat → Position m} {boundary : Position m} {J n : Nat}
    (r : Aligned A F G row boundary J n) (order : Monotone row)
    (zero : through A F (row 0) = boundary)
    (within : (through A G (row (n+1))).val ≤ J)
    (lt : post A r.left (through A F (row (n+1))) < post A r.right (through A G (row (n+1)))) :
    Aligned A F G row boundary J (n+1) := by
  let p := post A r.left (through A F (row (n+1)))
  let z := post A r.right (through A G (row (n+1)))
  have upper : z.val ≤ ceiling A m J n := r.rightBound _ within
  have higher : ceiling A m J n ≤ ceiling A m J (n+1) := (stage_lt A m _ _).le
  have prior (i : Nat) (hi : i ≤ n) : post A r.left (through A F (row i)) < p := by
    have irow := order (Nat.le_succ_of_le hi)
    have strict : row i < row (n+1) := lt_of_le_of_ne irow (by
      intro eq
      exact lt.ne (eq ▸ r.agree i hi))
    unfold p
    rw [← full_at, ← full_at]
    apply (MoveReserve.through_gap_iff A _ strict).2
    rw [full_at]
    have le := MoveReserve.through_mono A (full (m := m) (A := A) r.left F) irow
    rw [full_at,full_at] at le
    exact Nat.lt_of_le_of_lt le ((show p.val < z.val from lt).trans_le (Nat.le_of_lt_succ z.isLt))
  have boundLt : boundary < p := by
    have old := prior 0 (Nat.zero_le n)
    rwa [zero,r.leftFixed boundary le_rfl] at old
  let t := (exactTerm (A := A) lt).choose
  obtain ⟨depth,_,hit,fixes⟩ := (exactTerm (A := A) lt).choose_spec
  have keyDepth : t.depth ≤ 2^(ceiling A m J n) := depth.le.trans (Nat.pow_le_pow_right (by decide) upper)
  refine ⟨t::r.left,r.right,by simpa [Nat.succ_add] using Nat.succ_le_succ r.count,?_,?_,?_,?_,?_,
    r.rightFixed,?_⟩
  · intro s h
    rcases List.mem_cons.mp h with rfl | hs
    · exact keyDepth.trans (Nat.pow_le_pow_right (by decide) higher)
    · exact (r.leftDepth s hs).trans (Nat.pow_le_pow_right (by decide) higher)
  · intro s h; exact (r.rightDepth s h).trans (Nat.pow_le_pow_right (by decide) higher)
  · intro x hx
    exact (MoveInheritedReserve.acted t keyDepth (r.leftBound x hx)).le
  · intro x hx; exact (r.rightBound x hx).trans higher
  · intro x hx
    change move A m (t.eval (A m)) (post A r.left x) = x
    rw [r.leftFixed x hx]; exact fixes x (hx.trans_lt boundLt)
  · intro i hi
    change move A m (t.eval (A m)) (post A r.left (through A F (row i))) = _
    rcases Nat.eq_or_lt_of_le hi with rfl | before
    · exact hit
    · rw [fixes _ (prior i (Nat.le_of_lt_succ before)),r.agree i (Nat.le_of_lt_succ before)]

/-- Two initial routes agree at row zero. Synchronise the remaining n rows.
Both words, their total length, and the coordinate bound are independent
of the number and contents of the live heap slots. -/
noncomputable def align (A : BinaryFamily) {m} (F G : List Nat) (row : Nat → Position m)
    (order : Monotone row) (raw : through A F (row 0) = through A G (row 0)) (J n : Nat)
    (within : ∀ i ≤ n, (through A F (row i)).val ≤ J ∧ (through A G (row i)).val ≤ J) :
    Aligned A F G row (through A F (row 0)) J n := by
  induction n with
  | zero =>
    refine ⟨[],[],le_rfl,by simp,by simp,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; exact raw
  | succ n ih =>
    let r := ih (fun i hi => within i (Nat.le_succ_of_le hi))
    let x := post A r.left (through A F (row (n+1)))
    let y := post A r.right (through A G (row (n+1)))
    by_cases left : x < y
    · exact raiseLeft r order rfl (within _ le_rfl).2 left
    by_cases right : y < x
    · exact (raiseLeft r.swap order raw.symm (within _ le_rfl).1 right).swap
    have eq : x = y := le_antisymm (le_of_not_gt right) (le_of_not_gt left)
    have higher : ceiling A m J n ≤ ceiling A m J (n+1) := (stage_lt A m _ _).le
    refine ⟨r.left,r.right,r.count.trans (Nat.le_succ n),
      fun s h => (r.leftDepth s h).trans (Nat.pow_le_pow_right (by decide) higher),
      fun s h => (r.rightDepth s h).trans (Nat.pow_le_pow_right (by decide) higher),
      fun a h => (r.leftBound a h).trans higher,fun a h => (r.rightBound a h).trans higher,
      r.leftFixed,r.rightFixed,?_⟩
    intro i hi; rcases Nat.eq_or_lt_of_le hi with rfl | prior
    · exact eq
    · exact r.agree i (Nat.le_of_lt_succ prior)

/-- Repeat the last coordinate beyond the finite range of reference ranks. -/
def coord {n : Nat} (row : Fin (n+1) → Position m) (i : Nat) : Position m :=
  row ⟨min i n, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

@[simp] theorem coord_at {n : Nat} (row : Fin (n+1) → Position m) (i : Fin (n+1)) :
    coord row i = row i := congrArg row (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)))

noncomputable def alignFin (A : BinaryFamily) {m n} (F G : List Nat) (row : Fin (n+1) → Position m)
    (order : Monotone row) (raw : through A F (row 0) = through A G (row 0)) (J : Nat)
    (within : ∀ i, (through A F (row i)).val ≤ J ∧ (through A G (row i)).val ≤ J) :
    Aligned A F G (coord row) (through A F (row 0)) J n :=
  align A F G (coord row) (fun _ _ le => order (min_le_min_right n le))
    (by simpa [coord] using raw) J n (fun _ _ => within _)

/-- Before correcting higher reference rows, the retained route sends the
cutoff to or above the raw boundary. The proof route fixes each possible
witness coordinate. Both words have at most one executable term. -/
structure Initial (A : BinaryFamily) (p z : Position m) where
  left : List Term
  right : List Term
  leftLength : left.length ≤ 1
  rightLength : right.length ≤ 1
  leftDepth : ∀ t ∈ left, t.depth ≤ 2^z.val
  rightDepth : ∀ t ∈ right, t.depth ≤ 2^z.val
  raw : post A left z = post A right z
  cutoff : p < z → post A left p = z
  idle : z ≤ p → left = [] ∧ right = []
  witness : ∀ x < z, post A right x = x
  leftParam : ∀ x < p, post A left x = x
  rightParam : ∀ x < p, post A right x = x

noncomputable def initial (A : BinaryFamily) {m} (p z : Position m) : Initial A p z := by
  by_cases below : p < z
  · let t := (exactTerm (A := A) below).choose
    obtain ⟨depth,critical,hit,fixed⟩ := (exactTerm (A := A) below).choose_spec
    let f := t.eval (A m)
    let g := (A m).mul f f
    have sg : signature m g = z.val := by
      rw [signature_mul,critical]
      exact congrArg Fin.val hit
    have gfix (x : Position m) (hx : x < z) : move A m g x = x :=
      Fin.ext (fixes_below_signature A m _ x.val (sg ▸ hx))
    refine ⟨[t],[.app t t],le_rfl,le_rfl,?_,?_,?_,fun _ => hit,fun le => (below.not_ge le).elim,
      gfix,fixed,fun x hx => gfix x (hx.trans below)⟩
    · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact depth.le
    · intro s hs; obtain rfl := List.mem_singleton.mp hs
      simpa [WA0Beeper.LDTerm.depth] using Nat.succ_le_of_lt depth
    · change move A m f z = move A m g z
      have same := (MoveReserve.square A [f] f p).symm
      change move A m f (move A m f p) = move A m g (move A m f p) at same
      rwa [hit] at same
  · exact ⟨[],[],by decide,by decide,by simp,by simp,rfl,fun h => (below h).elim,
      fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end LaverWA0.MovePullRowAlignment
