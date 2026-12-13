import WA0Beeper.Compiler.Alignment

/-!
# Reserves for witnesses and cuts

Pulling a witness aligns two routes through all the rows the child
uses. At a cut, the parent must fund the body of the saved continuation
and the body that runs first. The latter sees a strictly higher coordinate
at the continuation rank. Both receive strictly smaller budgets.
-/

namespace LaverWA0.MovePullPayment

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveInheritedReserve (Profile stage iterate)
open MovePullRowAlignment (advance ceiling post)

def widen : Nat → Profile → Profile
  | 0, P => P
  | k+1, P => .split 1 (widen k P)

def profile (n : Nat) (child : Profile) := widen (n+2) (.split (n+1) child)

theorem project (A : BinaryFamily) (m : Nat) (P : Profile) (x k : Nat) :
    P.need (stage A m) (ceiling A m x k) ≤ (widen k P).need (stage A m) x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    have shift (j x : Nat) : ceiling A m x (j+1) = ceiling A m (advance A m x) j := by
      induction j with
      | zero => rfl
      | succ j h => exact congrArg (advance A m) h
    rw [shift]
    apply (ih (advance A m x)).trans
    let S := stage A m (2^x)
    let E := (widen k P).need (stage A m) (S x)
    change E ≤ S (max (S x) E + 1) + 1
    exact (Nat.le_max_right ..).trans ((Nat.le_succ _).trans
      ((MoveInheritedReserve.stage_lt A m _ _).le.trans (Nat.le_succ _)))

private theorem word {A : BinaryFamily} {m D N : Nat} (x : Position m) (ts : List Term)
    (len : ts.length ≤ N) (bound : ∀ t ∈ ts, t.depth ≤ D) :
    (post A ts x).val ≤ iterate (stage A m D) x.val N := by
  induction N generalizing ts with
  | zero =>
    have h : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst ts; exact le_rfl
  | succ n ih =>
    cases ts with
    | nil => exact MoveInheritedReserve.grows (MoveInheritedReserve.stage_lt A m D)
    | cons t ts => exact (MoveInheritedReserve.acted t (bound _ List.mem_cons_self)
        (ih ts (Nat.le_of_succ_le_succ len) (fun u h => bound _ (List.mem_cons_of_mem _ h)))).le

/-- The returned clipping budget pays for either complete route, including
corrections to higher rows. The child has room for its own profile at the
largest protected coordinate of either route. -/
theorem fund (A : BinaryFamily) {m : Nat} (J n : Nat) (child : Profile) (parent : Position m)
    (paid : (profile n child).need (stage A m) J ≤ parent.val) :
    let Z := ceiling A m J (n+2)
    ∃ b : Position m, Z < b.val ∧ child.need (stage A m) Z < b.val ∧
      ∀ ts : List Term, ts.length ≤ n+1 → (∀ t ∈ ts, t.depth ≤ 2^Z) → post A ts b < parent := by
  intro Z
  let S := stage A m (2^Z)
  let hi := iterate S Z (n+1)
  let cap := max hi (child.need (stage A m) hi) + 1
  have fit : iterate S cap (n+1) + 1 ≤ parent.val := (project A m (.split (n+1) child) J (n+2)).trans paid
  have below : cap < parent.val := (MoveInheritedReserve.grows (MoveInheritedReserve.stage_lt A m (2^Z))).trans_lt
    (Nat.lt_of_succ_le fit)
  let b : Position m := ⟨cap,below.trans parent.isLt⟩
  have initial : Z ≤ hi := MoveInheritedReserve.grows (MoveInheritedReserve.stage_lt A m _)
  exact ⟨b,initial.trans_lt (Nat.lt_succ_of_le (Nat.le_max_left ..)),
    (child.need_mono A m initial).trans_lt (Nat.lt_succ_of_le (Nat.le_max_right ..)),
    fun ts len depths => (word b ts len depths).trans_lt (Nat.lt_of_succ_le fit)⟩

end LaverWA0.MovePullPayment

namespace LaverWA0.MoveFundedPull

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)

open MoveInheritedReserve (Profile stage)
open MovePullRowAlignment (advance ceiling post)
open MoveAccessTrace (State Valid)
open MoveReserve (through)

variable {A : BinaryFamily} {m R : Nat} {s : State m (R+1)}

/-- A pair of implementable words chosen from the inherited frame. Their
shared clipping budget already pays for the child's demand. -/
structure Layout (A : BinaryFamily) {m R : Nat} (s : State m (R+1))
    (p J : Position m) (n : Nat) (child : Profile) where
  left : List Term
  right : List Term
  bound : Position m
  oldBudget : post A left bound < s.world.budget
  proofBudget : post A right bound < s.world.budget
  above : J < bound
  landed : max (post A left J) (post A right J) < bound
  reserve : ∀ z : Position m, z ≤ J →
    child.need (stage A m) (max (post A left z).val (post A right z).val) ≤ (post A left bound).val
  rows : ∀ i : Fin (R+1), i.val ≤ n → s.world.coord i ≤ J →
    post A right (s.world.coord i) = post A left (s.world.coord i)
  below : ∀ x : Position m, x < s.world.coord 0 → post A right x = x
  cutoff : s.world.coord 0 ≤ post A left p
  hits : p < s.world.coord 0 → post A left p = s.world.coord 0
  anchored : ∀ x : Position m, x < p → post A right x = post A left x

theorem monotoneRoute (fs : List Nat) (x : Position m) : x ≤ through A fs x := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih.trans (WA0Beeper.FiniteTable.le_act A m f _ (Nat.le_of_lt_succ
      (through A fs x).isLt))

theorem ceiling_shift (J n : Nat) :
    ceiling A m (advance A m J) n = ceiling A m J (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (advance A m) ih

theorem post_append (l r : List Term) (x : Position m) :
    post A (l++r) x = post A l (post A r x) := by
  simp only [post,List.map_append,through,List.foldr_append]

private def coord (s : State m (R+1)) (J : Position m) (i : Nat) :=
  min (s.world.coord ⟨min i R, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩) J

private theorem atRow (i : Fin (R+1)) (J : Position m) (h : s.world.coord i ≤ J) :
    coord s J i.val = s.world.coord i := by
  simp [coord,min_eq_left (Nat.le_of_lt_succ i.isLt), min_eq_left h]

private theorem buildActive (ok : Valid A s) (p J : Position m) (n : Nat) (child : Profile)
    (row : s.world.coord 0 ≤ J) (lt : p < s.world.coord 0)
    (paid : (MovePullPayment.profile n child).need (stage A m) J.val ≤ s.world.budget.val)
    (L T : List Term) (leftLen : L.length ≤ 1) (rightLen : T.length ≤ 1)
    (leftDepth : ∀ t ∈ L, t.depth ≤ 2^J.val) (rightDepth : ∀ t ∈ T, t.depth ≤ 2^J.val)
    (images : ∀ x : Position m, x ≤ J → (post A L x).val ≤ advance A m J.val ∧
      (post A T x).val ≤ advance A m J.val)
    (hit : post A L p = s.world.coord 0)
    (zero : post A L (s.world.coord 0) = post A T (s.world.coord 0))
    (raw : ∀ x < s.world.coord 0, post A T x = x)
    (params : ∀ x < p, post A L x = x) :
    Nonempty (Layout A s p J n child) := by
  let J₁ := advance A m J.val
  let Z := ceiling A m J.val (n+2)
  let dat := s.world.coord 0
  let β := post A L dat
  have rawAt : coord s J 0 = dat := by simp [coord,dat,min_eq_left row]
  have order : Monotone (coord s J) := fun i j ij =>
    min_le_min_right _ (ok.ordered (min_le_min_right R ij))
  let c := MovePullRowAlignment.align A (L.map (·.eval (A m))) (T.map (·.eval (A m))) (coord s J)
    order (rawAt ▸ zero) J₁ n (fun i _ => images _ (min_le_right ..))
  have upto : ceiling A m J₁ n ≤ Z := by
    rw [show ceiling A m J₁ n = ceiling A m J.val (n+1) from ceiling_shift ..]
    exact (MoveInheritedReserve.stage_lt A m _ _).le
  have Jle : J.val ≤ Z := MoveInheritedReserve.grows (fun i => MoveInheritedReserve.stage_lt A m (2^i) i)
  have belowβ : dat ≤ β := monotoneRoute _ _
  have leftFix (x : Position m) (hx : x ≤ β) : post A c.left x = x :=
    c.leftFixed x (by simpa only [rawAt] using hx)
  have rightFix (x : Position m) (hx : x ≤ β) : post A c.right x = x :=
    c.rightFixed x (by simpa only [rawAt] using hx)
  have leftD : ∀ t ∈ c.left ++ L, t.depth ≤ 2^Z := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact (c.leftDepth t h).trans (Nat.pow_le_pow_right (by decide) upto)
    · exact (leftDepth t h).trans (Nat.pow_le_pow_right (by decide) Jle)
  have rightD : ∀ t ∈ c.right ++ T, t.depth ≤ 2^Z := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact (c.rightDepth t h).trans (Nat.pow_le_pow_right (by decide) upto)
    · exact (rightDepth t h).trans (Nat.pow_le_pow_right (by decide) Jle)
  obtain ⟨b,above,room,funds⟩ := MovePullPayment.fund A J.val n child s.world.budget paid
  have count := c.count
  refine ⟨⟨c.left++L,c.right++T,b,funds _ (by simp only [List.length_append]; omega) leftD,
    funds _ (by simp only [List.length_append]; omega) rightD,Jle.trans_lt above,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [post_append,post_append]
    have h := images J le_rfl
    exact max_lt (((c.leftBound _ h.1).trans upto).trans_lt above)
      (((c.rightBound _ h.2).trans upto).trans_lt above)
  · intro z hz
    rw [post_append,post_append]
    obtain ⟨hL,hT⟩ := images z hz
    apply ((child.need_mono A m (max_le ((c.leftBound _ hL).trans upto)
      ((c.rightBound _ hT).trans upto))).trans room.le).trans
    exact monotoneRoute _ _
  · intro i hi small
    rw [post_append,post_append]
    simpa only [atRow i J small] using (c.agree i.val hi).symm
  · intro x hx
    rw [post_append,raw x hx,rightFix x (hx.le.trans belowβ)]
  · rw [post_append,hit,leftFix dat belowβ]
  · intro _
    rw [post_append,hit,leftFix dat belowβ]
  · intro x hx
    rw [post_append,post_append,params x hx,raw x (hx.trans lt)]
    exact (rightFix x ((hx.trans lt).le.trans belowβ)).trans (leftFix x ((hx.trans lt).le.trans belowβ)).symm

/-- The number of synchronised rows and the child profile precede the
choice of table actions. The witness itself is independent of this choice. -/
noncomputable def layout (ok : Valid A s) (p J : Position m) (n : Nat) (child : Profile)
    (row : s.world.coord 0 ≤ J)
    (paid : (MovePullPayment.profile n child).need (stage A m) J.val ≤ s.world.budget.val) :
    Layout A s p J n child := Classical.choice <| by
  by_cases lt : p < s.world.coord 0
  · let initial := MovePullRowAlignment.initial A p (s.world.coord 0)
    have depth {ts : List Term} (h : ∀ t ∈ ts, t.depth ≤ 2^(s.world.coord 0).val) :
        ∀ t ∈ ts, t.depth ≤ 2^J.val := fun t mem => (h t mem).trans (Nat.pow_le_pow_right (by decide) row)
    have initialBound {ts : List Term} (len : ts.length ≤ 1) (d : ∀ t ∈ ts, t.depth ≤ 2^J.val)
        (x : Position m) (hx : x ≤ J) : (post A ts x).val ≤ advance A m J.val := by
      cases ts with
      | nil => exact (show x.val ≤ J.val from hx).trans (MoveInheritedReserve.stage_lt A m _ _).le
      | cons t ts =>
        obtain rfl : ts = [] := List.length_eq_zero_iff.mp (by simpa using len)
        exact (MoveInheritedReserve.acted t (d t List.mem_cons_self) hx).le
    refine buildActive ok p J n child row lt paid initial.left initial.right
      initial.leftLength initial.rightLength (depth initial.leftDepth) (depth initial.rightDepth)
      (fun x hx => ⟨initialBound initial.leftLength (depth initial.leftDepth) x hx,
        initialBound initial.rightLength (depth initial.rightDepth) x hx⟩)
      (initial.cutoff lt) initial.raw initial.witness initial.leftParam
  · let Z := ceiling A m J.val (n+2)
    have Jle : J.val ≤ Z := MoveInheritedReserve.grows (fun i => MoveInheritedReserve.stage_lt A m (2^i) i)
    obtain ⟨b,above,room,spend⟩ := MovePullPayment.fund A J.val n child s.world.budget paid
    have down := spend [] (Nat.zero_le _) (by simp)
    refine ⟨⟨[],[],b,down,down,Jle.trans_lt above,(max_self J).symm ▸ Jle.trans_lt above,?_,fun _ _ _ => rfl,fun _ _ => rfl,
      le_of_not_gt lt,fun h => (lt h).elim,fun _ _ => rfl⟩⟩
    intro z hz
    change child.need (stage A m) (max z.val z.val) ≤ b.val
    rw [max_self]
    exact ((child.need_mono A m ((show z.val ≤ J.val from hz).trans Jle)).trans room.le)

namespace Layout

variable {p J : Position m} {n : Nat} {child : Profile}

abbrev fs (l : Layout A s p J n child) := l.left.map (·.eval (A m))
abbrev gs (l : Layout A s p J n child) := l.right.map (·.eval (A m))

end Layout

end LaverWA0.MoveFundedPull

namespace LaverWA0.MoveStructuralCutTransport

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveInheritedReserve (Profile stage staticStage)

variable {A : BinaryFamily} {m : Nat}

/-- Each leaf has its ordinary instruction profile. A cut is evaluated
by reserving the right body before computing the left body's cost. -/
inductive Program where
  | block (p : Profile)
  | cut (left right : Program)
  | split (length : Nat) (child : Program)

def Program.need (s : Nat → Nat → Nat) : Program → Nat → Nat
  | .block p, J => p.need s J
  | .split length child, J => MoveInheritedReserve.splitNeed (s (2^J)) (child.need s) J length
  | .cut left right, J =>
    let saved := max J (right.need s J)
    max (saved+2) (left.need s (saved+1)+1)

private theorem dominated {w : Nat → Nat}
    (period : ∀ k p, (A (w k)).FirstZero 1 p → 2^k ≤ p) (prog : Program)
    {J K : Nat} (le : J ≤ K) (inside : prog.need (staticStage w) K ≤ m) :
    prog.need (stage A m) J ≤ prog.need (staticStage w) K := by
  induction prog generalizing J K with
  | block p => exact p.need_bounded period le inside
  | split n child ih => exact MoveInheritedReserve.splitNeed_bounded period n (fun le room => ih le room) le inside
  | cut left right il ir =>
    let C := max K (right.need (staticStage w) K)
    let c := max J (right.need (stage A m) J)
    have room : C+2 ≤ m := (Nat.le_max_left ..).trans inside
    have rhs : right.need (staticStage w) K ≤ C := Nat.le_max_right ..
    have below : c ≤ C := max_le_max le (ir le (rhs.trans (by omega)))
    have lhs : left.need (staticStage w) (C+1)+1 ≤ m := (Nat.le_max_right ..).trans inside
    change max (c+2) (left.need (stage A m) (c+1)+1) ≤ max (C+2) (left.need (staticStage w) (C+1)+1)
    exact max_le_max (Nat.add_le_add_right below 2)
      (Nat.succ_le_succ (il (Nat.succ_le_succ below) (by omega)))

/-- One table threshold covers any finite nesting of these cuts. -/
theorem threshold (A : BinaryFamily) (prog : Program) (J : Nat) :
    ∃ h, ∀ m, (A m).Meets h →
      ∃ B : Position m, B.val < m ∧ prog.need (stage A m) J ≤ B.val := by
  classical
  by_cases unbounded : WA0Beeper.FiniteTable.UnboundedPeriods A
  · let w k := Classical.choose (unbounded k)
    let B := prog.need (staticStage w) J
    refine ⟨B+1,?_⟩
    intro m big
    obtain ⟨p,first⟩ := (A m).exists_firstZero 1
    obtain ⟨e,em,eq⟩ := WA0Beeper.FiniteTable.period_is_power_two A m 1 p first
    have inside : B < m := ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (eq ▸ big p first)).trans em
    exact ⟨⟨B,Nat.lt_succ_of_lt inside⟩,inside,dominated (fun k => Classical.choose_spec (unbounded k)) prog le_rfl inside.le⟩
  · obtain ⟨h,absent⟩ := Classical.not_forall.mp unbounded
    exact ⟨h,fun m hit => (absent ⟨m,hit⟩).elim⟩

end LaverWA0.MoveStructuralCutTransport

namespace LaverWA0.MoveFundedCutRows

open MoveStructuralCutTransport (Program)

/-- The split pays for shifting the working coordinates above the saved budget. -/
def budget (left right : Program) : Program := .cut (.split 1 left) right

end LaverWA0.MoveFundedCutRows
