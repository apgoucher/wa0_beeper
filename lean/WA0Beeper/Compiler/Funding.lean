import WA0Beeper.Compiler.Budget

namespace LaverWA0.MoveFutureWitnessFrame

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveStructuralCutTransport (Program)
/-! A pull can have a cut or another scoped instruction immediately below it.
Compute an ordinary allocation profile dominating the entire structural
program, independently of the table selected at execution. -/
section Cost

open MoveInheritedReserve (Profile stage iterate splitNeed)
open MovePullRowAlignment (advance ceiling)

private abbrev Cost := BinaryFamily → Nat → Nat → Nat
private abbrev Bounded (f : Cost) (n : Nat) := ∀ A m x, f A m x ≤ ceiling A m x n

private theorem up (A : BinaryFamily) (m x : Nat) : x < advance A m x :=
  MoveInheritedReserve.stage_lt ..

private theorem monoAdvance (A : BinaryFamily) (m : Nat) : Monotone (advance A m) :=
  fun _ _ h => LaverWA0.MoveInheritedReserve.stage_mono₂ A m (Nat.pow_le_pow_right (by decide) h) h

private theorem after (A : BinaryFamily) (m x i j : Nat) :
    ceiling A m x (i+j) = ceiling A m (ceiling A m x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (advance A m) ih

private theorem plusBound (A : BinaryFamily) (m x n : Nat) : x+n ≤ ceiling A m x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (up A m _))

private theorem comp {f g : Cost} {i j} (hf : Bounded f i) (hg : Bounded g j) :
    Bounded (fun A m x => g A m (f A m x)) (i+j) := by
  intro A m x
  rw [after]
  exact (hg _ _ _).trans (LaverWA0.MoveInheritedReserve.iter_mono (monoAdvance A m) j (hf _ _ _))

private theorem join {f g : Cost} {i j} (hf : Bounded f i) (hg : Bounded g j) :
    Bounded (fun A m x => max (f A m x) (g A m x)) (max i j) := by
  intro A m x
  have lower {a b : Nat} (h : a ≤ b) : ceiling A m x a ≤ ceiling A m x b := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [after]
    exact MoveInheritedReserve.grows (up A m)
  exact max_le ((hf _ _ _).trans (lower (Nat.le_max_left ..))) ((hg _ _ _).trans (lower (Nat.le_max_right ..)))

private theorem iterateBound {f : Cost} {k} (h : Bounded f k) (n : Nat) :
    Bounded (fun A m x => iterate (f A m) x n) (k*n) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih => exact comp ih h

private theorem constantStage (D : Nat) : Bounded (fun A m => stage A m D) (D+1) := by
  intro A m x
  have c := plusBound A m x D
  have k : D ≤ ceiling A m x D := (Nat.le_add_left D x).trans c
  exact LaverWA0.MoveInheritedReserve.stage_mono₂ A m (k.trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
    ((Nat.le_add_right x D).trans c)

private theorem stageIterations (A : BinaryFamily) (m J x n : Nat) (h : J ≤ x) :
    iterate (stage A m (2^J)) x n ≤ ceiling A m x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have below := (MoveInheritedReserve.grows (up A m) : x ≤ ceiling A m x n)
    exact LaverWA0.MoveInheritedReserve.stage_mono₂ A m (Nat.pow_le_pow_right (by decide) (h.trans below)) ih

private theorem split {f : Cost} {k} (h : Bounded f k) (n : Nat) :
    Bounded (fun A m x => splitNeed (stage A m (2^x)) (f A m) x n) (((n + k) + 1 + n) + 1) := by
  intro A m x
  let a := iterate (stage A m (2^x)) x n
  let b := max a (f A m a) + 1
  have ha : a ≤ ceiling A m x n := stageIterations A m x x n le_rfl
  have room := (LaverWA0.MoveInheritedReserve.iter_mono (monoAdvance A m) k ha)
  have far : max a (f A m a) ≤ ceiling A m x (n+k) := by
    rw [after]
    exact max_le (ha.trans (MoveInheritedReserve.grows (up A m))) ((h _ _ _).trans room)
  have hb : b ≤ ceiling A m x (n+k+1) := Nat.succ_le_of_lt (far.trans_lt (up A m _))
  have xle : x ≤ b := (MoveInheritedReserve.grows (MoveInheritedReserve.stage_lt A m (2^x))
    : x ≤ a).trans ((Nat.le_max_left ..).trans (Nat.le_succ _))
  have hnext := (stageIterations A m x b n xle).trans
    (LaverWA0.MoveInheritedReserve.iter_mono (monoAdvance A m) n hb)
  change iterate (stage A m (2^x)) b n + 1 ≤ advance A m (ceiling A m x (n+k+1+n))
  rw [after A m x (n+k+1) n]
  exact Nat.succ_le_of_lt (hnext.trans_lt (up A m _))

private def profileSteps : Profile → Nat
  | .body D d => d+(D+1)*d
  | .graph D d => (((D+1)+(D+1)+(D+1)+d+(D+1)*d)+(D+1))+1
  | .either l r => max (profileSteps l) (profileSteps r)
  | .split n c => n+profileSteps c+1+n+1

private theorem profileBound (q : Profile) : Bounded (fun A m => q.need (stage A m)) (profileSteps q) := by
  induction q with
  | body D d =>
    exact comp (f := fun _ _ x => x+d) (fun A m x => plusBound A m x d) (iterateBound (constantStage D) d)
  | graph D d =>
    let s := constantStage D
    have g := comp (comp s s) s
    have input := comp g (g := fun _ _ x => x+d) (fun A m x => plusBound A m x d)
    have endAt := comp (comp input (iterateBound s d)) s
    exact comp endAt (g := fun _ _ x => x+1) (fun A m x => plusBound A m x 1)
  | either l r il ir => exact join il ir
  | split n c ih => exact split ih n

private def programSteps : Program → Nat
  | .block q => profileSteps q
  | .split n c => n+programSteps c+1+n+1
  | .cut l r => max (max 0 (programSteps r)+2) (max 0 (programSteps r)+1+programSteps l+1)

private theorem programBound (c : Program) :
    Bounded (fun A m => c.need (stage A m)) (programSteps c) := by
  induction c with
  | block q => exact profileBound q
  | split n c ih => exact split ih n
  | cut l r il ir =>
    have base := join (f := fun _ _ x => x) (i := 0) (fun _ _ _ => le_rfl) ir
    have save := comp base (g := fun _ _ x => x+2) (fun A m x => plusBound A m x 2)
    have start := comp base (g := fun _ _ x => x+1) (fun A m x => plusBound A m x 1)
    have work := comp (comp start il) (g := fun _ _ x => x+1) (fun A m x => plusBound A m x 1)
    exact join save work

/-- One allocation profile covers all cuts and splits in the inline child.
Its definition is computed solely from the compiler's finite program. -/
def profile (child : Program) := MovePullPayment.widen (programSteps child) (.body 0 0)

theorem profile_covers (child : Program) (A : BinaryFamily) (m J : Nat) :
    child.need (stage A m) J ≤ (profile child).need (stage A m) J :=
  (programBound child A m J).trans (LaverWA0.MovePullPayment.project A m (.body 0 0) J (programSteps child))

end Cost

abbrev pullCost (rank : Nat) (child : Program) := MovePullPayment.profile rank (profile child)

end LaverWA0.MoveFutureWitnessFrame

/-! Synchronise a graph action and the receiver's route at every
reference rank. The common raw row bounds the graph outputs on which
the two words must implement the original action. -/
namespace LaverWA0.MoveGraphWordAlignment

open WA0Beeper.FiniteTable (BinaryFamily signature signature_le signature_lt_act fixes_below_signature le_act)
open ScopeSupportFibres (Position move)
open MoveAccessTrace (State Valid)
open MoveInheritedReserve (Profile stage stage_lt)
open MovePullRowAlignment (advance ceiling post wordBound)
open MoveReserve (through rebase)

structure Layout (A : BinaryFamily) {m V : Nat} (s : State m (V+1)) (J : Position m) (g : Nat) where
  fs : List Nat
  gs : List Nat
  bound : Position m
  above : J < bound
  left : through A fs bound < s.world.budget
  right : through A gs bound < s.world.budget
  rows : ∀ i : Fin (V+1), through A fs (s.world.coord i) = through A gs (s.world.coord i)
  images : ∀ x : Position m, move A m g x < s.world.coord 0 →
    through A fs x = through A gs (move A m g x)

/-- A saved pair remembers where the left word applies the actor. Its
remaining corrections and the entire right word fix the raw interval. -/
structure Prepared (A : BinaryFamily) {m V : Nat} (s : State m (V+1)) (J : Position m) (g : Nat)
    extends Layout A s J g where
  corrections : List Nat
  split : fs = corrections ++ [g] ∨ (g = 0 ∧ fs = corrections)
  leftFixed : ∀ x < s.world.coord 0, through A corrections x = x
  rightFixed : ∀ x < s.world.coord 0, through A gs x = x

def profile (V : Nat) : Profile := MovePullPayment.profile V (.body 0 0)

variable {A : BinaryFamily} {m V : Nat} {s : State m (V+1)}

/-- A word fixes an initial interval only if each action fixes it.
Rebasing transports the signature of each action, so the new interval
also includes coordinates outside the range of the transport. -/
private theorem fixedAfter {p : Position m} {fs : List Nat}
    (fixed : ∀ y < p, through A fs y = y) (route : List Nat)
    (x : Position m) (low : x < through A route p) :
    through A (fs.map (rebase A m route)) x = x := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    have tail (y : Position m) (hy : y < p) : through A fs y = y := by
      have step : through A fs y ≤ through A (a::fs) y :=
        le_act A m a _ (Nat.le_of_lt_succ (through A fs y).isLt)
      exact le_antisymm (step.trans_eq (fixed y hy)) (LaverWA0.MoveFundedPull.monotoneRoute _ _)
    let c : Position m := ⟨signature m a,Nat.lt_succ_of_le (signature_le ..)⟩
    have above : p ≤ c := by
      by_contra! lt
      have eq : move A m a (through A fs c) = c := fixed c lt
      rw [tail c lt] at eq
      have strict := signature_lt_act A m a (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ p.isLt))
      exact strict.ne (congrArg Fin.val eq).symm
    change move A m (rebase A m route a) (through A (fs.map (rebase A m route)) x) = x
    rw [ih tail]
    apply Fin.ext
    apply fixes_below_signature
    rw [MoveDecodedReserve.signatureAfter route a c rfl]
    exact low.trans_le (MoveReserve.through_mono A route above)

private theorem actor (A : BinaryFamily) (J : Position m) (g : Nat) (small : g < 2^J.val) :
    ∃ ts : List Term, ts.length ≤ 1 ∧ (∀ t ∈ ts, t.depth ≤ 2^J.val) ∧
      (∀ x : Position m, post A ts x = move A m g x) ∧
      (ts.map (·.eval (A m)) = [g] ∨ (g = 0 ∧ ts = [])) := by
  by_cases zero : g = 0
  · subst g
    exact ⟨[],by decide,by simp,fun x => (MoveCallable.zeroKey A x).symm,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨t,depth,eval⟩ := positiveKey (Nat.pos_of_ne_zero zero)
  have actual : t.eval (A m) = g := (eval A m).trans (Nat.mod_eq_of_lt
    (small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ J.isLt))))
  refine ⟨[t],le_rfl,?_,fun x => congrArg (fun a => move A m a x) actual,.inl (by simp [actual])⟩
  intro u mem
  obtain rfl := List.mem_singleton.mp mem
  exact (depth.trans small).le

/-- Raise the raw boundary but leave every possible graph output below
that boundary fixed. When the actor already fixes it, use the empty word. -/
private theorem receiver (A : BinaryFamily) {p z : Position m} (le : p ≤ z) :
    ∃ ts : List Term, ts.length ≤ 1 ∧ (∀ t ∈ ts, t.depth ≤ 2^z.val) ∧
      post A ts p = z ∧ ∀ x < p, post A ts x = x := by
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨[],by decide,by simp,rfl,fun _ _ => rfl⟩
  obtain ⟨t,depth,_,hit,fixes⟩ := LaverWA0.MovePullRowAlignment.exactTerm (A := A) lt
  refine ⟨[t],le_rfl,?_,hit,fixes⟩
  intro u mem
  obtain rfl := List.mem_singleton.mp mem
  exact depth.le

/-- The first advance bounds the actor's image of row zero, hence the
depth needed to reach it on the right. The second bounds both initial
words on every row. The remaining V advances pay for row corrections. -/
noncomputable def prepare (ok : Valid A s) (J : Position m) (under : ∀ i, s.world.coord i ≤ J)
    (g : Nat) (small : g < 2^J.val)
    (paid : (profile V).need (stage A m) J.val ≤ s.world.budget.val) :
    Prepared A s J g := Classical.choice <| by
  let H := advance A m J.val
  let U := advance A m H
  let Z := ceiling A m J.val (V+2)
  have jh : J.val ≤ H := (stage_lt A m _ _).le
  have hu : H ≤ U := (stage_lt A m _ _).le
  have full : ceiling A m U V = Z :=
    (LaverWA0.MoveFundedPull.ceiling_shift (A := A) (m := m) H V).trans
      (LaverWA0.MoveFundedPull.ceiling_shift J.val (V+1))
  have hz : H ≤ Z := (hu.trans (MoveInheritedReserve.grows
    (s := advance A m) (fun i => stage_lt A m _ i))).trans_eq full
  obtain ⟨L,lenL,depthL,act,shape⟩ := actor A J g small
  have boundedL (i) : (post A L (s.world.coord i)).val ≤ H :=
    wordBound A L lenL depthL _ (under i)
  let p := s.world.coord 0
  have grow : p ≤ post A L p := LaverWA0.MoveFundedPull.monotoneRoute _ _
  obtain ⟨R,lenR,depth,raw,fixed⟩ := receiver A grow
  have depthR : ∀ t ∈ R, t.depth ≤ 2^H :=
    fun t h => (depth t h).trans (Nat.pow_le_pow_right (by decide) (boundedL 0))
  have boundedR (i) : (post A R (s.world.coord i)).val ≤ U :=
    wordBound A R lenR depthR _ ((show (s.world.coord i).val ≤ J.val from under i).trans jh)
  let c := MovePullRowAlignment.alignFin A (L.map (·.eval (A m))) (R.map (·.eval (A m)))
    s.world.coord ok.ordered raw.symm U (fun i => ⟨(boundedL i).trans hu,boundedR i⟩)
  obtain ⟨b,above,_,fund⟩ := MovePullPayment.fund A J.val V (.body 0 0) s.world.budget paid
  have spend (correction start : List Term) (count : correction.length ≤ V) (len : start.length ≤ 1)
      (later : ∀ t ∈ correction, t.depth ≤ 2^(ceiling A m U V))
      (first : ∀ t ∈ start, t.depth ≤ 2^H) :
      post A (correction ++ start) b < s.world.budget := by
    apply fund _ (by rw [List.length_append]; exact Nat.add_le_add count len)
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact (later t h).trans (Nat.pow_le_pow_right (by decide) full.le)
    · exact (first t h).trans (Nat.pow_le_pow_right (by decide) hz)
  have count := c.count
  refine ⟨⟨⟨(c.left++L).map (·.eval (A m)),(c.right++R).map (·.eval (A m)),b,
    (jh.trans hz).trans_lt above,spend c.left L (by omega) lenL c.leftDepth
      (fun t h => (depthL t h).trans (Nat.pow_le_pow_right (by decide) jh)),
    spend c.right R (by omega) lenR c.rightDepth depthR,?_,?_⟩,
    c.left.map (·.eval (A m)),?_,fun _ hx => c.leftFixed _ (hx.le.trans grow),?_⟩⟩
  · intro i
    change post A (c.left++L) _ = post A (c.right++R) _
    rw [LaverWA0.MoveFundedPull.post_append,LaverWA0.MoveFundedPull.post_append]
    simpa only [MovePullRowAlignment.coord_at] using (c.agree i.val (Nat.le_of_lt_succ i.isLt))
  · intro x low
    change post A (c.left++L) x = post A (c.right++R) _
    rw [LaverWA0.MoveFundedPull.post_append,LaverWA0.MoveFundedPull.post_append,act,fixed _ low]
    exact (c.leftFixed _ (low.le.trans grow)).trans (c.rightFixed _ (low.le.trans grow)).symm
  · dsimp only
    rw [List.map_append]
    rcases shape with one | ⟨zero,empty⟩
    · exact .inl (congrArg (fun xs => c.left.map (·.eval (A m)) ++ xs) one)
    · exact .inr ⟨zero,by simp [empty]⟩
  · intro x low
    change post A (c.right++R) x = x
    rw [LaverWA0.MoveFundedPull.post_append,fixed _ low]
    exact c.rightFixed _ (low.le.trans grow)

end LaverWA0.MoveGraphWordAlignment

/-! Replay a graph instruction inside a resumed body. The grade and the
table payment were fixed at allocation. The caller, proof, and tuple may
all be chosen in the new heap. -/
namespace LaverWA0.MoveRebasedRelay

open MoveStructuralCutTransport (Program)
open MoveGraphWordAlignment (profile)
abbrev program (V : Nat) := Program.block (profile V)

end LaverWA0.MoveRebasedRelay

/-! A stored pull replays its original action lists after the reference
has travelled. A rebased list fixes an entire initial segment, including
coordinates which never occurred at allocation. -/
namespace LaverWA0.MovePullReplay

open WA0Beeper.FiniteTable (BinaryFamily signature le_act signature_le signature_lt_act fixes_below_signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff)
open MovePullRowAlignment (post)
open MoveAccessTrace (State Valid)
open MoveFundedPull (Layout)
open MoveStructuralCutTransport (Program)

variable {A : BinaryFamily} {m V w : Nat}

def word (A : BinaryFamily) (m : Nat) (fs : List Nat) (ts : List Term) :=
  ts.map (LaverWA0.MoveGuardedInherited.Resume.routed A m fs)

theorem square (A : BinaryFamily) (fs : List Nat) (ts : List Term) (x : Position m) :
    post A (word A m fs ts) (through A fs x) = through A fs (post A ts x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change move A m _ (post A (word A m fs ts) (through A fs x)) = _
    rw [ih]
    exact LaverWA0.MoveGuardedInherited.Resume.atRoute A fs t _

theorem rises (A : BinaryFamily) (ts : List Term) (x : Position m) : x ≤ post A ts x := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    exact ih.trans (le_act A m _ _ (Nat.le_of_lt_succ (post A ts x).isLt))

private theorem fixedOne (A : BinaryFamily) (fs : List Nat) (t : Term)
    (z : Position m) (fixes : ∀ y < z, move A m (t.eval (A m)) y = y) :
    ∀ x < through A fs z, move A m ((LaverWA0.MoveGuardedInherited.Resume.routed A m fs t).eval (A m)) x = x := by
  let a := t.eval (A m)
  let p : Position m := ⟨signature m a,Nat.lt_succ_of_le (signature_le ..)⟩
  have below : z ≤ p := by
    by_contra! h
    have active := signature_lt_act A m a (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ z.isLt))
    exact active.ne (congrArg Fin.val (fixes p h)).symm
  intro x hx
  apply Fin.ext
  apply fixes_below_signature
  simp only [LaverWA0.MoveGuardedInherited.Resume.routed,MoveStoredBody.keyName_eval]
  rw [MoveDecodedReserve.signatureAfter (A := A) fs _ p rfl]
  exact hx.trans_le (through_mono A fs below)

/-- Pointwise fixedness up to the transported boundary. No preimage of
the new witness is required. -/
theorem fixed (A : BinaryFamily) (fs : List Nat) (ts : List Term)
    (z : Position m) (prior : ∀ y < z, post A ts y = y) :
    ∀ x < through A fs z, post A (word A m fs ts) x = x := by
  induction ts with
  | nil => exact fun _ _ => rfl
  | cons t ts ih =>
    have tail (y : Position m) (hy : y < z) : post A ts y = y := by
      apply le_antisymm _ (rises ..)
      exact (le_act A m (t.eval (A m)) _ (Nat.le_of_lt_succ (post A ts y).isLt)).trans_eq (congrArg Fin.val (prior y hy))
    have head (y : Position m) (hy : y < z) : move A m (t.eval (A m)) y = y := by
      have h := prior y hy
      change move A m _ (post A ts y) = y at h
      rwa [tail y hy] at h
    intro x hx
    change move A m _ (post A (word A m fs ts) x) = _
    rw [ih tail x hx]
    exact fixedOne A fs t z head x hx

/-- The local instruction uses a layout with just its physical rows.
The full child reserve is supplied separately in the saved coordinates. -/
abbrev physical := MoveInheritedReserve.Profile.body 0 0

structure Image (A : BinaryFamily) (fs : List Nat) (a b : State m (V+1)) : Prop where
  head : b.head = through A fs a.head
  budget : b.world.budget = through A fs a.world.budget
  coords : ∀ i, b.world.coord i = through A fs (a.world.coord i)

variable {a b : State m (V+1)} {fs : List Nat} {p : Position m} {r : Nat} {child : Program}

theorem Image.gap (image : Image A fs a b) (ok : Valid A b)
    {x y : Position m} (lt : x < y) (bound : y ≤ a.world.budget) :
    through A fs x < through A fs y :=
  (through_gap_iff A fs lt).2 (Nat.lt_of_le_of_lt
    ((through_mono A fs (lt.le.trans bound)).trans image.budget.ge) ok.interior)

abbrev Source (A : BinaryFamily) (a : State m (V+1)) (p : Position m) (r : Nat) (child : Program) :=
  Layout A a p a.head r (MoveFutureWitnessFrame.profile child)

def replay (image : Image A fs a b) (ok : Valid A b)
    (rows : ∀ i, a.world.coord i ≤ a.head) (earlier : p < a.world.coord 0)
    (l : Source A a p r child) :
    Layout A b (through A fs p) b.head r physical := by
  have room : l.bound ≤ a.world.budget := (rises A l.left _).trans l.oldBudget.le
  have land := image.gap ok l.landed room
  have left : post A (word A m fs l.left) b.head < through A fs l.bound := by
    rw [image.head,square]
    exact (through_mono A fs (le_max_left ..)).trans_lt land
  have right : post A (word A m fs l.right) b.head < through A fs l.bound := by
    rw [image.head,square]
    exact (through_mono A fs (le_max_right ..)).trans_lt land
  have fixedR := fixed A fs l.right _ l.below
  have fixedL := fixed A fs l.left p (fun x hx => (l.anchored x hx).symm.trans (l.below x (hx.trans earlier)))
  refine ⟨word A m fs l.left,word A m fs l.right,through A fs l.bound,?_,?_,
    (rises ..).trans_lt left,max_lt left right,?_,?_,?_,?_,?_,?_⟩
  · rw [square,image.budget]; exact image.gap ok l.oldBudget le_rfl
  · rw [square,image.budget]; exact image.gap ok l.proofBudget le_rfl
  · intro z hz
    have lo := (through_mono A ((word A m fs l.left).map (·.eval (A m))) hz).trans_lt left
    have hi := (through_mono A ((word A m fs l.right).map (·.eval (A m))) hz).trans_lt right
    exact (max_le lo.le hi.le).trans (rises ..)
  · intro i hi _
    rw [image.coords,square,square,l.rows i hi (rows i)]
  · rw [image.coords]; exact fixedR
  · rw [image.coords,square,l.hits earlier]
  · intro _; rw [square,image.coords,l.hits earlier]
  · intro x hx
    exact (fixedR x (hx.trans_le (through_mono A fs earlier.le))).trans (fixedL x hx).symm

end LaverWA0.MovePullReplay

/-! Carry the full child program's original payment across a physical
pull. We retain the row equations as well as the inequalities needed
by the next allocator. -/
namespace LaverWA0.MovePullFunding

open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through through_mono through_gap_iff)
open MovePullRowAlignment (post)
open MoveAccessTrace (State Valid)
open MoveFundedPull (Layout)
open MoveInheritedReserve (stage)
open MoveStructuralCutTransport (Program)
open MovePullReplay (Source Image physical square replay)
open MoveFutureWitnessFrame (pullCost profile_covers)

variable {A : BinaryFamily} {m V w r : Nat} {fs : List Nat}
  {s : State m (V+1)} {p : Position m} {child : Program}

/-- Numeric coordinates independent of the heap to which they will
eventually be applied. -/
structure Base (m V : Nat) where
  head : Position m
  budget : Position m
  coords : Fin (V+1) → Position m
  rows : ∀ i, coords i ≤ head
  ordered : StrictMono coords
  bounded : head ≤ budget
  inside : budget.val < m

def Base.state (b : Base m V) : State m (V+1) :=
  ⟨⟨b.budget,b.coords,fun i => (b.rows i).trans b.bounded⟩,b.head⟩

theorem Base.valid (b : Base m V) : Valid A b.state :=
  ⟨b.inside,b.ordered.monotone⟩

structure Funded (A : BinaryFamily) (prog : Program) (fs : List Nat) (s : State m (V+1)) where
  base : Base m V
  paid : prog.need (stage A m) base.head.val ≤ base.budget.val
  image : Image A fs base.state s

theorem Funded.coords (f : Funded A child fs s) (i : Fin (V+1)) :
    s.world.coord i = through A fs (f.base.coords i) := f.image.coords i

/-- The schedule charges an entire finite program after the pull,
including any internal cuts. -/
abbrev request (r : Nat) (child : Program) : Program := .block (pullCost r child)

variable (f : Funded A (request r child) fs s) (ok : Valid A s)

noncomputable def original (p : Position m) : Source A f.base.state p r child :=
  MoveFundedPull.layout f.base.valid p f.base.head r (MoveFutureWitnessFrame.profile child)
    (f.base.rows 0) f.paid

noncomputable def place (below : p < f.base.coords 0) :
    Layout A s (through A fs p) s.head r physical :=
  replay f.image ok f.base.rows below (original f p)

/-- The paid child begins at the left image of the original head. Both
words are protected, but the head follows the retained context. -/
private def nextBase {b : Base m V} (l : Source A b.state p r child) : Base m V where
  head := post A l.left b.head
  budget := post A l.left l.bound
  coords i := post A l.left (b.coords i)
  rows i := through_mono A l.fs (b.rows i)
  ordered := by
    intro i j lt
    apply (through_gap_iff A l.fs (b.ordered lt)).2
    exact Nat.lt_of_le_of_lt (through_mono A l.fs (b.rows i))
      (Nat.lt_trans ((le_max_left ..).trans_lt l.landed)
        (Nat.lt_of_le_of_lt (MovePullReplay.rises A l.left l.bound) (Nat.lt_trans l.oldBudget b.inside)))
  bounded := through_mono A l.fs l.above.le
  inside := Nat.lt_trans l.oldBudget b.inside

private theorem childPaid {b : Base m V} (l : Source A b.state p r child) :
    child.need (stage A m) (nextBase l).head.val ≤ (nextBase l).budget.val :=
  (profile_covers child A m _).trans
    (((MoveFutureWitnessFrame.profile child).need_mono A m (Nat.le_max_left ..)).trans
      (l.reserve b.head le_rfl))

abbrev after {p' : Position m} (l : Layout A s p' s.head r physical) :=
  MoveSplitTransport.enter A s l.bound l.fs

noncomputable def resume (below : p < f.base.coords 0) :
    Funded A child fs (after (place f ok below)) := by
  let l := original f p
  let next := place f ok below
  have high (i : Fin (V+1)) : s.world.coord i ≤ next.bound := by
    rw [f.coords]
    exact through_mono A fs ((f.base.rows i).trans l.above.le)
  refine ⟨nextBase l,childPaid l,?_,?_,?_⟩
  · change post A (MovePullReplay.word A m fs l.left) s.head =
      through A fs (post A l.left f.base.head)
    rw [f.image.head,square]
    rfl
  · exact square A fs l.left l.bound
  · intro i
    change post A (MovePullReplay.word A m fs l.left) (min (s.world.coord i) next.bound) =
      through A fs (post A l.left (f.base.coords i))
    rw [min_eq_left (high i),f.coords,square]

end LaverWA0.MovePullFunding
