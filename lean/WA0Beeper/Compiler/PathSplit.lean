import WA0Beeper.Compiler.Transport

/-! Extend the assignment by a graph and a finite list of owners.
The original caller and every hypothesis still occupy the same cells.
The book and the route permissions are lifted in the order in which
the source calculus binds its path variables. -/
namespace LaverWA0.MoveLive.Source.Split

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Obj Value Within)
open MovePullFunding (Base)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V : Nat}
    {s : Base m V} {σ : Tuple m F} {E : Evidence m V}
    {g : Value m .cls} {vs : List Cell}

def extend (σ : Tuple m F) (g : Value m .cls) :
    (n : Nat) → (Fin n → Obj m) → Tuple m (splitScope F n)
  | 0, _ => cons g σ
  | n+1, c => cons (c 0) (extend σ g n (fun i => c i.succ))

theorem old (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin n → Obj m)
    {i} (j : Variable F i) : extend σ g n c (oldRef n j) = σ j := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

theorem keyAt (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin n → Obj m) :
    extend σ g n c (graphRef F n) = g := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

theorem point (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin n → Obj m)
    (i : Fin n) : extend σ g n c (cutRef F n i) = c i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih _ j

theorem oldRaw (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin n → Obj m)
    (u : Raw F) : raw (extend σ g n c) (u.renameFree (oldRef n)) = raw σ u := by
  have e : (dataEnv (empty m) (extend σ g n c)).pullbackRenaming (.free (oldRef n)) =
      dataEnv (empty m) σ := Env.ext (fun i => nomatch i) (old σ g n c)
  unfold raw
  exact (FirstOrder.Term.eval_rename _ (.free (oldRef n)) u).trans
    (congrArg (fun η => u.eval η) e)

private theorem oldRecord (a : Record F) (n : Nat) :
    a.rename (oldRef (n+1)) =
      (a.rename (oldRef n)).rename (VariableRenaming.weaken Kind.raw) := by
  cases a <;> simp only [Record.rename,FirstOrder.Term.renameFree,Formula.renameFree,
    Renaming.free,FirstOrder.Term.rename,Formula.rename,
    FirstOrder.Term.renameMapped_comp,Formula.renameMapped_comp] <;> rfl

private theorem oldBook (K : Book F) (n : Nat) :
    K.map (Record.rename (oldRef (n+1))) =
      liftBook Kind.raw (K.map (Record.rename (oldRef n))) := by
  rw [liftBook,List.map_map]
  exact List.map_congr_left (fun a _ => oldRecord a n)

theorem lift (n : Nat) (c : Fin n → Obj m) (live : (space m F).live σ s)
    (keyLive : Live s g) (fit : ∀ i, Within (s.coords 0) (c i))
    (book : BookAt K σ s) :
    let z : Tuple m (splitScope F n) := extend σ g n c
    let B := K.map (Record.rename (oldRef n))
    (space m (splitScope F n)).live z s ∧ BookAt B z s ∧
      ∀ fs, (declarations.context K m V).permit σ fs →
        (declarations.context B m V).permit z fs := by
  induction n with
  | zero =>
    exact ⟨extendLive (x := σ) (s := s) live keyLive,
      declarations_lift (x := σ) (s := s) (K := K) g live keyLive book⟩
  | succ n ih =>
    let θ : Tuple m (splitScope F n) := extend σ g n (fun i => c i.succ)
    let B := K.map (Record.rename (oldRef n))
    obtain ⟨here,prior,permit⟩ := ih (fun i => c i.succ) (fun i => fit i.succ)
    obtain ⟨valid,more⟩ := declarations_lift (x := θ) (s := s) (K := B)
      (c 0) here (fit 0) prior
    dsimp only
    rw [oldBook]
    exact ⟨extendLive (x := θ) (s := s) (y := c 0) here (fit 0),valid,fun fs h => more fs (permit fs h)⟩

theorem oldForm (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin n → Obj m)
    (p : Form F) :
    Conv tab (read (p.renameFree (oldRef n)) (empty m) (extend σ g n c))
      (read p (empty m) σ) := by
  let ρ : Substitution language [] F [] (splitScope F n) :=
    .map VariableSubstitution.boundId (VariableSubstitution.of_renaming (oldRef n))
  have e : p.renameFree (oldRef n) = p.substitute ρ :=
    (@Formula.substituteMapped_of_renaming language [] F (splitScope F n) (oldRef n) p).symm
  rw [e]
  exact read_subst tab p ρ ⟨fun _ => rfl,fun _ => rfl⟩
    (Env.ext (fun i => nomatch i) (old σ g n c))

theorem stackAt (σ : Tuple m F) (g : Value m .cls) (n : Nat) (c : Fin (n+1) → Obj m)
    (keep : Keeps tab E) (frame : Frame E s (types (X := space m F) σ (stack m Γ)) vs) :
    Frame E s (types (X := space m (splitScope F (n+1))) (extend σ g (n+1) c)
      (stack m (splitHyps n Γ))) vs := by
  induction Γ generalizing vs with
  | nil => exact frame
  | cons p Γ ih =>
    obtain ⟨v,xs,rfl,h,t⟩ := frame.uncons
    exact .cons (keep.convert h (oldForm σ g (n+1) c p).symm) (ih t)

end LaverWA0.MoveLive.Source.Split

/-! Split a live declaration into a finite path of complete owners.
The common actor sends the first guard above every old support. A final
push at the image of row zero fixes the path and leaves space for the
graph key. Both words replay on the child's reserve route. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily signature le_act)
open ScopeSupportFibres (Position move)
open MoveEntryOwner (Obj Within rename rename_nil rename_append)
open MoveLiveNest (origin guardAt guardAt_live guardAt_rename)
open MoveEntryReserve (Credit image idle)
open MoveEntryPort (Rows routed)
open MovePullFunding (Base)
open MoveGraphRadiusKey (Key key route route_key)
open MoveReserve (through through_mono through_gap_iff rebase square)
open MoveInheritedReserve (iterate stage stage_lt grows)
open MoveStructuralCutTransport (Program)

open private LaverWA0.MoveLive.valueHigher from WA0Beeper.Compiler.Operands

variable {A : BinaryFamily} {m V : Nat} {s : Base m V} {x : Obj m}
  {p : Position m} {L : Program} {permit : List Nat → Prop}

private def orbitProfile (N : Nat) (L : Program) : Program := .cut (.split N L) idle

def splitProfile (n : Nat) (L : Program) : Program :=
  orbitProfile (n+1) (orbitProfile 1 L)

private theorem iterStep (A : BinaryFamily) (a i : Nat) (z : Position m) :
    through A (List.replicate (i+1) a) z =
      move A m a (through A (List.replicate i a) z) := by
  simp only [List.replicate_succ,through,List.foldr_cons]

private theorem iterFirst (A : BinaryFamily) (a i : Nat) (z : Position m) :
    through A (List.replicate i a) (move A m a z) =
      through A (List.replicate (i+1) a) z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterStep,ih,iterStep A a (i+1)]

private theorem iterMono (A : BinaryFamily) (a : Nat) (z : Position m) :
    Monotone (fun i => through A (List.replicate i a) z) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [iterStep]
  exact le_act A m a _ (Nat.le_of_lt_succ (through A (List.replicate i a) z).isLt)

private theorem iterSquare (A : BinaryFamily) (fs : List Nat) (a i : Nat) (z : Position m) :
    through A (List.replicate i (rebase A m fs a)) (through A fs z) =
      through A fs (through A (List.replicate i a) z) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterStep,ih,square,iterStep]

/-- A credit for N iterations leaves the actor itself as a replayable
term. The initial support can be a newly supplied argument. Only the
guard needs a preimage on the credit route. -/
private theorem fundOrbit (N : Nat) (low : p ≤ s.coords 0)
    (money : Credit A (orbitProfile N L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ (t : Base m V) (a : Nat), Rows A (List.replicate N a) s t V ∧
      t.budget < s.budget ∧ signature m a = p.val ∧ s.head < move A m a p ∧
      Credit A L t (fun fs =>
        ((permit fs ∧ origin A p fs) ∧ ∃ u : Term, a = rebase A m fs (u.eval (A m))) ∧
        origin A (t.coords 0) fs) := by
  obtain ⟨b,fs,eq,due,allow,z,hit⟩ := money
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
  let H := iterate advance K N
  let T := max H (L.need (stage A m) H) + 1
  change max (C+2) (iterate advance T N+1+1) ≤ b.budget.val at due
  have inside := b.inside
  have dec : T < b.budget.val := by
    have h : T ≤ iterate advance T N := grows (stage_lt A m (2^K))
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
  have actual : term.eval (A m) = a :=
    (eval A m).trans (Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) kmax)))
  have bound (i : Fin (V+1)) (j : Nat) :
      (through A (List.replicate j a) (b.coords i)).val ≤ iterate advance K j := by
    induction j with
    | zero => exact (show (b.coords i).val ≤ b.head.val from b.rows i).trans hn.le
    | succ j ih =>
      rw [iterStep,iterate]
      have lt := MoveInheritedReserve.acted (A := A) (m := m) term (depth.le.trans small.le) ih
      rw [actual] at lt
      exact lt.le
  obtain ⟨critical,target⟩ := MoveExactCutoffAction.exactHit A zk kmax
  have ltM := dec.trans inside
  let w : Base m V :=
    ⟨⟨H,(ht.trans ltM).trans (Nat.lt_succ_self _)⟩,⟨T,ltM.trans (Nat.lt_succ_self _)⟩,
      fun i => through A (List.replicate N a) (b.coords i),fun i => bound i N,
      fun i _ lt => (through_gap_iff A _ (b.ordered lt)).mpr
        ((bound i N).trans_lt (ht.trans ltM)),ht.le,ltM⟩
  have gap : b.head < move A m a z := hn.trans_eq target.symm
  have under {u : Position m} (le : u ≤ b.budget) : (through A fs u).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono A fs le)
    rw [← eq.budget]
    exact s.inside
  have less : w.budget < b.budget := dec
  obtain ⟨t,et⟩ := image (A := A) w fs (under less.le)
  refine ⟨t,rebase A m fs a,?_,?_,?_,?_,w,fs,et,
    (Nat.le_max_right ..).trans (Nat.le_succ _),⟨⟨allow,z,hit⟩,term,?_⟩,w.coords 0,et.row 0⟩
  · intro i _
    rw [et.row,eq.row]
    exact (iterSquare A fs a N (b.coords i)).symm
  · rw [et.budget,eq.budget]
    exact (through_gap_iff A fs less).mpr (under less.le)
  · rw [hit]
    exact MoveDecodedReserve.signatureAfter fs a z critical
  · rw [eq.head,hit,square]
    exact (through_gap_iff A fs gap).mpr (under b.bounded)
  · rw [actual]

private theorem replayOrbit (A : BinaryFamily) (m : Nat) (fs : List Nat) (u v : Term) (N : Nat) :
    rebase A m fs (v.eval (A m)) :: List.replicate N (rebase A m fs (u.eval (A m))) =
      routed A m fs (v :: List.replicate N u) := by
  simp only [routed,MovePullReplay.word,List.map_cons,List.map_replicate,
    LaverWA0.MoveGuardedInherited.Resume.routed,MoveStoredBody.keyName_eval]

/-- The path starts at the entire old owner. At its terminal node
the old assignment has moved by exactly the route used by the caller.
The reserve also supplies the preimage of the public graph key. -/
theorem splitGeometry (n : Nat) (hit : guardAt V x = some p)
    (live : Within (s.coords 0) x)
    (money : Credit A (splitProfile n L) s (fun fs => permit fs ∧ origin A p fs)) :
    ∃ (t : Base m V) (gs : List Nat) (k : Key m) (a : Nat)
      (y : Fin (n+2) → Obj m) (d : Fin (n+2) → Position m),
      Rows A gs s t V ∧ t.budget < s.budget ∧ k.radius < t.coords 0 ∧
      signature m a = p.val ∧ k = key k.radius a ∧ y 0 = x ∧
      y (Fin.last (n+1)) = rename A gs x ∧
      (∀ i, guardAt V (y i) = some (d i)) ∧ d 0 = p ∧
      (∀ i, Within k.radius (y i)) ∧
      (∀ i : Fin (n+1), y i.succ = rename A [a] (y i.castSucc)) ∧
      (∀ i : Fin (n+1), Within (d i.succ) (y i.castSucc)) ∧
      Credit A L t (fun fs => (∃ ts, gs = routed A m fs ts) ∧ permit fs ∧
        ∃ j, k = route A fs j) := by
  have low := guardAt_live live hit
  obtain ⟨w,a,first,drop,crit,gap,paid⟩ :=
    fundOrbit (L := orbitProfile 1 L) (n+1) low.le money
  obtain ⟨t,g,last,less,pivot,raised,pay⟩ :=
    fundOrbit (L := L) (s := w) (p := w.coords 0) 1 le_rfl paid
  let k := key (w.coords 0) a
  let powers (i : Nat) := List.replicate i a
  let gs := g :: powers (n+1)
  let y (i : Fin (n+2)) := rename A (powers i.val) x
  let d (i : Fin (n+2)) := through A (powers i.val) p
  have rad : w.coords 0 < t.coords 0 := by
    rw [last 0 (Nat.zero_le _)]
    exact (w.rows 0).trans_lt raised
  have interior : (w.coords 0).val < m :=
    Nat.lt_of_le_of_lt ((w.rows 0).trans w.bounded) w.inside
  have upto (i : Fin (n+2)) : through A (powers i.val) (s.coords 0) ≤ w.coords 0 := by
    rw [first 0 (Nat.zero_le _)]
    exact iterMono A a _ (Nat.le_of_lt_succ i.isLt)
  have covered (i : Fin (n+2)) : Within (w.coords 0) (y i) :=
    LaverWA0.MoveLive.valueHigher
      (live.keep (A := A) (powers i.val) (Nat.lt_of_le_of_lt (upto i) interior)) (upto i)
  refine ⟨t,gs,k,a,y,d,?_,less.trans drop,rad,crit,rfl,rename_nil A x,?_,?_,rfl,
    covered,?_,?_,?_⟩
  · intro i hi
    exact (last i hi).trans (congrArg (move A m g) (first i hi))
  · have fixed := (covered (Fin.last (n+1))).fix (A := A) g pivot.ge
    exact fixed.symm.trans (rename_append A [g] (powers (n+1)) x).symm
  · intro i
    unfold y d
    rw [guardAt_rename,hit]
    rfl
  · intro i
    change rename A (List.replicate (i.val+1) a) x =
      rename A [a] (rename A (List.replicate i.val a) x)
    rw [List.replicate_succ]
    exact rename_append A [a] _ _
  · intro i
    have start : Within (move A m a p) x :=
      LaverWA0.MoveLive.valueHigher live ((s.rows 0).trans gap.le)
    have safe : (d i.succ).val < m :=
      Nat.lt_of_le_of_lt ((through_mono A (powers i.succ.val) low.le).trans
        (upto i.succ)) interior
    have e : through A (powers i.val) (move A m a p) = d i.succ := iterFirst A a i.val p
    rw [← e] at safe ⊢
    exact start.keep _ safe
  · apply pay.change
    rintro fs ⟨⟨⟨⟨⟨allow,_⟩,u,hu⟩,z,hz⟩,v,hv⟩,_⟩
    refine ⟨⟨v :: List.replicate (n+1) u,?_⟩,allow,key z (u.eval (A m)),?_⟩
    · unfold gs powers
      rw [hu,hv]
      exact replayOrbit A m fs u v (n+1)
    · unfold k
      rw [route_key,hz,hu]

end LaverWA0.MoveLive

/-! All path facts persist at each later use. For totality, take the
image of the argument chosen there, even if it was absent at split. -/
namespace LaverWA0.MoveLive.Source.Split

open MoveGraphRadiusKey (Key key route route_key)
open MoveEntryOwner (Obj Within rename)
open MoveLiveNest (guardAt guardAt_rename guardAt_live small_iff)
open MoveReserve (through through_mono rebase)
open ScopeSupportFibres (Position move)
open WA0Beeper.FiniteTable (signature)
open private LaverWA0.MoveLive.valueHigher from WA0Beeper.Compiler.Operands

local notation "tab" => WA0Beeper.tables

structure Nodes (V : Nat) {m n : Nat} (k : Key m) (y : Fin (n+2) → Obj m)
    (d : Fin (n+2) → Position m) : Prop where
  hit : ∀ i, guardAt V (y i) = some (d i)
  cover : ∀ i, Within k.radius (y i)
  step : ∀ i : Fin (n+1), Within (d i.succ) (y i.castSucc)
  actor : ∃ a, k = key k.radius a ∧ signature m a = (d 0).val ∧
    ∀ i : Fin (n+1), y i.succ = rename tab [a] (y i.castSucc)

variable {m V n : Nat} {k : Key m} {y : Fin (n+2) → Obj m}
    {d : Fin (n+2) → Position m}

theorem Nodes.keep (h : Nodes V k y d) (fs : List Nat)
    (room : (through tab fs k.radius).val < m) :
    Nodes V (route tab fs k) (fun i => rename tab fs (y i)) (fun i => through tab fs (d i)) := by
  obtain ⟨a,eq,crit,arcs⟩ := h.actor
  refine ⟨?_,?_,?_,rebase tab m fs a,?_,MoveDecodedReserve.signatureAfter fs a _ crit,?_⟩
  · intro i
    rw [guardAt_rename,h.hit]
    rfl
  · intro i
    rw [MoveEntryGraph.radius]
    exact (h.cover i).keep fs room
  · intro i
    have low := guardAt_live (h.cover i.succ) (h.hit i.succ)
    exact (h.step i).keep fs (Nat.lt_of_le_of_lt (through_mono tab fs low.le) room)
  · rw [MoveEntryGraph.radius]
    exact (congrArg (route tab fs) eq).trans (route_key ..)
  · intro i
    rw [arcs,MoveLiveNest.rename_rebase]

theorem Nodes.graph (h : Nodes V k y d) (i : Fin (n+1)) :
    Graph (.graph k) (y i.castSucc) (y i.succ) := by
  obtain ⟨a,eq,_,arcs⟩ := h.actor
  exact ⟨k,rfl,a,eq,arcs i,fun _ => h.cover _⟩

theorem Nodes.fixed (h : Nodes V k y d) : Fixed V (.graph k) (y 0) := by
  intro u small
  obtain ⟨a,eq,crit,_⟩ := h.actor
  have fit := (small_iff (h.hit 0)).mp small
  have under := guardAt_live (h.cover 0) (h.hit 0)
  exact ⟨k,rfl,a,eq,(fit.fix a crit.ge).symm,
    fun _ => LaverWA0.MoveLive.valueHigher fit under.le⟩

theorem Nodes.total (h : Nodes V k y d) :
    Total V (.graph k) (y (Fin.last n).castSucc) := by
  intro u small
  obtain ⟨a,eq,_,arcs⟩ := h.actor
  let i := Fin.last n
  have fit := (small_iff (h.hit i.castSucc)).mp small
  have next : move tab m a (d i.castSucc) = d i.succ := by
    have e := h.hit i.succ
    rw [arcs,guardAt_rename,h.hit,Option.map_some] at e
    exact Option.some.inj e
  have under := guardAt_live (h.cover i.succ) (h.hit i.succ)
  have low : through tab [a] (d i.castSucc) < k.radius := by
    change move tab m a (d i.castSucc) < k.radius
    rw [next]
    exact under
  refine ⟨rename tab [a] u,k,rfl,a,eq,rfl,?_⟩
  intro cap
  exact LaverWA0.MoveLive.valueHigher
    (fit.keep (A := tab) [a] (Nat.lt_trans low cap)) low.le

end LaverWA0.MoveLive.Source.Split

/-! Enter an arbitrary certified body in the extended source scope.
The same split pays for the body and transports the caller's stack.
The old terminal variable denotes the last full owner on the path. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Obj Value Within rename)
open MoveGraphRadiusKey (Key route)
open MoveLiveNest (origin IsSmallAt)
open MoveEntryReserve (Credit)
open MovePullFunding (Base)
open ScopeSupportFibres (Position)
open MoveReserve (through through_mono)
open private LaverWA0.MoveLive.valueHigher from WA0Beeper.Compiler.Operands

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V n : Nat}
    {s : Base m V} {σ : Tuple m F} {k : Key m} {y : Fin (n+2) → Obj m}
    {d : Fin (n+2) → Position m} {c : Raw F}

namespace Split

def assignment (σ : Tuple m F) (k : Key m) (y : Fin (n+2) → Obj m) :
    Tuple m (splitScope F (n+1)) :=
  extend σ (.graph k) (n+1) (fun i => y i.castSucc)

private abbrev graphVar (F : Ctx) (n : Nat) : Cls (splitScope F (n+1)) :=
  .fvar (graphRef F (n+1))

private abbrev rawVar (F : Ctx) (n : Nat) (i : Fin (n+1)) : Raw (splitScope F (n+1)) :=
  .fvar (cutRef F (n+1) i)

private abbrev target (c : Raw F) (n : Nat) (i : Fin (n+1)) : Raw (splitScope F (n+1)) :=
  if h : i.val+1 < n+1 then rawVar F n ⟨i.val+1,h⟩ else c.renameFree (oldRef (n+1))

private theorem readTarget (last : y (Fin.last (n+1)) = raw σ c) (i : Fin (n+1)) :
    raw (assignment σ k y) (target c n i) = y i.succ := by
  unfold target
  split
  · exact point σ (.graph k) (n+1) (fun j => y j.castSucc) ⟨i.val+1,by assumption⟩
  · have atEnd : i.succ = Fin.last (n+1) := Fin.ext (by simp; omega)
    rw [atEnd,last]
    exact oldRaw σ (.graph k) (n+1) (fun j => y j.castSucc) c

theorem book (path : Nodes V k y d) (valid : k.radius < s.coords 0)
    (last : y (Fin.last (n+1)) = raw σ c)
    (prior : BookAt (K.map (Record.rename (oldRef (n+1)))) (assignment σ k y) s) :
    BookAt (splitBook K c n) (assignment σ k y) s := by
  intro fs t rows r mem
  have room : (through tab fs k.radius).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono tab fs valid.le)
    rw [← rows 0 (Nat.zero_le _)]
    exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
  have later := path.keep fs room
  let τ : Tuple m (splitScope F (n+1)) := (space m _).act fs (assignment σ k y)
  have graph : cls τ (graphVar F n) = .graph (route tab fs k) := by
    have label : cls (assignment σ k y) (graphVar F n) = .graph k :=
      keyAt σ (.graph k) (n+1) (fun i => y i.castSucc)
    unfold τ
    rw [cls_move,label]
    rfl
  have here (i : Fin (n+1)) : raw τ (rawVar F n i) = rename tab fs (y i.castSucc) := by
    unfold τ
    rw [raw_move]
    exact congrArg (rename tab fs) (point σ (.graph k) (n+1) (fun j => y j.castSucc) i)
  have there (i : Fin (n+1)) : raw τ (target c n i) = rename tab fs (y i.succ) := by
    unfold τ
    rw [raw_move,readTarget last]
  simp only [splitBook,List.mem_cons,List.mem_append,List.mem_ofFn] at mem
  rcases mem with (((rfl | rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | old
  · change Fixed V (cls τ (graphVar F n)) (raw τ (rawVar F n 0))
    rw [graph,here]
    exact later.fixed
  · change Total V (cls τ (graphVar F n)) (raw τ (rawVar F n (Fin.last n)))
    rw [graph,here]
    exact later.total
  · change IsCut V (raw τ (rawVar F n i))
    rw [here]
    exact ⟨_,later.hit i.castSucc⟩
  · change IsSmallAt V (raw τ (rawVar F n i)) (raw τ (target c n i))
    rw [here,there]
    exact (MoveLiveNest.small_iff (later.hit i.succ)).mpr (later.step i)
  · change Graph (cls τ (graphVar F n)) (raw τ (rawVar F n i)) (raw τ (target c n i))
    rw [graph,here,there]
    exact later.graph i
  · exact prior fs t rows r old

theorem permissions {fs : List Nat}
    (prior : (declarations.context (K.map (Record.rename (oldRef (n+1)))) m V).permit
      (assignment σ k y) fs)
    (source : ∃ j, k = route tab fs j) :
    (declarations.context (splitBook K c n) m V).permit (assignment σ k y) fs := by
  refine ⟨origins_iff.mpr ?_,links_iff.mpr ?_⟩
  · intro r mem u occ z hit
    simp only [splitBook,List.mem_cons,List.mem_append,List.mem_ofFn] at mem
    rcases mem with (((rfl | rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | old
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact origins_iff.mp prior.1 r old u occ z hit
  · intro r mem g lab k' hit
    have fresh (same : g = graphVar F n) : ∃ j, k' = route tab fs j := by
      subst g
      have e : cls (assignment σ k y) (graphVar F n) = .graph k :=
        keyAt σ (.graph k) (n+1) (fun i => y i.castSucc)
      exact Value.graph.inj (e.symm.trans hit) ▸ source
    simp only [splitBook,List.mem_cons,List.mem_append,List.mem_ofFn] at mem
    rcases mem with (((rfl | rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | old
    · exact fresh (Option.some.inj lab).symm
    · exact fresh (Option.some.inj lab).symm
    · contradiction
    · contradiction
    · exact fresh (Option.some.inj lab).symm
    · exact links_iff.mp prior.2 r old g lab k' hit

end Split

/-- The lower outer permission provides an origin for the shared
actor. The final row-zero push supplies the upper bound internally. -/
theorem split {c top : Raw F} {q : Form F}
    (lo : Record.outer c ∈ K) (_hi : Record.outer top ∈ K)
    (_mark : Record.small c top ∈ K) (clear : valueTerm c = true) (n : Nat)
    (body : Open declarations (splitBook K c n) (splitHyps n Γ)
      (q.renameFree (oldRef (n+1)))) : Open declarations K Γ q := by
  obtain ⟨r,L,code,child⟩ := body
  refine ⟨r,splitProfile n L,.declare code,?_⟩
  intro m V wide x s E vs keep live money book frame
  have old : IsCut V (raw x c) :=
    (localFact (K := K) (x := x) (s := s) book lo).1
  obtain ⟨p,hit⟩ := old
  have permit : Credit tab (splitProfile n L) s
      (fun fs => (declarations.context K m V).permit x fs ∧ origin tab p fs) :=
    money.change fun _ yes => ⟨yes,origins_iff.mp yes.1 _ lo c rfl p hit⟩
  have fit : Within (s.coords 0) (raw x c) := (arg m c clear).live live
  obtain ⟨t,gs,k,a,y,d,rows,drop,high,crit,eq,_,last,guards,first,cover,arcs,marks,pay⟩ :=
    splitGeometry n hit fit permit
  have path : Split.Nodes V k y d := ⟨guards,cover,marks,a,eq,by rw [first]; exact crit,arcs⟩
  let σ : Tuple m F := (space m F).act gs x
  let z : Tuple m (splitScope F (n+1)) := Split.assignment σ k y
  have valid : (space m F).live σ t :=
    (space m F).keep (x := x) live rows
  have prior : BookAt K σ t := (declarations.context K m V).keep live book rows
  have low (i : Fin (n+1)) : Within (t.coords 0) (y i.castSucc) :=
    LaverWA0.MoveLive.valueHigher (cover _) high.le
  obtain ⟨current,oldBook,oldPermit⟩ := Split.lift (g := .graph k) (σ := σ) (s := t)
    (n+1) (fun i => y i.castSucc) valid high low prior
  have endNode := last.trans (raw_move x gs c).symm
  have nextBook := Split.book (K := K) (σ := σ) (s := t) path high endNode oldBook
  have credit : Credit tab L t ((declarations.context (splitBook K c n) m V).permit z) := by
    apply pay.change
    rintro fs ⟨⟨ts,replay⟩,oldPerm,keyOrigin⟩
    refine Split.permissions (K := K) (σ := σ) (y := y) (c := c) ?_ keyOrigin
    apply oldPermit
    unfold σ
    rw [replay]
    exact (declarations.context K m V).replay x fs ts oldPerm
  have moved := frame.keep keep rows
  rw [types_act] at moved
  obtain ⟨caller,rest,rfl,kont,tail⟩ := moved.uncons
  have cv := Split.oldForm σ (.graph k) (n+1) (fun i => y i.castSucc) q
  exact Checked.advance drop (child m V wide z t E (caller::rest) keep current credit nextBook
    (.cons (keep.convert kont (.kont cv.symm))
      (Split.stackAt (Γ := Γ) σ (.graph k) n (fun i => y i.castSucc) keep tail)))

end LaverWA0.MoveLive.Source
