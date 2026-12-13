import WA0Beeper.Compiler.Readback

/-! Assignments have two support bounds. The evaluator supplies the
whole world, so a class argument and a raw argument can use different
rows even when they occur in the same captured tuple. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily signature)
open MoveEntryOwner (Tuple Value env)
open MoveEntryPort (Rows routed)
open MovePullFunding (Base)

structure Space (A : BinaryFamily) (m : Nat) where
  carrier : Type
  act : List Nat → carrier → carrier
  nil : ∀ x, act [] x = x
  append : ∀ gs fs x, act (gs ++ fs) x = act gs (act fs x)
  live : {V : Nat} → carrier → Base m V → Prop
  keep : ∀ {V : Nat} {x : carrier} {s t : Base m V} {fs}, live x s →
    Rows A fs s t V → live (act fs x) t
  fix : ∀ {V : Nat} {x : carrier} {s : Base m V}, live x s → ∀ a,
    (s.coords (high V)).val ≤ signature m a → act [a] x = x

def tupleSpace (A : BinaryFamily) (m : Nat) (F : Ctx) : Space A m where
  carrier := Tuple m F
  act := (env A m F).act
  nil := (env A m F).nil
  append := (env A m F).append
  live x s := ∀ {i} (j : Variable F i), Live s (x j)
  keep h rows := fun j => Live.keep (h j) rows
  fix h a hi := by funext i j; exact Live.fix (A := A) (h j) a hi

def valueSpace (A : BinaryFamily) (m : Nat) (i : Kind) : Space A m where
  carrier := Value m i
  act := (MoveEntryOwner.sort A m i).act
  nil := (MoveEntryOwner.sort A m i).nil
  append := (MoveEntryOwner.sort A m i).append
  live x s := Live s x
  keep h rows := Live.keep h rows
  fix h a hi := Live.fix (A := A) h a hi

variable {A : BinaryFamily} {m V : Nat} {X Y : Space A m}

def Space.prod (X Y : Space A m) : Space A m where
  carrier := X.carrier × Y.carrier
  act fs p := (X.act fs p.1,Y.act fs p.2)
  nil p := Prod.ext (X.nil p.1) (Y.nil p.2)
  append gs fs p := Prod.ext (X.append gs fs p.1) (Y.append gs fs p.2)
  live p s := X.live p.1 s ∧ Y.live p.2 s
  keep h rows := ⟨X.keep h.1 rows,Y.keep h.2 rows⟩
  fix h a hi := Prod.ext (X.fix h.1 a hi) (Y.fix h.2 a hi)

structure Sub (X Y : Space A m) where
  run : X.carrier → Y.carrier
  commute : ∀ fs x, run (X.act fs x) = Y.act fs (run x)
  live : ∀ {V : Nat} {x : X.carrier} {s : Base m V}, X.live x s → Y.live (run x) s

def Sub.fst (X Y : Space A m) : Sub (X.prod Y) X :=
  ⟨fun z => z.1,fun _ _ => rfl,fun h => h.1⟩

def Sub.extend (a : Sub X Y) : Sub X (X.prod Y) :=
  ⟨fun x => (x,a.run x),fun fs x => Prod.ext rfl (a.commute fs x),fun h => ⟨h,a.live h⟩⟩

structure Context (X : Space A m) (V : Nat) where
  permit : X.carrier → List Nat → Prop
  later : ∀ x fs gs, permit x fs → permit (X.act gs x) (gs ++ fs)
  replay : ∀ x fs ts, permit x fs → permit (X.act (routed A m fs ts) x) fs
  holds : X.carrier → Base m V → Prop
  keep : ∀ {x s t fs}, X.live x s → holds x s →
    Rows A fs s t V → holds (X.act fs x) t

def Context.empty : Context X V :=
  ⟨fun _ _ => True,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,
    fun _ _ => True,fun _ _ _ => trivial⟩

def Context.reindex (C : Context Y V) (a : Sub X Y) : Context X V where
  permit x := C.permit (a.run x)
  later x fs gs h := by rw [a.commute]; exact C.later _ _ _ h
  replay x fs ts h := by rw [a.commute]; exact C.replay _ _ _ h
  holds x s := C.holds (a.run x) s
  keep ok c rows := by rw [a.commute]; exact C.keep (a.live ok) c rows

end LaverWA0.MoveLive

/-! Open compilation. The captured assignment and the command's
formal stack vary independently. A cut saves the whole stack, including
any earlier result continuation, with one uniform right-hand program. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj)
open MoveEntryReserve (Credit save)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveEntryPort (Rows)
open MoveFundedCutRows (budget)

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}

/-- A signature indexed by the current assignment. -/
structure Family (X : Space A m) where
  run : X.carrier → Ty m
  rank : Nat
  height : ∀ x, (run x).rank = rank
  act : ∀ fs x, (run x).map A fs = run (X.act fs x)

variable {C : Context X V} {Q : Obj m → Obj m → Prop}
  {Γ : List (Family X)} {S T : Family X} {L R : Program} {p d : Op}

def Family.kont (S : Family X) : Family X :=
  ⟨fun x => .kont (S.run x), S.rank+1,fun x => by simp [Ty.rank,S.height],
    fun fs x => congrArg Ty.kont (S.act fs x)⟩

def Family.arr (S T : Family X) : Family X :=
  ⟨fun x => .arr (S.run x) (T.run x), max S.rank (T.rank+1)+1,
    fun x => by simp [Ty.rank,S.height,T.height],
    fun fs x => congrArg₂ Ty.arr (S.act fs x) (T.act fs x)⟩

def Family.pair (S T : Family X) : Family X :=
  ⟨fun x => .pair (S.run x) (T.run x), max S.rank T.rank,
    fun x => by simp [Ty.rank,S.height,T.height],
    fun fs x => congrArg₂ Ty.pair (S.act fs x) (T.act fs x)⟩

def types (x : X.carrier) (Γ : List (Family X)) := Γ.map fun z => z.run x

theorem types_act (x : X.carrier) (Γ : List (Family X)) (fs : List Nat) :
    (types x Γ).map (Ty.map A fs) = types (X.act fs x) Γ := by
  simp [types,List.map_map,Function.comp_def,Family.act]

def Command (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (L : Program) (p : Op) : Prop :=
  ∀ (x : X.carrier) (s : Base m V) (E : Evidence m V) (vs : List Cell),
    Keeps A E → X.live x s → Credit A L s (C.permit x) → C.holds x s →
    Frame E s (types x Γ) vs → Checked A Q E s p vs

abbrev Build (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (S : Family X) (L : Program) (p : Op) :=
  Command Q C (S.kont :: Γ) L p

def Body (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (S : Family X) (L : Program) (p : Op) : Prop :=
  ∀ (x : X.carrier) (s : Base m V) (E : Evidence m V) (vs : List Cell),
    Keeps A E → X.live x s → Credit A L s (C.permit x) → C.holds x s →
    Frame E s (types x Γ) vs →
    ∀ args, Supply E s (S.run x) args → Checked A Q E s p (args ++ vs)

/-- The row comes from the declared type of the function. At every
later call the saved credit has the route required by the context.
The actual operand cells fill just the new formal arguments. -/
theorem saveBody (wide : S.rank ≤ V) (mode : ∀ x, Callable (S.run x))
    (body : Body Q C Γ S R d) (tail : Command Q C (S :: Γ) L p) :
    Command Q C Γ (budget L R) (.alloc d (List.range Γ.length) p) := by
  intro x s E vs keep live money book frame
  let i : Fin (V+1) := ⟨S.rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push⟩ := save money i
  obtain ⟨caps,hits,refs,later⟩ := frame.capture A
  have fetchCaps : fetch vs (List.range Γ.length) = some (cells caps) := by
    have size : Γ.length = vs.length := by simpa [types] using frame.length
    rw [hits,size,fetch_all]
  have rows : Rows A [a] s t V := fun j _ => push.leftRows j
  have fix : X.act [a] x = x := by
    apply X.fix live
    rw [push.critical]
    have positive : 0 < S.rank := (S.height x) ▸ callable_pos (mode x)
    apply s.ordered.monotone
    change min 1 V ≤ S.rank
    exact (Nat.min_le_left 1 V).trans positive
  refine Checked.alloc (S := S.run x) (caps := caps) R push.leftDrop rows (mode x)
    (show i.val = _ from (S.height x).symm) ⟨push.edge,push.low⟩
    (push.saved.change (fun _ _ => trivial)) fetchCaps ?_ ?_ ?_
  · intro z hz
    have cap := keep.move (t := u) (fs := []) (refs z hz) (fun j _ => push.rightRows j)
    rwa [Ty.map_nil] at cap
  · intro gs w image _ G stable captures args input
    have r : Rows A gs s w V := by
      intro j _
      rw [image.row,push.rightRows]
    have restored := later G w gs captures
    rw [types_act] at restored
    rw [S.act] at input
    rw [hits]
    exact body _ w G vs stable (X.keep live r)
      (push.saved.keep image (fun fs => C.later x fs gs)) (C.keep live book r) restored args input
  · intro G stable old ref
    have next := frame.keep keep rows
    have valid := C.keep live book rows
    have here := X.keep live rows
    rw [types_act,fix] at next
    rw [fix] at valid here
    exact tail x t G _ stable here push.running valid (.cons ref (next.mono old))

/-- Right code is certified before the left has delivered any result. -/
theorem bind (wide : S.rank+1 ≤ V) (left : Build Q C Γ S L p)
    (right : Command Q C (S :: Γ) R d) :
    Command Q C Γ (budget L R) (.alloc d (List.range Γ.length) p) := by
  refine saveBody (S := S.kont) wide (fun _ => trivial) ?_ left
  intro x s E vs keep live paid book frame args input
  change Supply E s (.kont (S.run x)) args at input
  cases input with
  | ret ref => exact right x s E _ keep live paid book (.cons ref frame)

/-- This is the exact initial judgment consumed by the signed tester. -/
theorem emptyBuild {s : Base m V} (x : X.carrier) (live : X.live x s)
    (d : Build Q (Context.empty (V := V)) [] S L p) :
    Produces A Q s (S.run x) L p := by
  intro E k keep money caller
  exact d x s E [k] keep live money trivial (.cons caller .nil)

end LaverWA0.MoveLive

/-! Stack layouts for the propositional rules. The code for each
premise is used unchanged under a saved continuation. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj)
open MoveEntryReserve (idle)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop}
    {Γ : List (Family X)} {S T : Family X} {L R : Program} {p d : Op}

theorem Build.weaken (T : Family X) (h : Build Q C Γ S L p) :
    Build Q C (T :: Γ) S L (.shuffle [0] 2 p) := by
  intro x s E xs keep live paid ctx input
  obtain ⟨k,_,rfl,caller,tail⟩ := Frame.uncons input
  obtain ⟨v,vs,rfl,_,rest⟩ := Frame.uncons tail
  exact Checked.shuffle (ys := [k]) rfl
    (h x s E (k::vs) keep live paid ctx (.cons caller rest))

def bindCode (n : Nat) (p d : Op) := Op.alloc d (List.range n) p
def skip (p : Op) := Op.shuffle [0] 2 p

theorem useAt {n : Nat} (hit : Γ[n]? = some S) :
    Build Q C Γ S idle (.call 0 [n+1]) := by
  intro x s E xs _ _ _ _ input
  obtain ⟨k,vs,rfl,caller,tail⟩ := Frame.uncons input
  have lookup : ∀ (Ts : List (Ty m)) (ws : List Cell), Frame E s Ts ws →
      ∀ j : Nat, Ts[j]? = some (S.run x) → ∃ v, ws[j]? = some v ∧ E s (S.run x) v := by
    intro Ts ws typed
    induction typed with
    | nil => simp
    | cons head _ ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst_vars
        exact ⟨_,rfl,head⟩
      | succ j => exact ih j hj
  obtain ⟨v,hv,ref⟩ := lookup _ _ tail n (by simp [hit])
  refine Checked.call (args := [v]) rfl ?_ caller (.ret ref)
  simp [fetch,hv]

def lambda (n : Nat) (p : Op) :=
  Op.alloc (.shuffle [1,0] 3 p) (List.range (n+1)) (.call 1 [0])

theorem impI (wide : (S.arr T).rank ≤ V) (child : Build Q C (S :: Γ) T L p) :
    Build Q C Γ (S.arr T) (budget idle L) (lambda Γ.length p) := by
  refine saveBody (S := S.arr T) (Γ := (S.arr T).kont :: Γ) wide (fun _ => trivial) ?_ ?_
  · intro x s E xs keep live paid ctx frame args input
    obtain ⟨_,vs,rfl,_,rest⟩ := Frame.uncons frame
    change Supply E s (.arr (S.run x) (T.run x)) args at input
    cases input with
    | @imp _ _ v k ref caller =>
      exact Checked.shuffle (ys := [k,v]) rfl
        (child x s E (k::v::vs) keep live paid ctx (.cons caller (.cons ref rest)))
  · intro x s E xs _ _ _ _ frame
    obtain ⟨_,_,rfl,fn,tail⟩ := Frame.uncons frame
    obtain ⟨_,_,rfl,caller,_⟩ := Frame.uncons tail
    exact Checked.call rfl rfl caller (.ret fn)

def twoCuts (n : Nat) (p d tail : Op) :=
  bindCode (n+1) (skip p) (bindCode (n+2) (skip (skip d)) tail)

theorem impE (wide : (S.arr T).rank + 1 ≤ V)
    (fn : Build Q C Γ (S.arr T) L p) (arg : Build Q C Γ S R d) :
    Build Q C Γ T (budget L (budget R idle)) (twoCuts Γ.length p d (.call 1 [0,2])) := by
  have low : S.rank + 1 ≤ V := by
    change max S.rank (T.rank+1)+1+1 ≤ V at wide
    omega
  refine bind wide (fn.weaken T.kont) (bind low ((arg.weaken T.kont).weaken _) ?_)
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,ref,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,f,r⟩ := Frame.uncons g
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons r
  exact Checked.call rfl rfl f (.imp ref k)

theorem andI (wide : (S.pair T).rank + 1 ≤ V)
    (left : Build Q C Γ S L p) (right : Build Q C Γ T R d) :
    Build Q C Γ (S.pair T) (budget L (budget R idle))
      (twoCuts Γ.length p d (.shuffle [1,0] 2 (.join (.call 1 [0])))) := by
  change max S.rank T.rank + 1 ≤ V at wide
  let k := (S.pair T).kont
  refine bind (S := S) (by omega) (left.weaken k)
    (bind (S := T) (by omega) ((right.weaken k).weaken S) ?_)
  intro x s E xs _ _ _ _ frame
  obtain ⟨v,_,rfl,hv,g⟩ := Frame.uncons frame
  obtain ⟨u,_,rfl,hu,r⟩ := Frame.uncons g
  obtain ⟨c,vs,rfl,caller,_⟩ := Frame.uncons r
  refine Checked.shuffle (ys := [u,v]) rfl (Checked.join (xs := c::vs) hu hv ?_)
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem andL (wide : (S.pair T).rank + 1 ≤ V) (both : Build Q C Γ (S.pair T) L p) :
    Build Q C Γ S (budget L idle) (bindCode (Γ.length+1) (skip p) (.fields (.call 2 [0]))) := by
  refine bind wide (both.weaken S.kont) ?_
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,pr,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons g
  refine Checked.fields pr ?_
  intro G _ old _ _ h _
  exact Checked.call rfl rfl (old _ _ _ k) (.ret h)

theorem andR (wide : (S.pair T).rank + 1 ≤ V) (both : Build Q C Γ (S.pair T) L p) :
    Build Q C Γ T (budget L idle) (bindCode (Γ.length+1) (skip p) (.fields (.call 2 [1]))) := by
  refine bind wide (both.weaken T.kont) ?_
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,pr,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons g
  refine Checked.fields pr ?_
  intro G _ old _ _ _ h
  exact Checked.call rfl rfl (old _ _ _ k) (.ret h)

/-- A negative proof is precisely a saved body expecting a positive
argument. Classical elimination reuses the supplied result slot. -/
theorem negI (wide : S.rank + 1 ≤ V) (child : Command Q C (S :: Γ) L p) :
    Build Q C Γ S.kont (budget idle L)
      (.alloc (skip p) (List.range (Γ.length+1)) (.call 1 [0])) := by
  refine saveBody (S := S.kont) (Γ := S.kont.kont :: Γ) wide (fun _ => trivial) ?_ ?_
  · intro x s E xs keep live paid ctx frame args input
    obtain ⟨_,vs,rfl,_,rest⟩ := Frame.uncons frame
    change Supply E s (.kont (S.run x)) args at input
    cases input with
    | @ret _ v ref =>
      exact Checked.shuffle (ys := [v]) rfl
        (child x s E (v::vs) keep live paid ctx (.cons ref rest))
  · intro x s E xs _ _ _ _ frame
    obtain ⟨_,_,rfl,fn,tail⟩ := Frame.uncons frame
    obtain ⟨_,_,rfl,caller,_⟩ := Frame.uncons tail
    exact Checked.call rfl rfl caller (.ret fn)

end LaverWA0.MoveLive

/-! Package the three declaration operations into the actual
biconditional expected by the scoped descriptor rule. Each implication
takes one formal argument. The forward direction uses its receipt twice,
and the reverse direction uses both projections of the same input. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj)
open MoveEntryReserve (idle)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop}
    {Γ : List (Family X)} {S M G D : Family X} {L R P : Program} {l r p : Op}

/-- Discard unused hypotheses while preserving the precise result
continuation supplied by the caller. -/
theorem buildOfProduces
    (producer : ∀ (x : X.carrier) (s : Base m V), X.live x s →
      C.holds x s → Produces A Q s (S.run x) L p) :
    Build Q C Γ S L (.shuffle [0] (Γ.length+1) p) := by
  intro x s E xs keep live paid book frame
  have size : Γ.length + 1 = xs.length := by simpa [types] using frame.length
  obtain ⟨k,vs,rfl,caller,_⟩ := frame.uncons
  refine Checked.shuffle (ys := [k]) rfl ?_
  rw [size,List.drop_length,List.append_nil]
  exact producer x s live book E k keep (paid.change (fun _ _ => trivial)) caller

private def combine (L R : Program) := budget L (budget R idle)
private def applyCode (n : Nat) (p d : Op) := twoCuts n p d (.call 1 [0,2])
private def pairCode (n : Nat) (p d : Op) :=
  twoCuts n p d (.shuffle [1,0] 2 (.join (.call 1 [0])))

/-- The allocation profile contains no run-time identifiers. -/
def guardedProfile (L R P : Program) : Program :=
  let forward := combine (combine L idle) (combine R idle)
  let projection := budget idle idle
  let reverse := combine (combine P projection) projection
  combine (budget idle forward) (budget idle reverse)

def guardedCode (n : Nat) (l r p : Op) : Op :=
  let arg := Op.call 0 [1]
  let forward := pairCode (n+1) (applyCode (n+1) (skip l) arg) (applyCode (n+1) (skip r) arg)
  let part (j : Nat) := bindCode (n+2) (skip arg) (.fields (.call 2 [j]))
  let reverse := applyCode (n+1) (applyCode (n+1) (skip p) (part 0)) (part 1)
  pairCode n (lambda n forward) (lambda n reverse)

/-- The proof uses only ordinary implication, conjunction and lookup.
The code and profile are determined before assigning any of M, G, D. -/
theorem guardedIff (mr : M.rank = 0) (gr : G.rank = 0) (wide : D.rank + 6 ≤ V)
    (guard : Build Q C Γ (M.arr G) L l)
    (openField : Build Q C Γ (M.arr D) R r)
    (issue : Build Q C Γ (G.arr (D.arr M)) P p) :
    Build Q C Γ ((M.arr (G.pair D)).pair ((G.pair D).arr M))
      (guardedProfile L R P) (guardedCode Γ.length l r p) := by
  have member : Build Q C (M :: Γ) M idle (.call 0 [1]) := useAt (n := 0) rfl
  have pair : Build Q C (G.pair D :: Γ) (G.pair D) idle (.call 0 [1]) := useAt (n := 0) rfl
  have projection : (G.pair D).rank + 1 ≤ V := by simp only [Family.pair]; omega
  have mark := impE (by simp only [Family.arr]; omega) (guard.weaken M) member
  have field := impE (by simp only [Family.arr]; omega) (openField.weaken M) member
  have forward := impI (by simp only [Family.arr,Family.pair]; omega) (andI projection mark field)
  have applied := impE (by simp only [Family.arr]; omega)
    (issue.weaken (G.pair D)) (andL projection pair)
  have back := impE (by simp only [Family.arr]; omega) applied (andR projection pair)
  have reverse := impI (by simp only [Family.arr,Family.pair]; omega) back
  exact andI (by simp only [Family.arr,Family.pair]; omega) forward reverse

def lawProfile : Program :=
  guardedProfile (budget idle idle) (budget idle idle) (budget idle guardProfile)

def lawCode (n : Nat) : Op :=
  let adapt (d : Op) := Op.shuffle [0] (n+1) (give d)
  guardedCode n (adapt project) (adapt (.unpack 0 1)) (adapt saveGuard)

/-- Identify the owner and subject at the current entry. The three
programs in Laws are uniform even if a later call chooses a new subject. -/
theorem buildLaws (mr : M.rank = 0) (gr : G.rank = 0) (wide : D.rank + 6 ≤ V)
    (available : ∀ (x : X.carrier) (s : Base m V), X.live x s →
      C.holds x s → ∃ u c, M.run x = .mem u c ∧ G.run x = .small u c ∧ Laws A Q s u c (D.run x)) :
    Build Q C Γ ((M.arr (G.pair D)).pair ((G.pair D).arr M)) lawProfile (lawCode Γ.length) := by
  refine guardedIff (L := budget idle idle) (R := budget idle idle) (P := budget idle guardProfile)
    (l := .shuffle [0] (Γ.length+1) (give project))
    (r := .shuffle [0] (Γ.length+1) (give (.unpack 0 1)))
    (p := .shuffle [0] (Γ.length+1) (give saveGuard))
    mr gr wide (buildOfProduces ?_) (buildOfProduces ?_) (buildOfProduces ?_)
  · intro x s live ctx
    obtain ⟨u,c,em,eg,law⟩ := available x s live ctx
    simpa only [Family.arr,em,eg] using law.1
  · intro x s live ctx
    obtain ⟨u,c,em,_,law⟩ := available x s live ctx
    simpa only [Family.arr,em] using law.2.1
  · intro x s live ctx
    obtain ⟨u,c,em,eg,law⟩ := available x s live ctx
    simpa only [Family.arr,em,eg] using law.2.2

end LaverWA0.MoveLive

/-! A binder saves only the current frame and a finite formula template.
The actual argument or witness is supplied at the later invocation and
needs to be live in that world, with no preimage at the original site. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple)
open MoveEntryReserve (idle)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

variable {A : BinaryFamily} {m V : Nat} {X Y : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop} {Γ : List (Family X)}
    {B F : Ctx} {L R : Program} {d e : Op}

def Family.reindex (S : Family X) (f : Sub Y X) : Family Y :=
  ⟨fun y => S.run (f.run y),S.rank,fun _ => S.height _,fun fs y => by
    rw [f.commute,S.act]⟩

theorem types_reindex (Γ : List (Family X)) (f : Sub Y X) (y : Y.carrier) :
    types y (Γ.map fun z => z.reindex f) = types (f.run y) Γ := by
  simp [types,Function.comp_def,Family.reindex]

def Family.all (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family X :=
  ⟨fun x => .all i p (β.run x) (σ.run x),formulaRank p + 2,fun _ => rfl,fun fs x => by
    rw [Ty.map,β.commute,σ.commute]
    rfl⟩

def Family.someValue (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family X :=
  ⟨fun x => .someValue i p (β.run x) (σ.run x),max (sortRank i) (formulaRank p),fun _ => rfl,fun fs x => by
    rw [Ty.map,β.commute,σ.commute]
    rfl⟩

def Family.bound (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family (X.prod (valueSpace A m i)) :=
  ⟨fun z => read p (cons z.2 (β.run z.1)) (σ.run z.1),formulaRank p,fun _ => read_rank ..,
    fun fs z => by
      refine (read_map A fs p (cons z.2 (β.run z.1)) (σ.run z.1)).trans ?_
      apply congrArg₂ (fun (b : Tuple m (i::B)) (f : Tuple m F) => read p b f)
      · refine (cons_map A fs z.2 (β.run z.1)).trans ?_
        exact congrArg (@cons m B i (MoveEntryOwner.rename A fs z.2))
          (β.commute fs z.1).symm
      · exact (σ.commute fs z.1).symm⟩

def Family.instanceAt (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) (a : Sub X (valueSpace A m i)) : Family X :=
  (Family.bound i p β σ).reindex a.extend

variable {i : Kind} {p : Formula language (i::B) F}
    {β : Sub X (tupleSpace A m B)} {σ : Sub X (tupleSpace A m F)}

/-- Save one universal body with its numerical, raw or class argument
formal. The call drops the captured result continuation and keeps the
fresh one supplied by the actual specialisation. -/
theorem allI (wide : formulaRank p + 2 ≤ V)
    (body : Build Q (C.reindex (.fst X (valueSpace A m i)))
      (Γ.map fun z => z.reindex (.fst X (valueSpace A m i))) (Family.bound i p β σ) L d) :
    Build Q C Γ (Family.all i p β σ) (budget idle L)
      (.alloc (.shuffle [0] 2 d) (List.range (Γ.length + 1)) (.call 1 [0])) := by
  refine saveBody (S := Family.all i p β σ) wide (fun _ => trivial) ?_ ?_
  · intro x s E vs keep live paid book frame args inputs
    obtain ⟨k,rest,rfl,_,old⟩ := frame.uncons
    change Supply E s (.all i p (β.run x) (σ.run x)) args at inputs
    obtain ⟨y,f,rfl,good,caller⟩ := inputs.universal
    have restored : Frame E s
        (types (X := X.prod (valueSpace A m i)) (x,y)
          (Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))) rest := by
      erw [types_reindex]
      exact old
    refine Checked.shuffle (ys := [f]) rfl ?_
    exact body (x,y) s E (f :: rest) keep ⟨live,good⟩ paid book (.cons caller restored)
  · intro x s E vs _ _ _ _ frame
    obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
    obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
    exact Checked.call rfl rfl caller (.ret proof)

/-- Ask for the live argument computed by the current assignment after
the left producer returns. -/
theorem allE (wide : formulaRank p + 3 ≤ V) (a : Sub X (valueSpace A m i))
    (left : Build Q C ((Family.instanceAt i p β σ a).kont :: Γ)
      (Family.all i p β σ) L d) :
    Build Q C Γ (Family.instanceAt i p β σ a) (budget L idle)
      (.alloc (.call 0 [1]) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.all i p β σ) wide left ?_
  intro x s E vs _ live _ _ frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  exact Checked.call rfl rfl proof (.spec (a.run x) (a.live live) caller)

/-- Pair the witness with its actual proof and pass the new cell to
the continuation already captured by bind. -/
theorem existsI (wide : formulaRank p + 1 ≤ V) (a : Sub X (valueSpace A m i))
    (left : Build Q C ((Family.someValue i p β σ).kont :: Γ)
      (Family.instanceAt i p β σ a) L d) :
    Build Q C Γ (Family.someValue i p β σ) (budget L idle)
      (.alloc (.wrap (.call 1 [0])) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.instanceAt i p β σ a) wide left ?_
  intro x s E vs _ live _ _ frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  refine Checked.wrap (p := p) (β := β.run x) (σ := σ.run x) (a.run x)
    (a.live live) proof ?_
  intro G _ old witness
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret witness)

/-- Opening the actual witness provides the extended assignment and
evidence together. The child sees the result caller before the new
hypothesis, exactly as required by the open judgment. -/
theorem existsE {T : Family X} (wide : max (sortRank i) (formulaRank p) + 1 ≤ V)
    (left : Build Q C (T.kont :: Γ) (Family.someValue i p β σ) L d)
    (body : Build Q (C.reindex (.fst X (valueSpace A m i)))
      (Family.bound i p β σ :: Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))
      (T.reindex (.fst X (valueSpace A m i))) R e) :
    Build Q C Γ T (budget L R)
      (.alloc (.openWitness (.shuffle [1,0] 2 e)) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.someValue i p β σ) wide left ?_
  intro x s E vs _ live paid book frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,rest,rfl,caller,outer⟩ := tail.uncons
  refine Checked.openWitness (p := p) (β := β.run x) (σ := σ.run x) proof ?_
  intro G keep old y w good arg
  have restored : Frame G s
      (types (X := X.prod (valueSpace A m i)) (x,y)
        (Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))) rest := by
    erw [types_reindex]
    exact outer.mono old
  refine Checked.shuffle (ys := [k,w]) rfl ?_
  exact body (x,y) s G (k :: w :: rest) keep ⟨live,good⟩ paid book
    (.cons (old _ _ _ caller) (.cons arg restored))

end LaverWA0.MoveLive

/-! Read the actual hypotheses and conclusion of a scoped proof in one
assignment. The choice of code and reserve is outside every quantifier
over tables, widths, hypotheses and future callers. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)
open MoveEntryReserve (idle)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

abbrev space (m : Nat) (F : Ctx) := tupleSpace WA0Beeper.tables m F

structure Meaning where
  context : ∀ {F : Ctx}, Book F → ∀ m V, Context (space m F) V
  emptyBook : ∀ m V, context (F := []) [] m V = Context.empty

variable {M : Meaning} {F : Ctx} {K : Book F} {Γ : Assumptions F} {p q : Form F}

def atForm (m : Nat) (p : Form F) : Family (space m F) where
  run x := read p (empty m) x
  rank := formulaRank p
  height x := read_rank ..
  act fs x := by
    refine (read_map WA0Beeper.tables fs p (empty m) x).trans ?_
    have same : Eq (α := Tuple m []) ((space m []).act fs (empty m)) (empty m) := by
      funext _ j; cases j
    exact congrArg (fun t : Tuple m [] => read p t ((space m F).act fs x)) same

abbrev stack (m : Nat) (Γ : Assumptions F) := Γ.map (atForm m)

def Open (M : Meaning) (K : Book F) (Γ : Assumptions F) (p : Form F) : Prop :=
  ∃ (r : Nat) (L : Program) (code : Op), ∀ m V, r ≤ V →
    Build (fun _ _ => False) (M.context K m V) (stack m Γ) (atForm m p) L code

theorem closed {p : Sentence language} (proof : Open M [] [] p) : ClosedProducer p := by
  obtain ⟨r,L,code,run⟩ := proof
  refine ⟨r,L,code,?_⟩
  intro m s
  have d := run m r le_rfl
  rw [M.emptyBook] at d
  let x : (space m []).carrier := fun {_} j => nomatch j
  have start : (space m []).live x s := fun {_} j => nomatch j
  exact emptyBuild (s := s) (S := atForm m p) (@x) (@start) d

theorem hypothesis (h : p ∈ Γ) : Open M K Γ p := by
  obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp h
  exact ⟨0,idle,.call 0 [i+1],fun _ _ _ => useAt (by simp [stack,eq])⟩

theorem arrowIn (h : Open M K (p::Γ) q) : Open M K Γ (.imp p q) := by
  obtain ⟨r,L,code,d⟩ := h
  refine ⟨max r (formulaRank (.imp p q)),budget idle L,lambda Γ.length code,?_⟩
  intro m V wide
  have h := impI (S := atForm m p) (T := atForm m q) (Γ := stack m Γ)
    ((Nat.le_max_right ..).trans wide) (d m V ((Nat.le_max_left ..).trans wide))
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at h
  exact h

theorem arrowOut (f : Open M K Γ (.imp p q)) (h : Open M K Γ p) : Open M K Γ q := by
  obtain ⟨r,L,l,d⟩ := f
  obtain ⟨s,R,k,e⟩ := h
  refine ⟨max (max r s) (formulaRank (.imp p q)+1),budget L (budget R idle),
    twoCuts Γ.length l k (.call 1 [0,2]),?_⟩
  intro m V wide
  have out := impE (S := atForm m p) (T := atForm m q)
    ((Nat.le_max_right ..).trans wide) (d m V (by omega)) (e m V (by omega))
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  exact out

theorem pairIn (h : Open M K Γ p) (g : Open M K Γ q) : Open M K Γ (.conj p q) := by
  obtain ⟨r,L,l,d⟩ := h
  obtain ⟨s,R,k,e⟩ := g
  refine ⟨max (max r s) (formulaRank (.conj p q)+1),budget L (budget R idle),
    twoCuts Γ.length l k (.shuffle [1,0] 2 (.join (.call 1 [0]))),?_⟩
  intro m V wide
  have out := andI (S := atForm m p) (T := atForm m q)
    ((Nat.le_max_right ..).trans wide) (d m V (by omega)) (e m V (by omega))
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  exact out

theorem pairOut (h : Open M K Γ (.conj p q)) : Open M K Γ p ∧ Open M K Γ q := by
  obtain ⟨r,L,l,d⟩ := h
  constructor
  · refine ⟨max r (formulaRank (.conj p q)+1),budget L idle,
      bindCode (Γ.length+1) (skip l) (.fields (.call 2 [0])),?_⟩
    intro m V wide
    have out := andL (S := atForm m p) (T := atForm m q)
      ((Nat.le_max_right ..).trans wide) (d m V (by omega))
    rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
    exact out
  · refine ⟨max r (formulaRank (.conj p q)+1),budget L idle,
      bindCode (Γ.length+1) (skip l) (.fields (.call 2 [1])),?_⟩
    intro m V wide
    have out := andR (S := atForm m p) (T := atForm m q)
      ((Nat.le_max_right ..).trans wide) (d m V (by omega))
    rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
    exact out

theorem iffPair : Open M K Γ (.iff p q) ↔ Open M K Γ ((p.imp q).conj (q.imp p)) :=
  Iff.rfl

end LaverWA0.MoveLive.Source
