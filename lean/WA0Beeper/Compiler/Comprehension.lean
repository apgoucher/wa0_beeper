import WA0Beeper.Compiler.Induction

/-! Reduce the quantified class schema to one pair of methods in a
future frame. The caller chooses its subject after the class is saved.
No smallness proof relative to the class is among the inputs. -/
namespace LaverWA0.MoveLive.Source.ClassPoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple Obj Within env rename)
open MoveEntryReserve (Paid idle save)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

local notation "tab" => WA0Beeper.tables
variable {F : Ctx} {m V : Nat} {s : Base m V} {L : Program} {code : Op}

abbrev bind (F : Ctx) := Item1Comprehension.bindings (σ := language) Kind.raw Kind.cls F

def atom (F : Ctx) : Formula language [.raw,.cls] F :=
  .rel .belongs (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil))

def point (D : Form (.raw::F)) : Formula language [.raw,.cls] F :=
  .iff (atom F) (D.substitute (bind F))

def instanceOf (D : Form (.raw::F)) : Form F :=
  .existsE .cls (.forallE .raw (point D))

def methods (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (x : Obj m) : Ty m :=
  let receipt := read (atom F) (cons x (cons C (empty m))) σ
  let field := read D (empty m) (cons x σ)
  .pair (.arr receipt field) (.arr field receipt)

theorem pointAt (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (x : Obj m) :
    Conv tab (read (point D) (cons x (cons C (empty m))) σ) (methods D σ C x) := by
  have field : Conv tab (read (D.substitute (bind F)) (cons x (cons C (empty m))) σ)
      (read D (empty m) (cons x σ)) :=
    read_subst tab D (bind F) (clear_all _) (Env.ext (fun i => nomatch i)
      (fun i => by cases i <;> rfl))
  exact .pair (.arr .same field) (.arr field .same)

/-- The same class and the same code are used at every later call.
Only the subject and the caller are new. -/
def Ready (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (s : Base m V)
    (L : Program) (code : Op) : Prop :=
  ∀ fs (w : Base m V), Rows tab fs s w V → ∀ x : Obj m, Within (w.coords 0) x →
    Produces tab (fun _ _ => False) w
      (methods D ((space m F).act fs σ) (rename tab fs C) x) L code

/-- The choice of a class may depend on the incoming world, which
already supplies the reserve for the enclosing instruction. -/
def Fresh (D : Form (.raw::F)) : Prop :=
  ∃ (r : Nat) (P L : Program) (code : Op), ∀ m V, r ≤ V → ∀ (σ : Tuple m F) (s : Base m V),
    (space m F).live σ s → Paid tab P s →
    ∃ (fs : List Nat) (t : Base m V) (C : Value m .cls),
      t.budget < s.budget ∧ Rows tab fs s t V ∧ Live t C ∧
      Paid tab (budget idle L) t ∧ Ready D ((space m F).act fs σ) C t L code

private theorem serve {D : Form (.raw::F)} {σ : Tuple m F} {C : Value m .cls}
    (ready : Ready D σ C s L code) {u : Base m V} (rows : ∀ i, u.coords i = s.coords i) :
    Implements tab (fun _ _ => False) u (.all .raw (point D) (cons C (empty m)) σ) L code [] := by
  intro fs w image paid G keep _ args given
  simp only [Ty.map] at given
  obtain ⟨x,k,rfl,live,caller⟩ := given.universal
  have vacant : Eq (α := Tuple m []) ((env tab m []).act fs (empty m)) (empty m) := by
    funext i j; cases j
  have eq := cons_map tab fs C (empty m)
  rw [vacant] at eq
  rw [eq] at caller
  have step : Rows tab fs s w V := by
    intro i _
    rw [image.row,rows]
  exact ready fs w step x live G k keep paid
    (keep.convert caller (.kont (pointAt D _ _ x)))

private def offer (code : Op) := Op.alloc code [] (.wrap (.call 1 [0]))

private theorem packageAt {D : Form (.raw::F)} {σ : Tuple m F} {C : Value m .cls}
    (wide : formulaRank (point D) + 2 ≤ V) (live : (space m F).live σ s)
    (here : Live s C) (ready : Ready D σ C s L code) :
    Produces tab (fun _ _ => False) s (read (instanceOf D) (empty m) σ)
      (budget idle L) (offer code) := by
  intro E k keep paid caller
  let j : Fin (V+1) := ⟨_,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push⟩ := save paid j
  refine allocate (T := .all .raw (point D) (cons C (empty m)) σ) (caps := [])
    keep push rfl trivial rfl (fun _ h => nomatch h) (serve ready push.rightRows) ?_
  intro G stable old law
  have moved := stable.move (t := t) (fs := [a]) (old _ _ _ caller)
    (fun i _ => push.leftRows i)
  have upper : (s.coords (high V)).val ≤ WA0Beeper.FiniteTable.signature m a := by
    rw [push.critical]
    exact s.ordered.monotone (show high V ≤ j from
      Fin.le_def.mpr (by change min 1 V ≤ formulaRank (point D) + 2; omega))
  have fixed := (space m F).fix live a upper
  have vacant : Eq (α := Tuple m []) ((env tab m []).act [a] (empty m)) (empty m) := by
    funext i l; cases l
  change G t (.kont (.someValue .cls (.forallE .raw (point D))
    ((env tab m []).act [a] (empty m)) ((space m F).act [a] σ))) k at moved
  rw [fixed,vacant] at moved
  have later := Live.keep here (show Rows tab [a] s t V from fun i _ => push.leftRows i)
  rw [Live.fix (A := tab) here a upper] at later
  refine Checked.wrap (p := .forallE .raw (point D)) (β := empty m) (σ := σ) C later law ?_
  intro H _ retained value
  exact Checked.call rfl rfl (retained _ _ _ moved) (.ret value)

theorem instanceOpen {D : Form (.raw::F)} (h : Fresh D) :
    Open declarations [] [] (instanceOf D) := by
  obtain ⟨r,P,L,d,choose⟩ := h
  refine ⟨max r (formulaRank (point D)+2),P,.shuffle [0] 1 (.declare (offer d)),?_⟩
  intro m V wide
  apply buildOfProduces
  intro σ s live _ E k keep paid caller
  obtain ⟨fs,t,C,drop,rows,here,money,ready⟩ := choose m V (by omega) σ s live paid
  apply Checked.advance drop
  have moved := keep.move (t := t) (fs := fs) caller
    (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
  have eq := (atForm m (instanceOf D)).act fs σ
  change E t (.kont (((atForm m (instanceOf D)).run σ).map tab fs)) k at moved
  rw [eq] at moved
  exact packageAt (by omega) ((space m F).keep live rows) here ready E k keep money moved

theorem closeAll : {F : Ctx} → (p : Form F) → Open declarations [] [] p →
    Open declarations [] [] (Metatheory.Formula.forall_close p)
  | [], _, d => d
  | _::_, p, d => closeAll (p.forallFreeTop _) (universalIn declarations_lift d)

theorem leafOfFresh (h : ∀ {F : Ctx} (D : Form (.raw::F)), Fresh D) : ClassLeaf :=
  fun {_} D => closeAll (instanceOf D) (instanceOpen (h D))

end LaverWA0.MoveLive.Source.ClassPoint

/-! Class comprehension. The owner carries the formula and its assignment.
The class law saves two methods. Only the packing method receives evidence
for the defining formula, and opening a receipt returns that same field. -/
namespace LaverWA0.MoveLive.Source.ClassPoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (signature fixes_below_signature)
open MoveEntryOwner (Tuple Obj Within env rename)
open MoveEntryReserve (idle save)
open MoveEntryDecoder (VectorAt moved allocation)
open MoveFundedCutRows (budget)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {m V : Nat} {s t : Base m V} {q : VectorAt m V}
  {D : Desc F} {σ : Tuple m F} {a : Nat} {x : Obj m}

private theorem ownerUnder {fs : List Nat}
    (owner : Within (s.coords (high V)) (classKey q D σ)) (rows : Rows tab fs s t V) :
    Within (t.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := by
  have h : Live t (rename tab fs (classKey q D σ)) := fun {_} j =>
    Live.keep (s := s) (x := classKey q D σ) (@owner) rows j
  rw [classKey_map] at h
  exact @h

private theorem openBody (x : Obj m) (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) :
    Implements tab (fun _ _ => False) s
      (.arr (.bel x (classKey q D σ)) (payload D σ x)) idle (.unpack 0 1) [] := by
  intro fs w image _ G _ _ args inputs
  have handle := key.keep (fs := fs) (t := w) (fun j _ => image.row j)
  have here : Within (w.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := fun {_} j =>
    ownerUnder (fs := fs) (t := w) (σ := σ) (D := D) (@owner) (fun l _ => image.row l) j
  simp only [Ty.map,payload_map,classKey_map] at inputs
  cases inputs with
  | imp receipt caller => exact Checked.unpackClass rfl rfl handle (@here) receipt caller

private theorem closeBody (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) (live : Within (s.coords 0) x) :
    Implements tab (fun _ _ => False) s
      (.arr (payload D σ x) (.bel x (classKey q D σ))) issueProfile issueCode [] := by
  intro fs w image paid G keep _ args inputs
  have handle := key.keep (fs := fs) (t := w) (fun j _ => image.row j)
  have here : Within (w.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := fun {_} j =>
    ownerUnder (fs := fs) (t := w) (σ := σ) (D := D) (@owner) (fun l _ => image.row l) j
  have subject := atImage live image
  simp only [Ty.map,payload_map,classKey_map] at inputs
  cases inputs with
  | imp field caller =>
    obtain ⟨t,u,f,push⟩ := save paid (high V)
    refine Checked.packClass rfl field handle (@here) subject push ?_
    intro H _ old token
    have k := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    simp only [Ty.map,subject.fix (A := tab) f (lower push),
      here.fix (A := tab) f push.critical.ge] at k
    exact Checked.call rfl rfl (old _ _ _ k) (.ret token)

private theorem fieldFixed (owner : Within (s.coords (high V)) (classKey q D σ))
    (live : Within (s.coords 0) x) (f : Nat) (hi : (s.coords (high V)).val ≤ signature m f) :
    (payload D σ x).map tab [f] = payload D σ x := by
  have scope := (classKey_live (D := D) (σ := σ) (q := q)).mp (@owner)
  have low : (s.coords 0).val ≤ signature m f :=
    Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
  have limit : (q (high V)).val ≤ signature m f :=
    Nat.le_trans (scope.1 (high V)).le hi
  rw [payload_map tab [f] D σ x, live.fix f low]
  exact congrArg (fun τ : Tuple m F => payload D τ x)
    (show Eq (α := Tuple m F) ((env tab m F).act [f] σ) σ by
      funext i j
      exact (scope.2 j).fix f limit)

private def methodsCode : Op :=
  .alloc issueCode [] (.alloc (.unpack 0 1) [] (.join (.call 1 [0])))

private def methodsPlan := budget (budget idle idle) issueProfile

/-- In the first saved frame the subject is already known and the
field is a future argument. The second saved frame will receive a
receipt from an arbitrary subsequent computation. -/
private theorem produceMethods (wide : formulaRank D + 3 ≤ V)
    (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) (live : Within (s.coords 0) x) :
    Produces tab (fun _ _ => False) s
      (.pair (.arr (.bel x (classKey q D σ)) (payload D σ x))
        (.arr (payload D σ x) (.bel x (classKey q D σ)))) methodsPlan methodsCode := by
  intro E k keep paid caller
  let back := Ty.arr (payload D σ x) (.bel x (classKey q D σ))
  let fore := Ty.arr (.bel x (classKey q D σ)) (payload D σ x)
  have first : (high V).val < back.rank ∧ back.rank ≤ V := by
    simp only [back,Ty.rank,payload_rank D σ x,high]
    omega
  have second : (high V).val < fore.rank ∧ fore.rank ≤ V := by
    simp only [fore,Ty.rank,payload_rank D σ x,high]
    omega
  let i : Fin (V+1) := ⟨back.rank,Nat.lt_succ_of_le first.2⟩
  let j : Fin (V+1) := ⟨fore.rank,Nat.lt_succ_of_le second.2⟩
  obtain ⟨t,u,f,push⟩ := save paid i
  have hi : high V < i := Fin.lt_def.mpr first.1
  have upper : (s.coords (high V)).val ≤ signature m f := by
    rw [push.critical]
    exact s.ordered.monotone hi.le
  have k' := keep.move (t := t) (fs := [f]) caller (fun l _ => push.leftRows l)
  simp only [Ty.map,fieldFixed (σ := σ) (D := D) (@owner) live f upper,live.fix (A := tab) f (lower push),
    owner.fix (A := tab) f upper] at k'
  have stored := key.keep (t := u) (fs := []) (fun l _ => push.rightRows l)
  have ownU : Within (u.coords (high V)) (classKey q D σ) := by
    rw [push.rightRows]; exact owner
  have liveU : Within (u.coords 0) x := by rw [push.rightRows]; exact live
  refine allocate (T := back) (caps := []) keep push rfl trivial rfl (fun _ h => nomatch h)
    (closeBody (D := D) (σ := σ) stored ownU liveU) ?_
  intro G stable old pack
  have handle := key.keep (t := t) (fs := [f]) (fun l _ => push.leftRows l)
  have eq : moved tab [f] q = q := funext fun l =>
    Fin.ext (fixes_below_signature tab m f _
      (Nat.lt_of_lt_of_le (((classKey_live (D := D) (σ := σ) (q := q)).mp (@owner)).1 l) upper))
  rw [eq] at handle
  have ownT : Within (t.coords (high V)) (classKey q D σ) := by
    rw [push.low _ hi,push.rightRows]; exact owner
  have liveT := after push live
  obtain ⟨w,v,g,next⟩ := save push.running j
  have upper' : (t.coords (high V)).val ≤ signature m g := by
    rw [next.critical]
    exact t.ordered.monotone (Fin.le_def.mpr second.1.le)
  have stored' := handle.keep (t := v) (fs := []) (fun l _ => next.rightRows l)
  have ownV : Within (v.coords (high V)) (classKey q D σ) := by
    rw [next.rightRows]; exact ownT
  refine allocate (T := fore) (caps := []) stable next rfl trivial rfl (fun _ h => nomatch h)
    (openBody (D := D) (σ := σ) x stored' ownV) ?_
  intro H _ retained unpack
  have k'' := stable.move (t := w) (fs := [g]) (old _ _ _ k') (fun l _ => next.leftRows l)
  have pack' := stable.move (t := w) (fs := [g]) pack (fun l _ => next.leftRows l)
  simp only [back,Ty.map,fieldFixed (σ := σ) (D := D) (@ownT) liveT g upper',liveT.fix (A := tab) g (lower next),
    ownT.fix (A := tab) g upper'] at k'' pack'
  refine Checked.join unpack (retained _ _ _ pack') ?_
  intro J _ last pair
  exact Checked.call rfl rfl (last _ _ _ (retained _ _ _ k'')) (.ret pair)

theorem fresh (P : Form (.raw::F)) : Fresh P := by
  let B : Desc F := P.abstractFreeTop
  refine ⟨formulaRank B + 3,allocation (budget idle methodsPlan),methodsPlan,methodsCode,?_⟩
  intro m V wide σ s live paid
  have caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j) := by
    intro i j
    exact Live.upper (s := s) (x := σ j) (live j)
  obtain ⟨w,a,drop,money,key,owner,_,fs,rows,fixed⟩ :=
    classBirth B σ (by omega) caps paid
  refine ⟨fs,w,classKey s.coords B σ,drop,rows,owner,money,?_⟩
  have eq : Eq (α := Tuple m F) ((space m F).act fs σ) σ := by
    funext i j
    exact fixed _ (caps j)
  rw [eq]
  intro gs t step x lx
  have handle := key.keep (t := t) (fs := gs) (fun i _ => step i (Nat.le_of_lt_succ i.isLt))
  have here : Within (t.coords (high V)) (classKey (moved tab gs s.coords) B ((env tab m F).act gs σ)) :=
    fun {_} j => ownerUnder (σ := σ) (D := B) (@owner) step j
  rw [classKey_map]
  have changeField := read_abstract tab P (empty m) ((space m F).act gs σ) x
  exact (produceMethods (D := B) wide handle (@here) lx).convert
    (.pair (.arr .same changeField) (.arr changeField .same))

end LaverWA0.MoveLive.Source.ClassPoint
