import WA0Beeper.Compiler.Declarations

/-! A nested declaration keeps the original assignment in the owner.
The caller reads that assignment through the live decoder. Rebase the
decoder whenever the assignment moves, including inside a saved body. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Tuple Within rename env)
open MoveEntryReserve (idle save Paid)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt moved)
open MoveLiveNest (nested Handle rename_nested env_rebase vector_first)
open MoveReserve (through rebase)
open MoveFundedCutRows (budget)
open MoveStructuralCutTransport (Program)

variable {A : BinaryFamily} {m V : Nat} {s : Base m V} {Q : Obj m → Obj m → Prop}
    {a : Nat} {q : VectorAt m V} {p : Position m} {F : Ctx} {D : Desc F}
    {σ : Tuple m F} {x : Obj m}

private theorem nestedMap (A : BinaryFamily) (fs : List Nat) (a : Nat)
    (D : Desc F) (σ : Tuple m F) (x : Obj m) :
    (payload D ((env A m F).act [a] σ) x).map A fs =
      payload D ((env A m F).act [rebase A m fs a] ((env A m F).act fs σ)) (rename A fs x) := by
  rw [payload_map A fs D ((env A m F).act [a] σ) x]
  exact congrArg (fun ρ : Tuple m F => payload D ρ (rename A fs x)) (env_rebase A fs a σ).symm

/-- A saved implication always has positive rank. Its pivot therefore
fixes parameters below the class frontier as well as the raw ones. -/
private theorem implicationHigh {S T : Ty m} {E : Evidence m V} {k : Cell}
    {R : Program} {body : Op} (keep : Keeps A E) (wide : (Ty.arr S T).rank ≤ V)
    (paid : Paid A (budget idle R) s) (caller : E s (.kont (.arr S T)) k)
    (fixed : ∀ f, (s.coords (high V)).val ≤ signature m f →
      (Ty.arr S T).map A [f] = .arr S T)
    (inner : ∀ u : Base m V, u.coords = s.coords → Implements A Q u (.arr S T) R body []) :
    Checked A Q E s (.alloc body [] (.call 1 [0])) [k] := by
  let i : Fin (V+1) := ⟨(Ty.arr S T).rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,f,push⟩ := save paid i
  have upper : (s.coords (high V)).val ≤ signature m f := by
    rw [push.critical]
    apply s.ordered.monotone
    change min 1 V ≤ (Ty.arr S T).rank
    exact (Nat.min_le_left 1 V).trans (callable_pos (S := .arr S T) trivial)
  refine allocate (T := .arr S T) (caps := []) keep push rfl trivial rfl
    (fun _ h => nomatch h) (inner u (funext push.rightRows)) ?_
  intro G _ old value
  have moved := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
  change E t (.kont ((Ty.arr S T).map A [f])) k at moved
  rw [fixed f upper] at moved
  exact Checked.call rfl rfl (old _ _ _ moved) (.ret value)

/-- The owner's first coordinate bounds the whole captured tuple.
Decoding maps this coordinate to the current class frontier even if
the member guard is much lower. -/
private theorem nestedFix (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x)
    (f : Nat) (hi : (s.coords (high V)).val ≤ signature m f) :
    (payload D ((env A m F).act [a] σ) x).map A [f] =
      payload D ((env A m F).act [a] σ) x := by
  let X := env A m F
  have old : X.live σ (q (high V)) := by
    rw [← vector_first (p := p) (q := q)]
    exact owner.2
  have current : X.live (X.act [a] σ) (s.coords (high V)) := by
    have row := key.row (high V) (by change min 1 V ≤ formulaRank D + 1; omega)
    rw [row]
    intro i j
    refine X.keep old [a] ?_ j
    change (ScopeSupportFibres.move A m a (q (high V))).val < m
    rw [← row]
    exact Nat.lt_of_le_of_lt ((s.rows _).trans s.bounded) s.inside
  have low : (s.coords 0).val ≤ signature m f :=
    Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
  rw [payload_map A [f] D ((env A m F).act [a] σ) x,live.fix f low]
  exact congrArg (fun ρ : Tuple m F => payload D ρ x) (X.fix current f hi)

private theorem nestedUnpackBody (x : Obj m) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) :
    Implements A Q s (.arr (.mem x (nested p q D σ)) (payload D ((env A m F).act [a] σ) x))
      idle (.unpack 0 1) [] := by
  intro gs w image _ G _ _ args inputs
  have key' := key.keep (fun j _ => image.row j)
  have live := atImage owner image
  rw [rename_nested] at live
  simp only [Ty.map,nestedMap,rename_nested] at inputs
  cases inputs with
  | imp receipt caller =>
    exact Checked.unpackNested rfl rfl key' live receipt caller

private theorem nestedIssueBody (mark : Cell) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ)))
      issueProfile issueCode [(.small x (nested p q D σ),mark)] := by
  intro gs w image paid G keep cap args inputs
  have key' := key.keep (fun j _ => image.row j)
  have good := atImage owner image
  rw [rename_nested] at good
  have here := atImage live image
  have bound := cap (.small x (nested p q D σ),mark) (.head _)
  simp only [Ty.map,nestedMap,rename_nested] at inputs
  simp only [Ty.map,rename_nested] at bound
  cases inputs with
  | imp field caller =>
    obtain ⟨t,u,f,push⟩ := save paid 0
    refine Checked.packNested (l := 2) rfl field key' good rfl bound push ?_
    intro H _ old token
    have movedK := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    simp only [Ty.map,here.fix (A := A) f (lower push),good.fix (A := A) f (lower push)] at movedK
    exact Checked.call rfl rfl (old _ _ _ movedK) (.ret token)

private theorem nestedPackBody (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (.small x (nested p q D σ))
      (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ))))
      guardProfile saveGuard [] := by
  intro gs w image paid G keep _ args inputs
  let τ : Tuple m F := (env A m F).act gs σ
  let y := rename A gs x
  let c := nested (through A gs p) (moved A gs q) D τ
  let T := Ty.arr (payload D ((env A m F).act [rebase A m gs a] τ) y) (.mem y c)
  have key' := key.keep (fun j _ => image.row j)
  have good : Within (w.coords 0) c := by
    have h := atImage owner image
    rw [rename_nested] at h
    exact h
  have here : Within (w.coords 0) y := atImage live image
  have input : Supply G w (.arr (.small y c) T) args := by
    simp only [Ty.map,nestedMap,rename_nested] at inputs
    exact inputs
  cases input with
  | @imp _ _ mark k bound caller =>
    have fit : T.rank ≤ V := by
      obtain ⟨j,hj,_⟩ := key.spare
      simp only [T,Ty.rank,payload_rank D ((env A m F).act [rebase A m gs a] τ) y]
      omega
    let i : Fin (V+1) := ⟨T.rank,Nat.lt_succ_of_le fit⟩
    obtain ⟨t,u,f,push⟩ := save paid i
    have inner := key'.keep (t := u) (fs := []) (fun j _ => push.rightRows j)
    have own : Within (u.coords 0) c := by rw [push.rightRows]; exact good
    have ly : Within (u.coords 0) y := by rw [push.rightRows]; exact here
    have caps : ∀ z ∈ ([(.small y c,mark)] : Caps m), G w z.1 z.2 := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact bound
    refine allocate (E := G) (T := T) keep push rfl trivial rfl caps
      (nestedIssueBody (D := D) (σ := τ) mark inner own ly) ?_
    intro H _ old value
    have movedK := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    have upper : (w.coords (high V)).val ≤ signature m f := by
      rw [push.critical]
      apply w.ordered.monotone
      change min 1 V ≤ T.rank
      exact (Nat.min_le_left 1 V).trans (callable_pos (S := T) trivial)
    have fixP := nestedFix (D := D) (σ := τ) key' good here f upper
    simp only [T,Ty.map,fixP,here.fix (A := A) f (lower push),
      good.fix (A := A) f (lower push)] at movedK
    exact Checked.call rfl rfl (old _ _ _ movedK) (.ret value)

/-- The same three programs as for an outer declaration. Only the
typing of the descriptor changes to use the current decoder. -/
theorem nestedLaws (Q : Obj m → Obj m → Prop) (wide : formulaRank D + 5 ≤ V)
    (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Laws A Q s x (nested p q D σ) (payload D ((env A m F).act [a] σ) x) := by
  have atSlot {u : Base m V} (eq : u.coords = s.coords) :
      Handle A p q (formulaRank D) u a ∧ Within (u.coords 0) (nested p q D σ) ∧
        Within (u.coords 0) x := by
    have e := key.keep (t := u) (fs := []) (fun j _ => congrFun eq j)
    exact ⟨e,eq.symm ▸ owner,eq.symm ▸ live⟩
  have fixed := nestedFix key owner live
  refine ⟨?_,?_,?_⟩
  · intro E k keep pay caller
    apply implication (E := E) keep (by simp only [Ty.rank]; omega) pay caller
    · intro f hi
      simp only [Ty.map,live.fix (A := A) f hi,owner.fix (A := A) f hi]
    · exact fun u _ => projectBody A u _ _
  · intro E k keep pay caller
    apply implicationHigh (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq
      obtain ⟨key',good,_⟩ := atSlot eq
      exact nestedUnpackBody _ key' good
  · intro E k keep pay caller
    apply implicationHigh (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq
      obtain ⟨key',good,here⟩ := atSlot eq
      exact nestedPackBody key' good here

end LaverWA0.MoveLive

/-! An outer declaration in the open judgment. The old stack and book
travel through the two pushes. The new name, mark and procedure for
each direction of membership are installed in that same frame. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within env rename)
open MoveEntryDecoder (VectorAt moved)
open MoveLiveNest (Strong Handle IsSmallAt guardAt_nested rename_nested env_rebase)
open MoveEntryReserve (Credit)
open MovePullFunding (Base)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V : Nat}
    {s : Base m V} {x : Tuple m F} {D : Desc F} {q : VectorAt m V}
    {a : Raw F}

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

private theorem issueAt {d : Nat} (key : Handle tab (q 0) q (formulaRank D) s d)
    (live : Within (s.coords 0) (MoveLiveNest.nested (q 0) q D x)) :
    HoldsAt (cons (MoveLiveNest.nested (q 0) q D x) ((space m F).act [d] x)) s
      (.declaration newest (D.weakenFree Kind.raw)) := by
  refine ⟨⟨q 0,guardAt_nested⟩,?_⟩
  intro wide z good
  have cv := read_lift tab D (cons z (empty m)) ((space m F).act [d] x)
    (MoveLiveNest.nested (q 0) q D x)
  have size := cv.rank
  rw [read_rank,read_rank D (cons z (empty m)) ((space m F).act [d] x)] at size
  have ok : formulaRank D + 5 ≤ V := by rw [← size]; exact wide
  exact (nestedLaws _ ok key live good).convert cv.symm

/-- The same decoder serves the descriptor and every relation recorded
at the declaration. Their ranks are fixed by the source text. -/
private def coverage (D : Desc F) : List (BinaryDesc F) → Nat
  | [] => formulaRank D
  | B::rs => max (formulaRank B) (coverage D rs)

private theorem covers (D : Desc F) (rs : List (BinaryDesc F)) :
    formulaRank D ≤ coverage D rs ∧ ∀ B ∈ rs, formulaRank B ≤ coverage D rs := by
  induction rs with
  | nil => exact ⟨le_rfl,fun _ h => nomatch h⟩
  | cons B rs ih =>
    rw [coverage]
    refine ⟨ih.1.trans (Nat.le_max_right ..),?_⟩
    intro C mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    · exact (ih.2 C tail).trans (Nat.le_max_right ..)

theorem issueBook {d R : Nat} (ha : valueTerm a = true)
    (key : Strong tab q R s d)
    (owner : Within (s.coords 0) (MoveLiveNest.nested (q 0) q D x))
    (old : BookAt K ((space m F).act [d] x) s)
    (here : (space m F).live ((space m F).act [d] x) s)
    (small : Within (q 0) (raw ((space m F).act [d] x) a))
    (rs : List (BinaryDesc F)) (le : formulaRank D ≤ R)
    (all : ∀ B ∈ rs, formulaRank B ≤ R) :
    BookAt (.outer newest :: declare K a D rs)
      (cons (MoveLiveNest.nested (q 0) q D x) ((space m F).act [d] x)) s := by
  let y := MoveLiveNest.nested (q 0) q D x
  let σ : Tuple m F := (space m F).act [d] x
  have prev := (declarations_lift (K := K) (x := σ) (s := s) y here owner old).1
  intro fs t rows r found
  have same := congrArg (fun z : Tuple m (.raw::F) => HoldsAt z t r) (cons_map tab fs y σ)
  apply same.mpr
  have k := key.keep rows
  rcases List.mem_cons.mp found with rfl | tail
  · change IsCut V (rename tab fs (MoveLiveNest.nested (q 0) q D x)) ∧
      IsOuter V (rename tab fs (MoveLiveNest.nested (q 0) q D x))
    rw [rename_nested]
    exact ⟨⟨_,guardAt_nested⟩,F,moved tab fs q,D,(space m F).act fs x,rfl⟩
  rcases List.mem_cons.mp tail with rfl | tail
  · have fit : Within (t.coords 0) (rename tab fs (MoveLiveNest.nested (q 0) q D x)) :=
      rows.live (X := MoveEntryOwner.obj tab m) (x := y) owner
    rw [rename_nested] at fit
    change HoldsAt (cons (rename tab fs (MoveLiveNest.nested (q 0) q D x))
      ((env tab m F).act fs ((env tab m F).act [d] x))) t
      (.declaration newest (D.weakenFree Kind.raw))
    rw [rename_nested,← env_rebase tab fs d x]
    exact issueAt (x := (space m F).act fs x) (D := D) (k.handle le) fit
  rcases List.mem_cons.mp tail with rfl | tail
  · have before : IsSmallAt V (raw σ a) y := .inr ⟨_,guardAt_nested,small⟩
    have after := before.keep owner (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have e : raw ((space m F).act fs σ) a = rename tab fs (raw σ a) :=
      (arg m a ha).commute fs σ
    change IsSmallAt V
      (raw (cons (rename tab fs y) ((space m F).act fs σ)) (a.weakenFree Kind.raw))
      (rename tab fs y)
    rw [raw_lift ((space m F).act fs σ) (rename tab fs y) a,e]
    exact after
  rcases List.mem_append.mp tail with registered | previous
  · obtain ⟨B,mem,rfl⟩ := List.mem_map.mp registered
    change HoldsAt (cons (rename tab fs (MoveLiveNest.nested (q 0) q D x))
      ((env tab m F).act fs ((env tab m F).act [d] x))) t
      (.registered newest (B.weakenFree Kind.raw))
    rw [rename_nested,← env_rebase tab fs d x]
    let u := MoveLiveNest.nested ((moved tab fs q) 0) (moved tab fs q) D ((space m F).act fs x)
    exact registeredLift u (registeredAt (x := (space m F).act fs x) (D := D)
      (B := B) k (all B mem))
  · exact same.mp (prev fs t rows r previous)

/-- Uniform in the caller and remaining child. The grade for the
allocation and the width for the decoder depend on the child and D. -/
theorem outer {p : Form F} (a : Raw F) (ha : valueTerm a = true)
    (D : Desc F) (rs : List (BinaryDesc F))
    (body : Open declarations (.outer newest :: declare K a D rs)
      (liftHyps Kind.raw Γ) (p.weakenFree Kind.raw)) : Open declarations K Γ p := by
  obtain ⟨r,L,code,child⟩ := body
  refine ⟨max r (coverage D rs + 2),MoveLiveNest.profile L,.declare code,?_⟩
  intro m V wide x s E vs keep live money book frame
  have here : Within (s.coords 0) (raw x a) := (arg m a ha).live live
  obtain ⟨t,f,g,h,key,_,_,owner,same⟩ :=
    MoveLiveNest.outerBirth (r := coverage D rs) D x (by omega)
      (liveUpper (σ := x) (s := s) live) (addHead (K := K) x money)
  let σ : Tuple m F := (space m F).act [f] x
  let y := MoveLiveNest.nested (s.coords 0) s.coords D x
  have eq : Eq (α := (space m F).carrier) ((space m F).act [g,f] x) σ := same
  have there : (space m F).live σ t := by
    rw [← eq]
    exact (space m F).keep (x := x) live h.rows
  have current : BookAt K σ t := by
    rw [← eq]
    exact (declarations.context K m V).keep live book h.rows
  have small : Within (s.coords 0) (raw σ a) := by
    unfold σ
    rw [raw_move x [f] a,here.fix (A := tab) f key.crit.ge]
    exact here
  have pay : Credit tab L t (fun fs => (declarations.context K m V).permit σ fs ∧
      MoveLiveNest.origin tab (s.coords 0) fs) := by
    apply h.paid.change
    rintro fs ⟨allow,origin,term,replayed⟩
    have next := (declarations.context K m V).replay x fs [term] allow
    rw [replayed] at next
    exact ⟨next,origin⟩
  have credit := newCredit (K := K) (x := σ) (y := y) a D rs (.outer newest)
    (fun _ e => (Option.some.inj e).symm) rfl guardAt_nested pay
  have ok := issueBook (K := K) (x := x) (s := t) ha key owner current there small rs
    (covers D rs).1 (covers D rs).2
  have moved := frame.keep keep h.rows
  have actual : Eq (α := (space m F).carrier) (@Space.act tab m (space m F) [g,f] x) (@σ) := same
  rw [types_act,actual] at moved
  obtain ⟨k,rest,rfl,caller,old⟩ := moved.uncons
  refine Checked.advance h.drop ?_
  exact child m V (by omega) (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) credit ok
    (.cons (keep.convert caller (.kont (read_lift tab p (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))

theorem clearLift {j : language.SortSymbol} (t : Expr F j) (ok : valueTerm t = true)
    (k : Kind) : valueTerm (t.weakenFree k) = true := by
  let ρ : Substitution language [] F [] (k::F) :=
    .map VariableSubstitution.boundId (VariableSubstitution.of_renaming (VariableRenaming.weaken k))
  have clear : Clear ρ := ⟨fun _ => rfl, fun _ => rfl⟩
  have e : t.substitute ρ = t.weakenFree k :=
    @FirstOrder.Term.substituteMapped_of_renaming language [] F (k::F) (fun i => .there i) j t
  rw [← e,clear.term,ok]

end LaverWA0.MoveLive.Source

/-! A nested declaration carries both the old parent's guard and the
assignment at the instruction. Every future caller reads the descriptor
with the image of that assignment under the rebased decoder. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within env rename)
open MoveEntryDecoder (VectorAt)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt Handle guardAt_nested rename_nested env_rebase birthAt)
open ScopeSupportFibres (Position)

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V : Nat}
  {s : Base m V} {x : Tuple m F} {D : Desc F} {q : VectorAt m V}
  {b : Position m} {d : Nat}

private theorem nestedAt (key : Handle tab b q (formulaRank D) s d)
    (live : Within (s.coords 0) (MoveLiveNest.nested b q D x)) :
    HoldsAt (cons (MoveLiveNest.nested b q D x) ((space m F).act [d] x)) s
      (.declaration newest (D.weakenFree Kind.raw)) := by
  refine ⟨⟨b,guardAt_nested⟩,?_⟩
  intro wide z good
  have cv := read_lift tab D (cons z (empty m)) ((space m F).act [d] x)
    (MoveLiveNest.nested b q D x)
  have size := cv.rank
  rw [read_rank,read_rank D (cons z (empty m)) ((space m F).act [d] x)] at size
  have ok : formulaRank D + 5 ≤ V := by rw [← size]; exact wide
  exact (nestedLaws _ ok key live good).convert cv.symm

/-- An outer declaration puts the same coordinate in its guard
and row zero. A strictly nested one separates these two entries. -/
private theorem notOuter (short : b < q 0) :
    ¬ IsOuter V (MoveLiveNest.nested b q D x) := by
  rintro ⟨G,w,A,τ,same⟩
  simp only [MoveLiveNest.nested,MoveEntryOwner.Value.marked.injEq,heq_eq_eq] at same
  have equal := same.2.2.1
  have guard : b = w 0 := by
    simpa only [MoveLiveNest.vector_last] using congrFun equal (Fin.last _)
  have zero : q 0 = w 0 := by
    simpa only [MoveLiveNest.vector_row] using congrFun equal (0 : Fin (V+1)).castSucc.succ
  exact short.ne (guard.trans zero.symm)

private theorem nestedBook {a c : Raw F}
    (ha : valueTerm a = true) (hc : valueTerm c = true)
    (key : Handle tab b q (formulaRank D) s d)
    (short : b < q 0)
    (owner : Within (s.coords 0) (MoveLiveNest.nested b q D x))
    (old : BookAt K ((space m F).act [d] x) s)
    (here : (space m F).live ((space m F).act [d] x) s)
    (lower : IsSmallAt V (raw ((space m F).act [d] x) a) (MoveLiveNest.nested b q D x))
    (upper : IsSmallAt V (MoveLiveNest.nested b q D x) (raw ((space m F).act [d] x) c))
    (rs : List (BinaryDesc F)) :
    BookAt (.small newest (c.weakenFree Kind.raw) :: declare K a D rs)
      (cons (MoveLiveNest.nested b q D x) ((space m F).act [d] x)) s := by
  let y := MoveLiveNest.nested b q D x
  let σ : Tuple m F := (space m F).act [d] x
  have prev := (declarations_lift (K := K) (x := σ) (s := s) y here owner old).1
  intro fs t rows r found
  have same := congrArg (fun z : Tuple m (.raw::F) => HoldsAt z t r) (cons_map tab fs y σ)
  apply same.mpr
  rcases List.mem_cons.mp found with rfl | tail
  · have parent : Within (s.coords 0) (raw σ c) := (arg m c hc).live here
    have after := upper.keep parent (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have eq : raw ((space m F).act fs σ) c = rename tab fs (raw σ c) :=
      (arg m c hc).commute fs σ
    change IsSmallAt V (rename tab fs y)
      (raw (cons (rename tab fs y) ((space m F).act fs σ)) (c.weakenFree Kind.raw))
    rw [raw_lift ((space m F).act fs σ) (rename tab fs y) c,eq]
    exact after
  rcases List.mem_cons.mp tail with rfl | tail
  · have k := key.keep (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have fit : Within (t.coords 0) (rename tab fs (MoveLiveNest.nested b q D x)) :=
      rows.live (X := MoveEntryOwner.obj tab m) (x := y) owner
    rw [rename_nested] at fit
    have h := nestedAt (x := (space m F).act fs x) k fit
    change HoldsAt (cons (rename tab fs (MoveLiveNest.nested b q D x))
      ((env tab m F).act fs ((env tab m F).act [d] x))) t
      (.declaration newest (D.weakenFree Kind.raw))
    rw [rename_nested,← env_rebase tab fs d x]
    exact h
  rcases List.mem_cons.mp tail with rfl | tail
  · have after := lower.keep owner (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have eq : raw ((space m F).act fs σ) a = rename tab fs (raw σ a) :=
      (arg m a ha).commute fs σ
    change IsSmallAt V
      (raw (cons (rename tab fs y) ((space m F).act fs σ)) (a.weakenFree Kind.raw))
      (rename tab fs y)
    rw [raw_lift ((space m F).act fs σ) (rename tab fs y) a,eq]
    exact after
  rcases List.mem_append.mp tail with registered | previous
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp registered
    intro outer
    change IsOuter V (rename tab fs (MoveLiveNest.nested b q D x)) at outer
    rw [rename_nested] at outer
    have inside : (MoveReserve.through tab fs b).val < m := by
      have low : b < s.coords 0 :=
        MoveLiveNest.guardAt_live owner (guardAt_nested (V := V))
      apply Nat.lt_of_le_of_lt (MoveReserve.through_mono tab fs low.le)
      rw [← rows 0 (Nat.zero_le _)]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
    exact (notOuter (q := MoveEntryDecoder.moved tab fs q) (D := D)
      (x := (env tab m F).act fs x) ((MoveReserve.through_gap_iff tab fs short).2 inside) outer).elim
  · exact same.mp (prev fs t rows r previous)

/-- Pay for the nested owner from the declared parent's origin.
The child receives both marks in the frame reached by the two pushes. -/
theorem nested {c a : Raw F} {D₀ : Desc F} {p : Form F}
    (declared : Record.declaration c D₀ ∈ K) (paid : Record.small a c ∈ K)
    (ha : valueTerm a = true) (hc : valueTerm c = true)
    (D : Desc F) (rs : List (BinaryDesc F))
    (body : Open declarations (.small newest (c.weakenFree Kind.raw) :: declare K a D rs)
      (liftHyps Kind.raw Γ) (p.weakenFree Kind.raw)) : Open declarations K Γ p := by
  obtain ⟨r,L,code,child⟩ := body
  refine ⟨max r (formulaRank D + 2),MoveLiveNest.profile L,.declare code,?_⟩
  intro m V wide x s E vs keep live money book frame
  have parent : Within (s.coords 0) (raw x c) := (arg m c hc).live live
  have mark : IsSmallAt V (raw x a) (raw x c) :=
    localFact (K := K) (x := x) (s := s) book paid
  have active : IsCut V (raw x c) :=
    (localFact (K := K) (x := x) (s := s) book declared).1
  obtain ⟨b,hit⟩ := active
  have funded := originOf x declared hit money
  obtain ⟨t,f,g,h,lower,upper,owner,same⟩ :=
    birthAt (r := formulaRank D) D x (by omega) parent hit mark
      (liveUpper (σ := x) (s := s) live) funded
  let y := MoveLiveNest.nested b s.coords D x
  let σ : Tuple m F := (space m F).act [f] x
  have eq : Eq (α := (space m F).carrier) ((space m F).act [g,f] x) σ := same
  have there : (space m F).live σ t := by
    rw [← eq]
    exact (space m F).keep (x := x) live h.rows
  have current : BookAt K σ t := by
    rw [← eq]
    exact (declarations.context K m V).keep live book h.rows
  have credit : MoveEntryReserve.Credit tab L t
      (fun fs => (declarations.context K m V).permit σ fs ∧ MoveLiveNest.origin tab b fs) := by
    apply h.paid.change
    rintro fs ⟨allow,source,term,replayed⟩
    have replay := (declarations.context K m V).replay x fs [term] allow
    rw [replayed] at replay
    exact ⟨replay,source⟩
  have atArg (u : Raw F) (hu : valueTerm u = true) :
      raw σ u = rename tab [g,f] (raw x u) := by
    rw [← eq]
    exact (arg m u hu).commute [g,f] x
  rw [← atArg a ha] at lower
  rw [← atArg c hc] at upper
  have ok := nestedBook (K := K) (x := x) (s := t) ha hc h.key
    (MoveLiveNest.guardAt_live parent hit) owner current there lower upper rs
  have pay := newCredit (K := K) (x := σ) (y := y) a D rs
    (.small newest (c.weakenFree Kind.raw)) (fun _ eq => nomatch eq) rfl guardAt_nested credit
  have moved := frame.keep keep h.rows
  have actual : Eq (α := (space m F).carrier) (@Space.act tab m (space m F) [g,f] x) (@σ) := same
  rw [types_act,actual] at moved
  obtain ⟨k,rest,rfl,caller,old⟩ := moved.uncons
  refine Checked.advance h.drop ?_
  exact child m V (by omega) (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) pay ok
    (.cons (keep.convert caller (.kont (read_lift tab p (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))

end LaverWA0.MoveLive.Source

/-! A smallness proof in the ordinary stack can supply a book entry.
The new entry follows the assignment through every later transport. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Within rename)
open MovePullFunding (Base)
open MoveEntryReserve (idle)

variable {m V : Nat}

theorem Frame.cellAt {E : Evidence m V} {s : Base m V} {ts : List (Ty m)} {vs : List Cell}
    {T : Ty m} (frame : Frame E s ts vs) (hit : T ∈ ts) :
    ∃ (j : Nat) (v : Cell), vs[j]? = some v ∧ E s T v := by
  induction frame with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨0,_,rfl,head⟩
    · obtain ⟨j,v,found,value⟩ := ih rest
      exact ⟨j+1,v,found,value⟩

namespace Source

local notation "tab" => WA0Beeper.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {q : Form F} {x c : Raw F}

/-- The child uses the caller's original stack and reserve. Only the
book is extended, by the bound recovered from the selected slot. -/
theorem remember (given : below x c ∈ Γ) (hx : valueTerm x = true)
    (hc : valueTerm c = true) (child : Open declarations (.small x c :: K) Γ q) :
    Open declarations K Γ q := by
  obtain ⟨r,L,code,d⟩ := child
  refine ⟨r,L,.shuffle [] 0 code,?_⟩
  intro m V wide σ s E vs keep live paid book frame
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  have found := List.mem_map_of_mem (f := fun a : Family (space m F) => a.run σ)
    (List.mem_map_of_mem (f := atForm m) given)
  obtain ⟨j,v,lookup,value⟩ := tail.cellAt found
  change E s ((atForm m (below x c)).run σ) v at value
  rw [read_below σ x c hx hc] at value
  refine Checked.reveal (xs := k::rest) (j := j+1) lookup value ?_
  intro known
  refine d m V wide σ s E (k::rest) keep live paid ?_ (.cons caller tail)
  intro fs t rows a hit
  rcases List.mem_cons.mp hit with rfl | old
  · have owner : Within (s.coords 0) (raw σ c) := (arg m c hc).live live
    have moved := known.keep owner (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have ex : raw ((space m F).act fs σ) x = rename tab fs (raw σ x) :=
      (arg m x hx).commute fs σ
    have ec : raw ((space m F).act fs σ) c = rename tab fs (raw σ c) :=
      (arg m c hc).commute fs σ
    change MoveLiveNest.IsSmallAt V (raw ((space m F).act fs σ) x) (raw ((space m F).act fs σ) c)
    rw [ex,ec]
    exact moved
  · exact book fs t rows a old

/-- Remember both formal inputs and issue their composite bound. -/
theorem belowTrans (u a c : Raw F) (hu : valueTerm u = true)
    (ha : valueTerm a = true) (hc : valueTerm c = true) :
    Open declarations K Γ ((below u a).imp ((below a c).imp (below u c))) := by
  apply arrowIn
  apply arrowIn
  apply remember (x := u) (c := a) (.tail _ (.head _)) hu ha
  apply remember (x := a) (c := c) (.head _) ha hc
  refine ⟨0,idle,.mark (.call 1 [0]),?_⟩
  intro m V _ σ s E vs _ live _ book frame
  obtain ⟨k,_,rfl,caller,_⟩ := frame.uncons
  have ctx : BookAt (.small a c :: .small u a :: K) σ s := book
  have first : MoveLiveNest.IsSmallAt V (raw σ u) (raw σ a) :=
    localFact (a := .small u a) ctx (.tail _ (.head _))
  have second : MoveLiveNest.IsSmallAt V (raw σ a) (raw σ c) :=
    localFact (a := .small a c) ctx (.head _)
  have owner : Within (s.coords 0) (raw σ c) := (arg m c hc).live live
  change E s (.kont ((atForm m (below u c)).run σ)) k at caller
  rw [read_below σ u c hu hc] at caller
  refine Checked.mark (first.trans second) owner ?_
  intro G _ old result
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret result)

end Source
end LaverWA0.MoveLive
