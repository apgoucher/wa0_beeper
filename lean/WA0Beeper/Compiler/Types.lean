import WA0Beeper.Compiler.Calibration
import WA0Beeper.Compiler.Decoders

/-! A signature is finite syntax with a substitution. A membership
operand is typed by its subject and owner. Looking up the descriptor
of the owner is an operation of the evaluator alone. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple Value env rename rename_nil rename_append)

variable {m : Nat} {B F : Ctx} {i : language.SortSymbol}

def empty (m : Nat) : Tuple m [] := fun j => nomatch j

def cons (x : Value m i) (β : Tuple m B) : Tuple m (i::B) :=
  fun j => match j with
    | .here => x
    | .there k => β k

def formulaRank {B F : Ctx} : Formula language B F → Nat
  | .truth | .falsum | .equal .. => 0
  | .rel i _ => match i with | .belongs => 1 | _ => 0
  | .neg p => formulaRank p + 1
  | .conj p q | .disj p q => max (formulaRank p) (formulaRank q)
  | .imp p q => max (formulaRank p) (formulaRank q + 1) + 1
  | .iff p q => max (max (formulaRank p) (formulaRank q + 1) + 1) (max (formulaRank q) (formulaRank p + 1) + 1)
  | .forallE _ p => formulaRank p + 2
  | .existsE i p => max (sortRank i) (formulaRank p)
inductive Ty (m : Nat) where
  | mem (x c : Obj m)
  | bel (x : Obj m) (C : Value m .cls)
  | small (x c : Obj m)
  | kont (S : Ty m)
  | arr (S T : Ty m)
  | pair (S T : Ty m)
  | either (S T : Ty m)
  | someValue {B F : Ctx} (i : Kind) (p : Formula language (i::B) F) (β : Tuple m B) (σ : Tuple m F)
  | all {B F : Ctx} (i : Kind) (p : Formula language (i::B) F) (β : Tuple m B) (σ : Tuple m F)
  | suspended {B F : Ctx} (p : Formula language B F) (β : Tuple m B) (σ : Tuple m F)

def Ty.rank : Ty m → Nat
  | .mem .. | .small .. => 0
  | .bel .. => 1
  | .kont S => S.rank + 1
  | .arr S T => max S.rank (T.rank+1)+1
  | .pair S T | .either S T => max S.rank T.rank
  | .someValue i p _ _ => max (sortRank i) (formulaRank p)
  | .all _ p _ _ => formulaRank p + 2
  | .suspended p _ _ => formulaRank p

def Ty.map (A : BinaryFamily) (fs : List Nat) : Ty m → Ty m
  | .bel x c => .bel (rename A fs x) (rename A fs c)
  | .mem x c => .mem (rename A fs x) (rename A fs c)
  | .small x c => .small (rename A fs x) (rename A fs c)
  | .kont S => .kont (S.map A fs)
  | .arr S T => .arr (S.map A fs) (T.map A fs)
  | .pair S T => .pair (S.map A fs) (T.map A fs)
  | .either S T => .either (S.map A fs) (T.map A fs)
  | .someValue i p β σ => .someValue i p ((env A m _).act fs β) ((env A m _).act fs σ)
  | .all i p β σ => .all i p ((env A m _).act fs β) ((env A m _).act fs σ)
  | .suspended p β σ => .suspended p ((env A m _).act fs β) ((env A m _).act fs σ)

theorem Ty.map_nil (A : BinaryFamily) (S : Ty m) : S.map A [] = S := by
  induction S with
  | mem | bel | small => simp only [map,rename_nil]
  | kont _ ih => exact congrArg Ty.kont ih
  | arr _ _ ih jh => exact congrArg₂ Ty.arr ih jh
  | pair _ _ ih jh => exact congrArg₂ Ty.pair ih jh
  | either _ _ ih jh => exact congrArg₂ Ty.either ih jh
  | all | someValue | suspended =>
    simp only [map,env]
    congr 1 <;> funext s j <;> exact rename_nil A _

theorem Ty.map_append (A : BinaryFamily) (gs fs : List Nat) (S : Ty m) :
    S.map A (gs ++ fs) = (S.map A fs).map A gs := by
  induction S with
  | mem | bel | small => simp only [map,rename_append]
  | kont _ ih => exact congrArg Ty.kont ih
  | arr _ _ ih jh => exact congrArg₂ Ty.arr ih jh
  | pair _ _ ih jh => exact congrArg₂ Ty.pair ih jh
  | either _ _ ih jh => exact congrArg₂ Ty.either ih jh
  | all | someValue | suspended =>
    simp only [map,env]
    congr 1 <;> funext s j <;> exact rename_append A gs fs _

theorem Ty.rank_map (A : BinaryFamily) (fs : List Nat) (S : Ty m) :
    (S.map A fs).rank = S.rank := by
  induction S <;> simp only [map,rank, *]

private def numbers (σ : Tuple m F) : ∀ {s}, Variable F s → Nat
  | .num, j => match σ j with | .number n => n
  | _, _ => 0

private abbrev IndexEnv (F : Ctx) := ∀ {s}, Variable F s → Nat

/-- The numerical part of a substitution is unaffected by transport. -/
private theorem numbers_map (A : BinaryFamily) (fs : List Nat) (σ : Tuple m F) :
    Eq (α := IndexEnv F) (numbers ((env A m F).act fs σ)) (numbers σ) := by
  funext s j
  cases s with
  | raw | cls => rfl
  | num =>
    simp only [numbers,env]
    cases σ j; rfl

private def evalCode (β : IndexEnv B) (σ : IndexEnv F) :
    {i : language.SortSymbol} → FirstOrder.Term language B F i → Nat
  | _, .bvar j => β j
  | _, .fvar j => σ j
  | _, .app CutoffCompactness.Func.succ (.cons u .nil) => evalCode β σ u + 1
  | _, .app CutoffCompactness.Func.add (.cons u (.cons v .nil)) => evalCode β σ u + evalCode β σ v
  | _, .app CutoffCompactness.Func.mul (.cons u (.cons v .nil)) => evalCode β σ u * evalCode β σ v
  | _, .app CutoffCompactness.Func.zero _ | _, .app CutoffCompactness.Func.graph _
  | _, .app (CutoffCompactness.Func.cutoff _) _ | _, .app CutoffCompactness.Func.numeralName _ => 0
termination_by _ t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

def evalNumber (β : Tuple m B) (σ : Tuple m F) (u : FirstOrder.Term language B F .num) :=
  evalCode (numbers β) (numbers σ) u

/-- Numeral names use the integer supplied at the current substitution.
The auxiliary constants have closed values of empty support. Actual
path data enter through variables bound by the split instruction. -/
private def slot (β : Tuple m B) (σ : Tuple m F) :
    {i : language.SortSymbol} → FirstOrder.Term language B F i → Option (Value m i)
  | _, .bvar j => some (β j)
  | _, .fvar j => some (σ j)
  | _, .app CutoffCompactness.Func.numeralName (.cons u .nil) =>
    some (.raw (.numeral (evalNumber β σ u)))
  | _, .app CutoffCompactness.Func.graph _ => some (.classOf .truth (empty m))
  | _, .app (CutoffCompactness.Func.cutoff _) _ => some (.raw (.numeral 0))
  | _, .app CutoffCompactness.Func.zero args => some (.number (evalNumber β σ (.app (σ := language) .zero args)))
  | _, .app CutoffCompactness.Func.add args => some (.number (evalNumber β σ (.app (σ := language) .add args)))
  | _, .app CutoffCompactness.Func.succ args => some (.number (evalNumber β σ (.app (σ := language) .succ args)))
  | _, .app CutoffCompactness.Func.mul args => some (.number (evalNumber β σ (.app (σ := language) .mul args)))

private theorem slot_map (A : BinaryFamily) (fs : List Nat)
    (β : Tuple m B) (σ : Tuple m F) (t : FirstOrder.Term language B F i) :
    (slot β σ t).map (rename A fs) = slot ((env A m B).act fs β) ((env A m F).act fs σ) t := by
  match t with
  | .bvar _ | .fvar _ | .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.graph .nil =>
    refine congrArg some (congrArg (fun x : Tuple m [] => Value.classOf .truth x) ?_)
    funext i j
    cases j
  | .app CutoffCompactness.Func.numeralName (.cons _ .nil) |
    .app CutoffCompactness.Func.zero _ | .app CutoffCompactness.Func.succ _ |
    .app CutoffCompactness.Func.add _ | .app CutoffCompactness.Func.mul _ =>
    simp only [slot,evalNumber,numbers_map]
    rfl

private def rawPair (ts : Arguments language B F [.raw,.raw]) :
    FirstOrder.Term language B F .raw × FirstOrder.Term language B F .raw :=
  match ts with
  | .cons u (.cons v .nil) => (u,v)

private def binary (isMem : Bool) (u v : Option (Obj m)) (rest : Ty m) : Ty m :=
  match u, v with
  | some x, some c => if isMem then .mem x c else .small x c
  | _, _ => rest

private theorem binary_rank (isMem : Bool) (u v : Option (Obj m)) (rest : Ty m)
    (h : rest.rank = 0) : (binary isMem u v rest).rank = 0 := by
  cases u <;> cases v <;> cases isMem <;> first | rfl | exact h

private theorem binary_map (A : BinaryFamily) (fs : List Nat) (isMem : Bool)
    (u v : Option (Obj m)) (rest : Ty m) :
    (binary isMem u v rest).map A fs =
      binary isMem (u.map (rename A fs)) (v.map (rename A fs)) (rest.map A fs) := by
  cases u <;> cases v <;> cases isMem <;> rfl

def classBinary (x : Option (Obj m)) (c : Option (Value m .cls)) (rest : Ty m) : Ty m :=
  match x, c with
  | some u, some v => .bel u v
  | _, _ => rest

private theorem classBinary_map (A : BinaryFamily) (fs : List Nat)
    (x : Option (Obj m)) (c : Option (Value m .cls)) (rest : Ty m) :
    (classBinary x c rest).map A fs =
      classBinary (x.map (rename A fs)) (c.map (rename A fs)) (rest.map A fs) := by
  cases x <;> cases c <;> rfl

def classPair (ts : Arguments language B F [.raw,.cls]) :
    FirstOrder.Term language B F .raw × FirstOrder.Term language B F .cls :=
  match ts with
  | .cons u (.cons v .nil) => (u,v)

/-- Opening a universal is delayed until its caller supplies the
argument. Both the syntax and its substitution travel in the signature. -/
def read (p : Formula language B F) (β : Tuple m B) (σ : Tuple m F) : Ty m :=
  match p with
  | .rel .belongs ts =>
    classBinary (slot β σ (classPair ts).1) (slot β σ (classPair ts).2)
      (.suspended (.rel .belongs ts) β σ)
  | .rel .member ts =>
    binary true (slot β σ (rawPair ts).1) (slot β σ (rawPair ts).2)
      (.suspended (.rel .member ts) β σ)
  | .rel .below ts =>
    binary false (slot β σ (rawPair ts).1) (slot β σ (rawPair ts).2)
      (.suspended (.rel .below ts) β σ)
  | .neg p => .kont (read p β σ)
  | .conj p q => .pair (read p β σ) (read q β σ)
  | .disj p q => .either (read p β σ) (read q β σ)
  | .iff p q =>
    let S := read p β σ
    let T := read q β σ
    .pair (.arr S T) (.arr T S)
  | .existsE s p => .someValue s p β σ
  | .imp p q => .arr (read p β σ) (read q β σ)
  | .forallE s p => .all s p β σ
  | p => .suspended p β σ

/-- A term may be used as a live operand if it is transparent or one of
the two auxiliary symbols with a closed interpretation. Source side
conditions on the patterns of pull and move are unchanged. -/
def valueTerm {B F : Ctx} {s : Kind} (t : FirstOrder.Term language B F s) : Bool :=
  match t with
  | .app CutoffCompactness.Func.graph _ | .app (CutoffCompactness.Func.cutoff _) _ => true
  | _ => transparentTerm t

theorem read_rank (p : Formula language B F) (β : Tuple m B) (σ : Tuple m F) :
    (read p β σ).rank = formulaRank p := by
  induction p with
  | rel r ts =>
    cases r <;> first | rfl | exact binary_rank _ _ _ _ rfl | skip
    change (classBinary _ _ _).rank = 1
    unfold classBinary
    split <;> rfl
  | neg p ih => exact congrArg Nat.succ (ih β σ)
  | conj p q ih jh | disj p q ih jh | iff p q ih jh =>
    simp only [read,Ty.rank,formulaRank] at *
    rw [ih,jh]
  | imp p q ih jh =>
    change max (read p β σ).rank ((read q β σ).rank + 1) + 1 =
      max (formulaRank p) (formulaRank q + 1) + 1
    rw [ih,jh]
  | _ => rfl

theorem read_map (A : BinaryFamily) (fs : List Nat) (p : Formula language B F)
    (β : Tuple m B) (σ : Tuple m F) :
    (read p β σ).map A fs = read p ((env A m B).act fs β) ((env A m F).act fs σ) := by
  induction p with
  | rel r ts =>
    cases r <;> first | rfl | (simp only [read,binary_map,classBinary_map,slot_map]; rfl)
  | neg _ ih => exact congrArg Ty.kont (ih β σ)
  | conj _ _ ih jh => exact congrArg₂ Ty.pair (ih β σ) (jh β σ)
  | disj _ _ ih jh => exact congrArg₂ Ty.either (ih β σ) (jh β σ)
  | iff _ _ ih jh => simp only [read,Ty.map,ih,jh]
  | imp _ _ ih jh => exact congrArg₂ Ty.arr (ih β σ) (jh β σ)
  | _ => rfl

def payload (D : Desc F) (σ : Tuple m F) (x : Obj m) : Ty m :=
  read D (cons x (empty m)) σ

theorem payload_rank (D : Desc F) (σ : Tuple m F) (x : Obj m) :
    (payload D σ x).rank = formulaRank D :=
  read_rank D _ _

theorem cons_map (A : BinaryFamily) (fs : List Nat) (x : Value m i) (β : Tuple m B) :
    Eq (α := Tuple m (i::B)) ((env A m (i::B)).act fs (cons x β))
      (cons (rename A fs x) ((env A m B).act fs β)) := by
  funext s j
  cases j <;> rfl

theorem payload_map (A : BinaryFamily) (fs : List Nat) (D : Desc F) (σ : Tuple m F) (x : Obj m) :
    (payload D σ x).map A fs =
      payload D ((env A m F).act fs σ) (rename A fs x) := by
  unfold payload
  rw [read_map]
  congr 1
  funext s j
  cases j with
  | here => rfl
  | there k => cases k

end LaverWA0.MoveLive

/-! Classes have a separate row above the raw arguments. Their key
records the full vector at birth, including the raw frontier. A stored
receipt uses the same vector, even when it arrived by another route. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveEntryOwner (Tuple Value Within env rename)
open MoveEntryDecoder (VectorAt moved allocation)
open MoveEntryReserve (Credit Image image idle)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)
open MovePullFunding (Base)
open MoveReserve (through rebase through_mono through_gap_iff square)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)

variable {m V r : Nat} {A : BinaryFamily} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {q : VectorAt m V} {s t u : Base m V} {a b : Nat} {fs : List Nat}
    {L : Program} {P : List Nat → Prop}

/-- Put the upper bound for the captures first and keep the original
vector as the tail. -/
def classVector (q : VectorAt m V) : VectorAt m (V+1) :=
  Fin.cases (q (high V)) q

def classKey (q : VectorAt m V) (D : Desc F) (σ : Tuple m F) : Value m .cls :=
  .classOf (.truth : Desc [.raw]) (cons (.marked (classVector q) D σ) (empty m))

theorem classKey_map (A : BinaryFamily) (fs : List Nat) (q : VectorAt m V)
    (D : Desc F) (σ : Tuple m F) :
    rename A fs (classKey q D σ) =
      classKey (moved A fs q) D ((env A m F).act fs σ) := by
  have same : moved A fs (classVector q) = classVector (moved A fs q) := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold classKey
  change Value.classOf (.truth : Desc [.raw])
    ((env A m [.raw]).act fs (cons (.marked (classVector q) D σ) (empty m))) = _
  rw [cons_map,MoveEntryOwner.rename_owner]
  have none : Eq (α := Tuple m []) ((env A m []).act fs (empty m)) (empty m) := by
    funext i j
    cases j
  exact congrArg₂ (fun (z : VectorAt m (V+1)) (β : Tuple m []) =>
    Value.classOf (.truth : Desc [.raw]) (cons (.marked z D ((env A m F).act fs σ)) β)) same none

theorem classKey_inj {G : Ctx} {R : Desc G} {τ : Tuple m G} {p : VectorAt m V}
    (eq : classKey q D σ = classKey p R τ) :
    F = G ∧ q = p ∧ HEq D R ∧ HEq (@σ) (@τ) := by
  simp only [classKey,Value.classOf.injEq,heq_eq_eq] at eq
  have mark : Value.marked (classVector q) D σ = Value.marked (classVector p) R τ :=
    congrArg (fun v : Tuple m [.raw] => v .here) eq.2.2
  simp only [Value.marked.injEq,heq_eq_eq] at mark
  refine ⟨mark.2.1,?_,mark.2.2.2⟩
  funext i
  exact congrFun mark.2.2.1 i.succ

theorem classKey_live {h : Position m} :
    Within h (classKey q D σ) ↔
      (∀ i, q i < h) ∧ ∀ {i} (j : Variable F i), Within (q (high V)) (σ j) := by
  constructor
  · intro ok
    have mark : Within h (.marked (classVector q) D σ) := ok .here
    exact ⟨fun i => mark.1 i.succ,mark.2⟩
  · rintro ⟨fit,live⟩
    intro i j
    cases j with
    | here =>
      change Within h (.marked (classVector q) D σ)
      refine ⟨?_,live⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fit (high V)
      | succ i => exact fit i
    | there j => cases j

structure ClassSaved (A : BinaryFamily) (q : VectorAt m V) (r : Nat) (s : Base m V)
    (a : Nat) : Prop where
  crit : signature m a = (q (high V)).val
  zero : s.coords 0 = q 0
  gap : q 0 < q (high V)
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → s.coords i = move A m a (q i)

structure ClassHandle (A : BinaryFamily) (q : VectorAt m V) (r : Nat) (s : Base m V)
    (a : Nat) : Prop extends ClassSaved A q r s a where
  spare : ∃ j : Fin (V+1), j.val = r+2 ∧ move A m a (s.coords (high V)) < s.coords j

theorem ClassSaved.keep (h : ClassSaved A q r s a) (rows : Rows A fs s t (r+1)) :
    ClassSaved A (moved A fs q) r t (rebase A m fs a) := by
  have zero : t.coords 0 = through A fs (q 0) := by rw [rows 0 (Nat.zero_le _),h.zero]
  refine ⟨MoveDecodedReserve.signatureAfter fs a _ h.crit,zero,?_,?_⟩
  · apply (through_gap_iff A fs h.gap).2
    rw [← zero]
    exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
  · intro i hi
    rw [rows i hi,h.row i hi]
    exact (square A fs a (q i)).symm

theorem ClassHandle.keep (h : ClassHandle A q r s a) (rows : Rows A fs s t (r+2)) :
    ClassHandle A (moved A fs q) r t (rebase A m fs a) := by
  refine ⟨h.toClassSaved.keep (fun i hi => rows i (Nat.le_succ_of_le hi)),?_⟩
  obtain ⟨j,hj,room⟩ := h.spare
  have highRow : (high V).val ≤ r+2 := by change min 1 V ≤ _; omega
  refine ⟨j,hj,?_⟩
  rw [rows j hj.le,rows (high V) highRow,square]
  apply (through_gap_iff A fs room).2
  apply Nat.lt_of_le_of_lt (through_mono A fs room.le)
  rw [← rows j hj.le]
  exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside

/-- The first push preserves row zero. The second pays for the spare
row of the opener and preserves every row the caller will need. -/
theorem classBirth (D : Desc F) (σ : Tuple m F) (wide : formulaRank D + 2 ≤ V)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j))
    (pay : Credit A (allocation L) s P) :
    ∃ (w : Base m V) (a : Nat), w.budget < s.budget ∧ Credit A L w P ∧
      ClassHandle A s.coords (formulaRank D) w a ∧
      Within (w.coords (high V)) (classKey s.coords D σ) ∧ w.coords 0 = s.coords 0 ∧
      ∃ fs, Rows A fs s w V ∧ ∀ {i : Kind} (y : Value m i),
        Within (s.coords (high V)) y → rename A fs y = y := by
  let j : Fin (V+1) := ⟨formulaRank D + 2,Nat.lt_succ_of_le wide⟩
  change Credit A (budget (budget L idle) idle) s P at pay
  obtain ⟨t,u,f,first,twice,_⟩ := MoveEntryDouble.push pay (high V)
  obtain ⟨w,v,g,second,_,cover⟩ := MoveEntryDouble.push first.running j
  have one : (high V).val = 1 := by change min 1 V = 1; omega
  have zero : (0 : Fin (V+1)) < high V := Fin.lt_def.mpr (by rw [one]; exact Nat.zero_lt_one)
  have upper : high V < j := Fin.lt_def.mpr (by rw [one]; exact Nat.succ_lt_succ (Nat.succ_pos _))
  have same (i : Fin (V+1)) (hi : i < j) : w.coords i = t.coords i :=
    (second.low i hi).trans (second.rightRows i)
  have raw : w.coords 0 = s.coords 0 :=
    (same 0 (zero.trans upper)).trans ((first.low 0 zero).trans (first.rightRows 0))
  have room : move A m f (w.coords (high V)) < w.coords j := by
    rw [same (high V) upper]
    exact (twice.trans_le cover).trans second.edge
  have key : ClassHandle A s.coords (formulaRank D) w f := by
    refine ⟨⟨first.critical,raw,s.ordered zero,?_⟩,j,rfl,room⟩
    intro i hi
    exact (same i (Fin.lt_def.mpr (Nat.lt_succ_of_le hi))).trans (first.leftRows i)
  have under (i) : s.coords i < w.coords (high V) := by
    rw [same (high V) upper,← first.rightRows i]
    exact lt_of_le_of_lt ((u.rows i).trans u.bounded) first.edge
  have safe : (move A m f (s.coords (high V))).val < m := by
    rw [← first.leftRows (high V)]
    exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
  refine ⟨w,f,second.leftDrop.trans first.leftDrop,second.running,key,
    (fun {_} j => (classKey_live (D := D) (σ := σ)).mpr ⟨under,caps⟩ j),raw,[g,f],?_,?_⟩
  · intro i _
    rw [second.leftRows,first.leftRows]
    rfl
  · intro i y live
    have good := live.keep (A := A) [f] safe
    have fixed := live.fix (A := A) f first.critical.ge
    rw [fixed] at good
    change Within (move A m f (s.coords (high V))) y at good
    rw [← first.leftRows (high V)] at good
    have fixed' := good.fix (A := A) g (by rw [second.critical]; exact t.ordered.monotone upper.le)
    rw [show [g,f] = [g] ++ [f] from rfl,MoveEntryOwner.rename_append,fixed,fixed']

theorem classRelay {i : Fin (V+1)} (key : ClassHandle A q r s a)
    (saved : ClassSaved A q r u b) (past : u.budget < s.coords (high V))
    (slot : Entry s t i) (rank : i.val = r+1) :
    let f := rebase A m [a] b
    ∃ w, Image A [f] t w ∧ w.budget < s.budget ∧
      signature m f = (s.coords (high V)).val ∧ Rows A [a] u w r := by
  intro f
  have agree (j : Fin (V+1)) (hj : j.val ≤ r+1) :
      move A m f (s.coords j) = move A m a (u.coords j) := by
    rw [key.row j hj,saved.row j hj]
    exact square A [a] b (q j)
  obtain ⟨j,_,spare⟩ := key.spare
  have under : move A m f t.budget < s.budget := by
    apply lt_of_le_of_lt (through_mono A [f] slot.edge.le)
    change move A m f (s.coords i) < _
    rw [agree i rank.le]
    exact lt_of_le_of_lt (through_mono A [a] (((u.rows i).trans u.bounded).trans past.le))
      (spare.trans_le ((s.rows j).trans s.bounded))
  obtain ⟨w,eq⟩ := image t [f] (A := A) (Nat.lt_trans under s.inside)
  refine ⟨w,eq,by rw [eq.budget]; exact under,?_,?_⟩
  · have low : (high V).val ≤ r+1 := by change min 1 V ≤ _; omega
    rw [key.row (high V) low]
    exact MoveDecodedReserve.signatureAfter [a] b _ saved.crit
  · intro k hk
    rw [eq.row,← slot.low k (Fin.lt_def.mpr (by omega))]
    exact agree k (by omega)

end LaverWA0.MoveLive

/-! Numerical inputs and replies use the same finite types as ordinary
calls. The optional verdict leaves raw membership and smallness opaque.
Only arithmetic binders and arithmetic atoms use the standard model. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Tuple Value Obj Within env rename)
open NumericalEndpoint (standardModel)

variable {m : Nat} {B F : Ctx} {i : Kind} {β : Tuple m B} {σ : Tuple m F}
    {S T : Ty m} {x c : Obj m}

/-- This projection is used only for arithmetic tests, so nonnumerical
slots may be filled with arbitrary constant values. -/
private def projectNumber : {j : Kind} → Value m j → standardModel.Carrier j
  | .num, .number n => n
  | .raw, _ => (0 : Nat)
  | .cls, _ => (∅ : Set Nat)

def numericalEnv (β : Tuple m B) (σ : Tuple m F) : Env standardModel B F :=
  ⟨fun j => projectNumber (β j), fun j => projectNumber (σ j)⟩

theorem numericalEnv_cons (y : Value m i) (β : Tuple m B) (σ : Tuple m F) :
    numericalEnv (cons y β) σ = (numericalEnv β σ).pushBound (projectNumber y) := by
  apply Env.ext
  · intro _ j; cases j <;> rfl
  · intro _ j; rfl

private theorem project_map (A : BinaryFamily) (fs : List Nat) (v : Value m i) :
    projectNumber (rename A fs v) = projectNumber v := by
  cases v <;> rfl

theorem numericalEnv_map (A : BinaryFamily) (fs : List Nat) (β : Tuple m B) (σ : Tuple m F) :
    numericalEnv ((env A m B).act fs β) ((env A m F).act fs σ) = numericalEnv β σ := by
  apply Env.ext <;> intro _ j <;> exact project_map A fs _

open Classical in
private noncomputable def testNumber (p : Formula language B F) (β : Tuple m B) (σ : Tuple m F) :
    Option Prop :=
  if Arithmetic p then some (p.satisfies (numericalEnv β σ)) else none

private def combine (op : Prop → Prop → Prop) : Option Prop → Option Prop → Option Prop
  | some p, some q => some (op p q)
  | _, _ => none

noncomputable def verdict : Ty m → Option Prop
  | .mem .. | .bel .. | .small .. => none
  | .kont S => (verdict S).map Not
  | .arr S T => combine (fun p q => p → q) (verdict S) (verdict T)
  | .pair S T => combine And (verdict S) (verdict T)
  | .either S T => combine Or (verdict S) (verdict T)
  | .all i p β σ => testNumber (.forallE i p) β σ
  | .someValue i p β σ => testNumber (.existsE i p) β σ
  | .suspended p β σ => testNumber p β σ

theorem verdict_map (A : BinaryFamily) (fs : List Nat) (T : Ty m) :
    verdict (T.map A fs) = verdict T := by
  induction T <;> simp only [Ty.map,verdict,testNumber,numericalEnv_map, *]

theorem verdict_read (p : Formula language B F) (ar : Arithmetic p) (β : Tuple m B) (σ : Tuple m F) :
    verdict (read p β σ) = some (p.satisfies (numericalEnv β σ)) := by
  induction p with
  | truth | falsum | equal | forallE | existsE =>
    simp only [read,verdict,testNumber,if_pos ar]
  | rel => exact ar.elim
  | neg _ ih => rw [read,verdict,ih ar]; rfl
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh =>
    rw [read,verdict,ih ar.1,jh ar.2]; rfl
  | iff p q ih jh =>
    simp only [read,verdict,ih ar.1,jh ar.2,combine,Formula.satisfies]
    exact congrArg some (propext ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

def Positive (T : Ty m) := (verdict T).getD False
def Negative (T : Ty m) := ((verdict T).map Not).getD False

theorem Positive.keep (h : Positive T) (A : BinaryFamily) (fs : List Nat) :
    Positive (T.map A fs) := by simpa only [Positive,verdict_map] using h

theorem disjoint (h : Positive T) (k : Negative T) : False := by
  cases hh : verdict T <;> simp [Positive,Negative,hh] at h k
  exact k h

theorem positive_bel {C : Value m .cls} : ¬ Positive (.bel x C) := by simp [Positive,verdict]
theorem negative_bel {C : Value m .cls} : ¬ Negative (.bel x C) := by simp [Negative,verdict]
theorem positive_mem : ¬ Positive (.mem x c) := by simp [Positive,verdict]
theorem negative_mem : ¬ Negative (.mem x c) := by simp [Negative,verdict]
theorem positive_small : ¬ Positive (.small x c) := by simp [Positive,verdict]
theorem negative_small : ¬ Negative (.small x c) := by simp [Negative,verdict]

theorem positive_kont : Positive (.kont S) ↔ Negative S := by
  cases h : verdict S <;> simp [Positive,Negative,verdict,h]

theorem negative_kont : Negative (.kont S) ↔ Positive S := by
  cases h : verdict S <;> simp [Positive,Negative,verdict,h]

theorem positive_arr (h : Positive (.arr S T)) : Negative S ∨ Positive T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Positive,Negative,verdict,combine,hs,ht] at h ⊢
  tauto

theorem negative_arr (h : Negative (.arr S T)) : Positive S ∧ Negative T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Positive,Negative,verdict,combine,hs,ht] at h ⊢
  tauto

theorem positive_pair (h : Positive (.pair S T)) : Positive S ∧ Positive T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Positive,verdict,combine,hs,ht] at h ⊢
  exact h

theorem negative_pair (h : Negative (.pair S T)) : Negative S ∨ Negative T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Negative,verdict,combine,hs,ht] at h ⊢
  tauto

theorem positive_either (h : Positive (.either S T)) : Positive S ∨ Positive T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Positive,verdict,combine,hs,ht] at h ⊢
  exact h

theorem negative_either (h : Negative (.either S T)) : Negative S ∧ Negative T := by
  cases hs : verdict S <;> cases ht : verdict T <;>
    simp [Negative,verdict,combine,hs,ht] at h ⊢
  tauto

theorem positive_read {p : Formula language B F} (ar : Arithmetic p) :
    Positive (read p β σ) ↔ p.satisfies (numericalEnv β σ) := by
  simp only [Positive,verdict_read _ ar,Option.getD_some]

theorem negative_read {p : Formula language B F} (ar : Arithmetic p) :
    Negative (read p β σ) ↔ ¬ p.satisfies (numericalEnv β σ) := by
  simp only [Negative,verdict_read _ ar,Option.map_some,Option.getD_some]

variable {p : Formula language (i::B) F}

theorem positive_all (h : Positive (.all i p β σ)) :
    ∀ y : Value m i, Positive (read p (cons y β) σ) := by
  by_cases ar : Arithmetic (.forallE i p)
  · have truth := (positive_read ar).mp h
    intro y
    rw [positive_read ar.2,numericalEnv_cons]
    exact truth _
  · simp [Positive,verdict,testNumber,ar] at h

theorem negative_all (h : Negative (.all i p β σ)) :
    ∃ y : Value m i, (∀ z, Within z y) ∧ Negative (read p (cons y β) σ) := by
  by_cases ar : Arithmetic (.forallE i p)
  · have no := (negative_read ar).mp h
    obtain ⟨rfl,arith⟩ := ar
    obtain ⟨n,counter⟩ := not_forall.mp no
    refine ⟨.number n,fun _ => trivial,?_⟩
    rw [negative_read arith,numericalEnv_cons]
    exact counter
  · simp [Negative,verdict,testNumber,ar] at h

theorem positive_someValue (h : Positive (.someValue i p β σ)) :
    ∃ y : Value m i, (∀ z, Within z y) ∧ Positive (read p (cons y β) σ) := by
  by_cases ar : Arithmetic (.existsE i p)
  · have yes := (positive_read ar).mp h
    obtain ⟨rfl,arith⟩ := ar
    obtain ⟨n,witness⟩ := yes
    refine ⟨.number n,fun _ => trivial,?_⟩
    rw [positive_read arith,numericalEnv_cons]
    exact witness
  · simp [Positive,verdict,testNumber,ar] at h

theorem negative_someValue (h : Negative (.someValue i p β σ)) :
    ∀ y : Value m i, Negative (read p (cons y β) σ) := by
  by_cases ar : Arithmetic (.existsE i p)
  · have no := (negative_read ar).mp h
    intro y
    rw [negative_read ar.2,numericalEnv_cons]
    exact fun yes => no ⟨_,yes⟩
  · simp [Negative,verdict,testNumber,ar] at h

private theorem numericalEnv_empty :
    numericalEnv (empty m) (empty m) = Env.empty := by
  apply Env.ext <;> intro _ j <;> cases j

theorem positive_sentence (p : Sentence language) (ar : Arithmetic p)
    (h : p.TrueIn standardModel) : Positive (read p (empty m) (empty m)) := by
  rw [positive_read ar,numericalEnv_empty]
  exact h

theorem negative_sentence (p : Sentence language) (ar : Arithmetic p)
    (h : ¬ p.TrueIn standardModel) : Negative (read p (empty m) (empty m)) := by
  rw [negative_read ar,numericalEnv_empty]
  exact h

end LaverWA0.MoveLive

/-! Conversion of signatures under a change of bound and free slots.
A conversion preserves both the numerical test and the actual operands
of any suspended atom. At a binder the two bodies are compared after
each future transport, with the same freshly supplied argument. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Value Tuple env)

variable {m : Nat} {B F G C : Ctx} {i : Kind} {A : BinaryFamily}
    {S T : Ty m}

inductive Leaf (m : Nat) where
  | truth
  | falsum
  | equal {i : Kind} (s t : Option (Value m i))
  | rel (r : Rel) (args : List (Σ i, Option (Value m i)))

def slots (β : Tuple m B) (σ : Tuple m F) :
    {I : Ctx} → Arguments language B F I → List (Σ i, Option (Value m i))
  | _, .nil => []
  | _, .cons t ts => ⟨_,LaverWA0.MoveLive.slot β σ t⟩ :: slots β σ ts

def leaf (p : Formula language B F) (β : Tuple m B) (σ : Tuple m F) : Option (Leaf m) :=
  match p with
  | .truth => some .truth
  | .falsum => some .falsum
  | .equal t u => some (.equal (LaverWA0.MoveLive.slot β σ t) (LaverWA0.MoveLive.slot β σ u))
  | .rel r ts => some (.rel r (slots β σ ts))
  | _ => none

def atBody (A : BinaryFamily) (p : Formula language (i::B) F)
    (β : Tuple m B) (σ : Tuple m F) (fs : List Nat) (y : Value m i) :=
  read p (cons y ((env A m B).act fs β)) ((env A m F).act fs σ)

theorem atBody_nil (A : BinaryFamily) (p : Formula language (i::B) F)
    (β : Tuple m B) (σ : Tuple m F) (y : Value m i) :
    atBody A p β σ [] y = read p (cons y β) σ := by
  unfold atBody
  simp only [env,MoveEntryOwner.rename_nil]

inductive Conv (A : BinaryFamily) : Ty m → Ty m → Prop where
  | same {S : Ty m} : Conv A S S
  | kont {S T : Ty m} : Conv A S T → Conv A (.kont S) (.kont T)
  | arr {S T U W : Ty m} : Conv A S T → Conv A U W → Conv A (.arr S U) (.arr T W)
  | pair {S T U W : Ty m} : Conv A S T → Conv A U W → Conv A (.pair S U) (.pair T W)
  | either {S T U W : Ty m} : Conv A S T → Conv A U W → Conv A (.either S U) (.either T W)
  | all {i : Kind} {B F C G : Ctx} {p : Formula language (i::B) F} {q : Formula language (i::C) G}
      {β : Tuple m B} {σ : Tuple m F} {γ : Tuple m C} {τ : Tuple m G} :
      formulaRank p = formulaRank q → verdict (.all i p β σ) = verdict (.all i q γ τ) →
      (∀ fs y, Conv A (atBody A p β σ fs y) (atBody A q γ τ fs y)) →
      Conv A (.all i p β σ) (.all i q γ τ)
  | someValue {i : Kind} {B F C G : Ctx} {p : Formula language (i::B) F} {q : Formula language (i::C) G}
      {β : Tuple m B} {σ : Tuple m F} {γ : Tuple m C} {τ : Tuple m G} :
      formulaRank p = formulaRank q → verdict (.someValue i p β σ) = verdict (.someValue i q γ τ) →
      (∀ fs y, Conv A (atBody A p β σ fs y) (atBody A q γ τ fs y)) →
      Conv A (.someValue i p β σ) (.someValue i q γ τ)
  | suspended {B F C G : Ctx} {p : Formula language B F} {q : Formula language C G}
      {β : Tuple m B} {σ : Tuple m F} {γ : Tuple m C} {τ : Tuple m G} :
      formulaRank p = formulaRank q → verdict (.suspended p β σ) = verdict (.suspended q γ τ) →
      (∀ fs, leaf p ((env A m B).act fs β) ((env A m F).act fs σ) =
        leaf q ((env A m C).act fs γ) ((env A m G).act fs τ)) →
      Conv A (.suspended p β σ) (.suspended q γ τ)

theorem Conv.rank (h : Conv A S T) : S.rank = T.rank := by
  induction h <;> simp only [Ty.rank, *]

theorem Conv.sign (h : Conv A S T) : verdict S = verdict T := by
  induction h <;> first | assumption | simp only [verdict, *]

theorem Conv.symm (h : Conv A S T) : Conv A T S := by
  induction h with
  | same => exact .same
  | kont _ ih => exact .kont ih
  | arr _ _ l r => exact .arr l r
  | pair _ _ l r => exact .pair l r
  | either _ _ l r => exact .either l r
  | all r v _ ih => exact .all r.symm v.symm ih
  | someValue r v _ ih => exact .someValue r.symm v.symm ih
  | suspended r v u => exact .suspended r.symm v.symm (fun fs => (u fs).symm)

theorem Conv.map (h : Conv A S T) (fs : List Nat) : Conv A (S.map A fs) (T.map A fs) := by
  induction h with
  | same => exact .same
  | kont _ ih => exact .kont ih
  | arr _ _ l r => exact .arr l r
  | pair _ _ l r => exact .pair l r
  | either _ _ l r => exact .either l r
  | all r v b _ =>
    refine .all r (((verdict_map A fs _).trans v).trans (verdict_map A fs _).symm) ?_
    intro gs y
    simpa only [atBody,env,MoveEntryOwner.rename_append] using b (gs ++ fs) y
  | someValue r v b _ =>
    refine .someValue r (((verdict_map A fs _).trans v).trans (verdict_map A fs _).symm) ?_
    intro gs y
    simpa only [atBody,env,MoveEntryOwner.rename_append] using b (gs ++ fs) y
  | suspended r v b =>
    refine .suspended r (((verdict_map A fs _).trans v).trans (verdict_map A fs _).symm) ?_
    intro gs
    simpa only [env,MoveEntryOwner.rename_append] using b (gs ++ fs)

end LaverWA0.MoveLive
