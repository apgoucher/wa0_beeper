import WA0Beeper.Compiler.Worlds

/-! Raw owners record their formula and captured substitution. Recursion
through a capture follows the data tree. Quantifiers in a stored formula
are never inspected during allocation or renaming. -/
namespace LaverWA0.MoveEntryOwner

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through)
open MoveEntryPort (Space)
open MoveEntryRaw (Fits)
open MoveGraphRadiusKey (Key)

inductive Value (m : Nat) : Kind → Type
  | number (n : Nat) : Value m .num
  | raw (u : MoveEntryRaw.Raw m) : Value m .raw
  | marked {V : Nat} {F : Ctx} (q : Fin (V+1) → Position m) (D : Desc F)
      (captures : ∀ {s}, Variable F s → Value m s) : Value m .raw
  | graph (key : Key m) : Value m .cls
  | classOf {F : Ctx} (D : Desc F)
      (captures : ∀ {s}, Variable F s → Value m s) : Value m .cls

abbrev Obj (m : Nat) := Value m .raw
abbrev Tuple (m : Nat) (F : Ctx) := ∀ {s}, Variable F s → Value m s

variable {A : BinaryFamily} {m : Nat} {F : Ctx} {i : Kind}
    {fs : List Nat} {p : Position m}

def rename (A : BinaryFamily) (fs : List Nat) : {s : Kind} → Value m s → Value m s
  | _, .number n => .number n
  | _, .raw u => .raw ((MoveEntryRaw.names A m).act fs u)
  | _, .marked q D σ => .marked (fun i => through A fs (q i)) D (fun j => rename A fs (σ j))
  | _, .graph k => .graph ((MoveEntryGraph.keys A m).act fs k)
  | _, .classOf D σ => .classOf D (fun j => rename A fs (σ j))

def Within (p : Position m) : {s : Kind} → Value m s → Prop
  | _, .number _ => True
  | _, .raw u => Fits u p
  | _, .marked q _ σ => (∀ i, q i < p) ∧ ∀ {s} (j : Variable _ s), Within (q 0) (σ j)
  | _, .graph k => k.radius < p
  | _, .classOf _ σ => ∀ {s} (j : Variable _ s), Within p (σ j)

theorem rename_nil (A : BinaryFamily) (x : Value m i) : rename A [] x = x := by
  induction x with
  | number | graph => rfl
  | raw u => exact congrArg Value.raw ((MoveEntryRaw.names A m).nil u)
  | marked q D σ ih =>
    change Value.marked q D _ = _
    congr 1
    funext s j; exact ih j
  | classOf D σ ih =>
    change Value.classOf D _ = _
    congr 1
    funext s j; exact ih j

theorem rename_append (A : BinaryFamily) (gs fs : List Nat) (x : Value m i) :
    rename A (gs ++ fs) x = rename A gs (rename A fs x) := by
  induction x with
  | number => rfl
  | raw u => exact congrArg Value.raw ((MoveEntryRaw.names A m).append gs fs u)
  | graph k => exact congrArg Value.graph ((MoveEntryGraph.keys A m).append gs fs k)
  | marked q D σ ih =>
    simp only [rename]
    congr 1
    · funext j; exact List.foldr_append ..
    · funext s j; exact ih j
  | classOf D σ ih =>
    simp only [rename]
    congr 1
    funext s j; exact ih j

theorem Within.keep {x : Value m i} (h : Within p x) (fs : List Nat)
    (room : (through A fs p).val < m) : Within (through A fs p) (rename A fs x) := by
  induction x generalizing p with
  | number => trivial
  | raw u => exact (MoveEntryRaw.names A m).keep h fs room
  | graph k => exact (MoveEntryGraph.keys A m).keep h fs room
  | marked q D σ ih =>
    have under (i) := Nat.lt_of_le_of_lt (MoveReserve.through_mono A fs (h.1 i).le) room
    exact ⟨fun i => (MoveReserve.through_gap_iff A fs (h.1 i)).2 (under i),
      fun j => ih j (h.2 j) (under 0)⟩
  | classOf D σ ih => exact fun j => ih j (h j) room

theorem Within.fix {x : Value m i} (h : Within p x) (a : Nat)
    (high : p.val ≤ WA0Beeper.FiniteTable.signature m a) : rename A [a] x = x := by
  induction x generalizing p with
  | number => rfl
  | raw u => exact congrArg Value.raw ((MoveEntryRaw.names A m).fix h a high)
  | graph k => exact congrArg Value.graph ((MoveEntryGraph.keys A m).fix h a high)
  | marked q D σ ih =>
    have lt (i) : (q i).val < WA0Beeper.FiniteTable.signature m a :=
      Nat.lt_of_lt_of_le (h.1 i) high
    simp only [rename]
    congr 1
    · funext i; exact Fin.ext (WA0Beeper.FiniteTable.fixes_below_signature A m a _ (lt i))
    · funext s j; exact ih j (h.2 j) (lt 0).le
  | classOf D σ ih =>
    simp only [rename]
    congr 1
    funext s j; exact ih j (h j) high

def sort (A : BinaryFamily) (m : Nat) (i : Kind) : Space A m where
  carrier := Value m i
  act fs x := rename A fs x
  nil := rename_nil A
  append := rename_append A
  live x p := Within p x
  keep h := h.keep
  fix h := h.fix

abbrev obj (A : BinaryFamily) (m : Nat) := sort A m .raw

def env (A : BinaryFamily) (m : Nat) (F : Ctx) : Space A m where
  carrier := Tuple m F
  act fs σ := fun j => rename A fs (σ j)
  nil σ := by funext s j; exact rename_nil A (σ j)
  append gs fs σ := by funext s j; exact rename_append A gs fs (σ j)
  live σ p := ∀ {s} (j : Variable F s), Within p (σ j)
  keep h fs room := fun j => (h j).keep fs room
  fix h a hi := by funext s j; exact (h j).fix a hi

variable {V : Nat} {q : Fin (V+1) → Position m}

theorem rename_owner (D : Desc F) (σ : Tuple m F) :
    rename A fs (.marked q D σ) =
      .marked (fun i => through A fs (q i)) D ((env A m F).act fs σ) := rfl

end LaverWA0.MoveEntryOwner

/-! Default values of every sort require no support. -/
namespace LaverWA0.MoveEntryTerms

open CutoffCompactness
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryPort (Sub Space)
open MoveEntryOwner (sort)

variable {A : BinaryFamily} {m : Nat}

abbrev Args (X : Space A m) (i : Kind) := Sub X (sort A m i)

def constant (X : Space A m) : (s : Kind) → Args X s
  | .num => ⟨fun _ => .number 0,fun _ _ => rfl,fun _ => trivial⟩
  | .raw => ⟨fun _ => .raw (.numeral 0),fun _ _ => rfl,fun _ _ e => nomatch e⟩
  | .cls => ⟨fun _ => .classOf (F := []) .truth (fun j => nomatch j),
      (fun _ _ => by simp only [sort,MoveEntryOwner.rename]; congr 1; funext _ j; cases j),
      fun _ => fun j => nomatch j⟩

end LaverWA0.MoveEntryTerms

/-! A declaration remembers its old row vector q. A handle decodes the
working rows from q. A packed proof needs a decoder for its private rows,
which may be entirely different. -/
namespace LaverWA0.MoveEntryDecoder
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through rebase square)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryOwner (rename Obj)
open MoveEntryReserve (idle)
open MoveFundedCutRows (budget)
open MoveStructuralCutTransport (Program)

abbrev VectorAt (m V : Nat) := Fin (V+1) → Position m

variable {A : BinaryFamily} {m V r : Nat} {s t : Base m V} {a : Nat}
    {fs : List Nat} {q : VectorAt m V}

def moved (A : BinaryFamily) (fs : List Nat) (q : VectorAt m V) : VectorAt m V :=
  fun i => through A fs (q i)

structure Decoded (A : BinaryFamily) (q : VectorAt m V) (r : Nat) (s : Base m V) (a : Nat) : Prop where
  crit : signature m a = (q 0).val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → s.coords i = move A m a (q i)

theorem Decoded.keep (h : Decoded A q r s a) (rows : Rows A fs s t (r+1)) :
    Decoded A (moved A fs q) r t (rebase A m fs a) := by
  refine ⟨MoveDecodedReserve.signatureAfter fs a (q 0) h.crit,?_⟩
  intro i hi
  rw [rows i hi,h.row i hi]
  exact (square A fs a (q i)).symm

structure Handle (A : BinaryFamily) (q : VectorAt m V) (r : Nat) (s : Base m V) (a : Nat)
    : Prop extends Decoded A q r s a where
  spare : ∃ j : Fin (V+1), j.val = r+2 ∧ move A m a (s.coords 0) < s.coords j

def numeralLt (z c : Obj m) : Prop :=
  ∃ i j : Nat, z = .raw (.numeral i) ∧ c = .raw (.numeral j) ∧ i < j

theorem numeralLt.keep {z c : Obj m} (h : numeralLt z c) :
    numeralLt (rename A fs z) (rename A fs c) := by
  obtain ⟨i,j,rfl,rfl,lt⟩ := h
  exact ⟨i,j,rfl,rfl,lt⟩

/-- Two pushes create a fresh frontier and room for the decoder's second image. -/
def allocation (L : Program) := budget (budget L idle) idle

end LaverWA0.MoveEntryDecoder

/-! Coordinate zero bounds raw data. A class key also carries the
private vector above that coordinate, so it uses the next frontier.
Graph labels still belong to the raw interval. -/
namespace LaverWA0.MoveLive
open CutoffCompactness
open MoveEntryOwner (Value Within rename)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open WA0Beeper.FiniteTable (BinaryFamily signature)

def high (V : Nat) : Fin (V+1) := ⟨min 1 V,by omega⟩

def sortRank : Kind → Nat
  | .cls => 1
  | _ => 0

variable {m V : Nat} {A : BinaryFamily} {s t : Base m V} {i : Kind}
  {x : Value m i} {fs : List Nat} {r : Nat}

def Live (s : Base m V) : {i : Kind} → Value m i → Prop
  | .cls, .classOf d σ => Within (s.coords (high V)) (.classOf d σ)
  | .cls, .graph k => Within (s.coords 0) (.graph k)
  | .raw, y => Within (s.coords 0) y
  | .num, y => Within (s.coords 0) y

theorem Live.upper (h : Live s x) : Within (s.coords (high V)) x := by
  have le := s.ordered.monotone (Fin.zero_le (high V))
  cases x with
  | classOf => exact @h
  | graph => exact lt_of_lt_of_le h le
  | number => trivial
  | raw => exact fun _ k => (h _ k).trans_le le
  | marked => exact ⟨fun j => (h.1 j).trans_le le,h.2⟩

theorem Live.fix (h : Live s x) (a : Nat) (hi : (s.coords (high V)).val ≤ signature m a) :
    rename A [a] x = x := h.upper.fix a hi

theorem Live.move (h : Live s x) (rows : Rows A fs s t r) (cover : sortRank i ≤ r) :
    Live t (rename A fs x) := by
  have low {j : Kind} {v : Value m j} (h : Within (s.coords 0) v) :
      Within (t.coords 0) (rename A fs v) :=
    rows.live (X := MoveEntryOwner.sort A m j) (x := v) h
  cases i with
  | num | raw => exact low h
  | cls =>
    cases x with
    | graph => exact low h
    | classOf d σ =>
      have eq := rows (high V) ((Nat.min_le_left ..).trans cover)
      have inside : (MoveReserve.through A fs (s.coords (high V))).val < m := by
        rw [← eq]
        exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
      intro k j
      change Within (t.coords (high V)) (rename A fs (σ j))
      rw [eq]
      exact Within.keep (h j) fs inside

theorem Live.keep (h : Live s x) (rows : Rows A fs s t V) : Live t (rename A fs x) := by
  cases i with
  | num | raw => exact h.move rows (Nat.zero_le _)
  | cls =>
    cases x with
    | graph k => exact rows.live (X := MoveEntryOwner.sort A m .cls) (x := .graph k) h
    | classOf d σ =>
      have eq := rows (high V) (Nat.min_le_right ..)
      have inside : (MoveReserve.through A fs (s.coords (high V))).val < m := by
        rw [← eq]
        exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
      intro k j
      change Within (t.coords (high V)) (rename A fs (σ j))
      rw [eq]
      exact Within.keep (h j) fs inside

end LaverWA0.MoveLive
