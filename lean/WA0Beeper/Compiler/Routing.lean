import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fin.Basic
import WA0Beeper.Tables.Actions
import WA0Beeper.Compiler.Terms
import WA0Beeper.Compiler.Fibres

/-!
# Transporting coordinates, graph keys and saved worlds

A route is a finite list of table actions. Rebase an actor by letting
the same list act on its table entry. Left distributivity proves the
resulting square commutes on every coordinate. A graph publishes only
a radius and a residue. These fields suffice to identify an output
whose support lies below the radius.
-/
namespace LaverWA0

open WA0Beeper.FiniteTable (BinaryFamily act act_application act_mono act_next le_act)
open ScopeSupportFibres (Position move)

namespace MoveReserve

/-- Newest transport is at the head of the list, as in a heap reference. -/
def through (A : BinaryFamily) {m} (fs : List Nat) (x : Position m) : Position m :=
  fs.foldr (fun f y => move A m f y) x

def rebase (A : BinaryFamily) (m : Nat) (fs : List Nat) (a : Nat) : Nat :=
  fs.foldr (fun f b => (A m).mul f b) a

/-- The new action on a transported object agrees with transport of its
old image, for a history of any length. -/
theorem square (A : BinaryFamily) {m} (fs : List Nat) (a : Nat) (x : Position m) :
    move A m (rebase A m fs a) (through A fs x) = through A fs (move A m a x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    exact (Fin.ext (act_application A m f (rebase A m fs a) (through A fs x))).trans (congrArg (move A m f) ih)

theorem through_mono (A : BinaryFamily) {m} (fs : List Nat) {x y : Position m} (h : x ≤ y) :
    through A fs x ≤ through A fs y := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact act_mono A m f ih

private theorem through_gap (A : BinaryFamily) {m} (fs : List Nat) {x y : Position m} (xy : x < y)
    (under : (through A fs x).val < m) : through A fs x < through A fs y := by
  induction fs with
  | nil => exact xy
  | cons f fs ih =>
    have before : (through A fs x).val < m :=
      (le_act A m f _ (Nat.le_of_lt_succ (through A fs x).isLt)).trans_lt under
    exact (act_next A m f _ under).trans (act_mono A m f (Nat.succ_le_of_lt (ih before)))

/-- With a genuine initial gap the lower endpoint remaining below the
physical cap is precisely the condition for that gap to survive. -/
theorem through_gap_iff (A : BinaryFamily) {m} (fs : List Nat) {x y : Position m} (xy : x < y) :
    through A fs x < through A fs y ↔ (through A fs x).val < m :=
  ⟨fun h => Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (through A fs y).isLt),through_gap A fs xy⟩

end MoveReserve

open MoveReserve (through rebase)

namespace MoveCallable

theorem zeroKey {m : Nat} (A : BinaryFamily) (x : Position m) : move A m 0 x = x := by
  by_cases interior : x.val < m
  · exact Fin.ext (WA0Beeper.FiniteTable.fixes_below_signature A m 0 x.val
      (by rwa [WA0Beeper.FiniteTable.signature_zero]))
  · apply Fin.ext
    exact le_antisymm ((WA0Beeper.FiniteTable.act_le A m 0 x).trans (Nat.le_of_not_lt interior))
      (le_act A m 0 _ (Nat.le_of_lt_succ x.isLt))

end MoveCallable

namespace MoveStoredBody

variable {A : BinaryFamily} {m : Nat}

theorem word_square (A : BinaryFamily) {m} (fs keys : List Nat) (W : Position m) :
    through A (keys.map (rebase A m fs)) (through A fs W) = through A fs (through A keys W) := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    change move A m (rebase A m fs k) (through A (keys.map _) (through A fs W)) = _
    rw [ih,MoveReserve.square]; rfl

open WA0Beeper.LDTerm (numeral numeral_depth numeral_eval)

/-- Name even the zero key by a positive length word in the generator. -/
def keyName (k : Fin (2^m)) : {t : Term // t.depth ≤ 2^m} :=
  if k.val = 0 then ⟨numeral (2^m-1),by rw [numeral_depth]; exact Nat.sub_le ..⟩
  else ⟨numeral (k.val-1),by rw [numeral_depth]; exact (Nat.sub_le ..).trans k.isLt.le⟩

theorem keyName_eval (k : Fin (2^m)) : (keyName k).val.eval (A m) = k.val := by
  obtain ⟨k,small⟩ := k
  by_cases z : k = 0
  · subst k
    simp only [keyName,ite_true,Term.eval,numeral_eval]
    have pos := Nat.two_pow_pos m
    rw [show 2^m - 1 + 1 = 2^m by omega,Nat.mod_self]
  · simp only [keyName,if_neg z,Term.eval,numeral_eval]
    rw [show k-1+1 = k by omega,Nat.mod_eq_of_lt small]

end MoveStoredBody

namespace MoveGuardedInherited.Resume

variable {m : Nat}

/-- The route may be arbitrarily long. The action implemented by the resumed
program is the rebase of its saved action along precisely that route. -/
def routed (A : BinaryFamily) (m : Nat) (fs : List Nat) (t : Term) : Term :=
  MoveStoredBody.keyName (m := m) ⟨MoveReserve.rebase A m fs (t.eval (A m)),by
    cases fs with
    | cons => exact (A m).mul_lt _ _
    | nil => cases t with
      | gen => exact Nat.mod_lt _ (Nat.two_pow_pos _)
      | app => exact (A m).mul_lt _ _⟩ |>.val

theorem atRoute (A : BinaryFamily) (fs : List Nat) (t : Term) (x : Position m) :
    move A m ((routed A m fs t).eval (A m)) (through A fs x) =
      through A fs (move A m (t.eval (A m)) x) := by
  simp only [routed,MoveStoredBody.keyName_eval]
  exact MoveReserve.square A fs _ x

end MoveGuardedInherited.Resume

namespace MoveDecodedReserve

open WA0Beeper.FiniteTable (signature signature_mul)

variable {A : BinaryFamily} {m : Nat}

theorem signatureAfter (fs : List Nat) (a : Nat) (p : Position m) (atBirth : signature m a = p.val) :
    signature m (rebase A m fs a) = (through A fs p).val := by
  induction fs with
  | nil => exact atBirth
  | cons f fs ih => change signature m ((A m).mul f (rebase A m fs a)) = _; rw [signature_mul,ih]; rfl

end MoveDecodedReserve

namespace MoveGraphRadiusKey

open WA0Beeper.FiniteTable (BinaryFamily signature act_application le_act_iff
  le_signature fixes_below_signature)
open ScopeSupportFibres (Position move)

structure Key (m : Nat) where
  radius : Position m
  residue : Fin (2^radius.val)
  deriving DecidableEq

def key {m : Nat} (i : Position m) (a : Nat) : Key m :=
  ⟨i,⟨a % 2^i.val,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

theorem represent {m : Nat} (k : Key m) : key k.radius k.residue.val = k := by
  obtain ⟨i,⟨r,low⟩⟩ := k
  simp [key,Nat.mod_eq_of_lt low]

/-- Both the new level and its modulus are computed from the public key. -/
def transport (A : BinaryFamily) {m : Nat} (f : Nat) (k : Key m) : Key m :=
  let j := move A m f k.radius
  ⟨j,⟨(A j.val).mul f k.residue.val,(A j.val).mul_lt _ _⟩⟩

theorem transport_key (A : BinaryFamily) {m : Nat} (f : Nat) (i : Position m) (a : Nat) :
    transport A f (key i a) = key (move A m f i) ((A m).mul f a) := by
  let j := move A m f i
  have jm : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  have period : (A j.val).mul f (2^i.val) = 0 :=
    (le_act_iff A m f i.val j.val jm).mp le_rfl
  change Key.mk j _ = Key.mk j _
  congr 1
  apply Fin.ext
  exact ((A j.val).reduce_period period a).symm.trans
    ((A m).projection (A j.val) (Nat.pow_dvd_pow 2 jm) f a).symm

/-- A cut above the radius fixes the whole public key, including the level. -/
theorem fixed (A : BinaryFamily) {m : Nat} (f : Nat) (k : Key m)
    (low : k.radius.val < signature m f) : transport A f k = k := by
  generalize rep : k.residue.val = a
  let i := k.radius
  have origin : key i a = k := rep ▸ represent k
  have pos : move A m f i = i := Fin.ext (fixes_below_signature A m f i.val low)
  have zero : f % 2^i.val = 0 :=
    (le_signature m f i.val (Nat.le_of_lt_succ i.isLt)).mp low.le
  rw [←origin,transport_key,pos]
  change Key.mk i _ = Key.mk i _
  congr 1
  apply Fin.ext
  change (A m).mul f a % 2^i.val = a % 2^i.val
  rw [(A m).projection (A i.val) (Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ i.isLt)),
    ←(A i.val).mul_mod_left f a,zero,(A i.val).zero_mul]

theorem square (A : BinaryFamily) {m : Nat} (f g : Nat) (k : Key m) :
    transport A ((A m).mul f g) (transport A f k) =
      transport A f (transport A g k) := by
  conv_lhs => rw [←represent k]
  conv_rhs => rw [←represent k]
  simp only [transport_key]
  exact congrArg₂ key (Fin.ext (act_application A m f g _)) ((A m).mul_distrib f g _).symm

def route (A : BinaryFamily) {m : Nat} (fs : List Nat) (k : Key m) : Key m :=
  fs.foldr (transport A) k

theorem route_key (A : BinaryFamily) {m : Nat} (fs : List Nat) (i : Position m) (a : Nat) :
    route A fs (key i a) = key (MoveReserve.through A fs i) (MoveReserve.rebase A m fs a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact (congrArg (transport A f) ih).trans (transport_key A f _ _)

theorem route_square (A : BinaryFamily) {m : Nat} (fs : List Nat) (f : Nat) (k : Key m) :
    transport A (MoveReserve.rebase A m fs f) (route A fs k) = route A fs (transport A f k) := by
  induction fs with
  | nil => rfl
  | cons g fs ih => exact (square A g _ _).trans (congrArg (transport A g) ih)

end MoveGraphRadiusKey

namespace MoveGraphRadiusLookup

open WA0Beeper.FiniteTable (congruent congruent_read)
open ScopeSupportFibres (Name support rename)
open MoveGraphRadiusKey (key)

variable {m : Nat}

def Below (i : Position m) (y : Name (Position m)) := ∀ q ∈ support y, q < i

/-- At the ambient level the public residue specifies the entire operation. -/
def Covered (i : Position m) (y : Name (Position m)) := Below i y ∨ i.val = m

private theorem sameOutputs (A : BinaryFamily) {i : Position m} {a b : Nat}
    (equal : a % 2^i.val = b % 2^i.val) (x : Name (Position m))
    (under : Covered i (rename (move A m a) x)) : rename (move A m a) x = rename (move A m b) x := by
  have congr : congruent m i.val a b := by
    simpa only [congruent,Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] using equal
  have pos (p : Position m) (h : move A m a p < i) : move A m a p = move A m b p :=
    Fin.ext (congruent_read A m congr h)
  rcases under with under | full
  · cases x with
    | numeral => rfl
    | cutoff p => exact congrArg Name.cutoff (pos p (under _ rfl))
    | slice p n t =>
      cases p with
      | none => rfl
      | some p => exact congrArg (fun j => Name.slice (some j) n t) (pos p (under _ rfl))
  · rw [full] at equal
    have maps : move A m a = move A m b := by
      funext p
      apply Fin.ext
      change WA0Beeper.FiniteTable.signature m ((A m).mul a (2^p.val)) = _
      rw [← (A m).mul_mod_left a, equal, (A m).mul_mod_left]
      rfl
    rw [maps]

/-- Redeem an edge against the selected path's actor, using the public keys
at the current world. Only the output certificate of the received edge is
needed. -/
theorem redeem (A : BinaryFamily) {i j : Position m} {a b : Nat}
    (same : key i a = key j b) {x y : Name (Position m)}
    (edge : y = rename (move A m a) x) (low : Covered i y) :
    y = rename (move A m b) x := by
  have equal : a % 2^i.val = b % 2^i.val := by
    have e : i = j := congrArg MoveGraphRadiusKey.Key.radius same
    subst j
    exact congrArg (fun k : MoveGraphRadiusKey.Key m => k.residue.val) same
  exact edge.trans (sameOutputs A equal x (edge ▸ low))

end MoveGraphRadiusLookup

namespace MoveAccessFrame

variable {m n : Nat}

structure World (m n : Nat) where
  budget : Position m
  coord : Fin n → Position m
  bound : ∀ i, coord i ≤ budget

def World.atRoute (w : World m n) (A : BinaryFamily) (fs : List Nat) : World m n :=
  ⟨through A fs w.budget,fun i => through A fs (w.coord i),fun i => MoveReserve.through_mono A fs (w.bound i)⟩

def World.clip (w : World m n) (b : Position m) : World m n :=
  ⟨b,fun i => min (w.coord i) b,fun _ => min_le_right _ _⟩

end MoveAccessFrame

namespace MoveAccessTrace

/-- The reserve calculation needs only the current world and head.
Typing of the live values is handled separately by the evaluator. -/
structure State (m n : Nat) where
  world : MoveAccessFrame.World m n
  head : Position m

structure Valid {m n : Nat} (_A : BinaryFamily) (s : State m n) : Prop where
  interior : s.world.budget.val < m
  ordered : Monotone s.world.coord

end MoveAccessTrace

namespace MoveSplitTransport

open MoveAccessTrace (State)

def enter (A : BinaryFamily) {m n : Nat} (s : State m n) (b : Position m) (fs : List Nat) :
    State m n :=
  ⟨(s.world.clip b).atRoute A fs, through A fs s.head⟩

end MoveSplitTransport

end LaverWA0
