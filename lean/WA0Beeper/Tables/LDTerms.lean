import Mathlib.Logic.Relation
import Mathlib.Data.Quot

/-! One-generator LD terms and Dehornoy's comparison argument, following
Dougherty and Jech, *Finite left-distributive algebras and embedding algebras*,
§2. Expanding both terms places copies of them on the left branch of one tree. -/

namespace WA0Beeper

def LeftDistributive {X : Type*} (op : X → X → X) : Prop :=
  ∀ a b c, op a (op b c) = op (op a b) (op a c)

inductive LDTerm where
  | gen
  | app (left right : LDTerm)

namespace LDTerm

local infixl:70 " ⋆ " => app

def eval {X : Type*} (op : X → X → X) (x : X) : LDTerm → X
  | gen => x
  | a ⋆ b => op (eval op x a) (eval op x b)

def depth : LDTerm → Nat
  | gen => 0
  | a ⋆ b => max a.depth b.depth + 1

def comb : Nat → LDTerm
  | 0 => gen
  | n+1 => gen ⋆ comb n

theorem comb_depth (n : Nat) : (comb n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb, depth, ih]

/-- Any term of depth at most n acts like the generator on the nth right power. -/
theorem absorb {X : Type*} {op : X → X → X} (ld : LeftDistributive op)
    (x : X) (t : LDTerm) (n : Nat) (fit : t.depth ≤ n) :
    op (t.eval op x) ((comb n).eval op x) = (comb (n+1)).eval op x := by
  induction t generalizing n with
  | gen => rfl
  | app a b ia ib =>
    cases n with
    | zero => simp [depth] at fit
    | succ n =>
      have h := Nat.le_of_succ_le_succ fit
      have ha := Nat.le_trans (Nat.le_max_left ..) h
      have hb := Nat.le_trans (Nat.le_max_right ..) h
      change op (op _ _) _ = _
      rw [← ia n ha, ← ld, ib n hb, ia (n+1) (Nat.le_succ_of_le ha)]

inductive Step : LDTerm → LDTerm → Prop where
  | distribute (a b c) : Step (a ⋆ (b ⋆ c)) ((a ⋆ b) ⋆ (a ⋆ c))
  | left {a b} (h : Step a b) (c) : Step (a ⋆ c) (b ⋆ c)
  | right (a) {b c} (h : Step b c) : Step (a ⋆ b) (a ⋆ c)

abbrev Expands := Relation.ReflTransGen Step

theorem Expands.eval_eq {a b : LDTerm} (h : Expands a b) {X : Type*}
    {op : X → X → X} (ld : LeftDistributive op) (x : X) : a.eval op x = b.eval op x := by
  have one {s t : LDTerm} (st : Step s t) : s.eval op x = t.eval op x := by
    induction st with
    | distribute => exact ld ..
    | left _ _ ih => exact congrArg (op · _) ih
    | right _ _ ih => exact congrArg (op _) ih
  induction h with
  | refl => rfl
  | tail _ st ih => exact ih.trans (one st)

private theorem expandBoth {a b c d : LDTerm} (ab : Expands a b) (cd : Expands c d) :
    Expands (a ⋆ c) (b ⋆ d) := by
  have left : Expands (a ⋆ c) (b ⋆ c) := by
    induction ab with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (.left h c)
  apply left.trans
  induction cd with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (.right b h)

/-- Distribute the left operand down to every leaf of the right operand. -/
private def tensor (a : LDTerm) : LDTerm → LDTerm
  | gen => a ⋆ gen
  | b ⋆ c => tensor a b ⋆ tensor a c

private def develop : LDTerm → LDTerm
  | gen => gen
  | a ⋆ b => tensor (develop a) (develop b)

private theorem toTensor (a b : LDTerm) : Expands (a ⋆ b) (tensor a b) := by
  induction b with
  | gen => exact .refl
  | app b c ib ic => exact (expandBoth ib ic).head (.distribute a b c)

private theorem tensorDistrib (a b c : LDTerm) :
    Expands (tensor a (tensor b c)) (tensor (tensor a b) (tensor a c)) := by
  induction c with
  | gen => exact toTensor _ _
  | app c d ic id => exact expandBoth ic id

private theorem tensorLeft {a b : LDTerm} (h : Expands a b) (t : LDTerm) :
    Expands (tensor a t) (tensor b t) := by
  induction t with
  | gen => exact expandBoth h .refl
  | app _ _ il ir => exact expandBoth il ir

private theorem tensorRight (a : LDTerm) {b c : LDTerm} (h : Step b c) :
    Step (tensor a b) (tensor a c) := by
  induction h with
  | distribute => exact .distribute ..
  | left _ _ ih => exact .left ih _
  | right _ _ ih => exact .right _ ih

private theorem tensorBoth {a b c d : LDTerm} (ab : Expands a b) (cd : Expands c d) :
    Expands (tensor a c) (tensor b d) := by
  apply (tensorLeft ab c).trans
  induction cd with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (tensorRight b h)

private theorem toDevelop (a : LDTerm) : Expands a (develop a) := by
  induction a with
  | gen => exact .refl
  | app _ _ ia ib => exact (expandBoth ia ib).trans (toTensor ..)

private theorem stepToDevelop {a b : LDTerm} (h : Step a b) : Expands b (develop a) := by
  induction h with
  | distribute a b c =>
    exact (expandBoth (toDevelop (a ⋆ b)) (toDevelop (a ⋆ c))).trans
      (tensorBoth (.refl (a := develop a)) (toTensor (develop b) (develop c)))
  | left _ c ih => exact (expandBoth ih (toDevelop c)).trans (toTensor ..)
  | right a _ ih => exact (expandBoth (toDevelop a) ih).trans (toTensor ..)

private theorem developMono {a b : LDTerm} (h : Expands a b) : Expands (develop a) (develop b) := by
  have one {s t : LDTerm} (st : Step s t) : Expands (develop s) (develop t) := by
    induction st with
    | distribute => exact tensorDistrib ..
    | left _ _ ih => exact tensorBoth ih .refl
    | right _ _ ih => exact tensorBoth .refl ih
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.trans (one st)

private def developments (a : LDTerm) : Nat → LDTerm
  | 0 => a
  | n+1 => develop (developments a n)

private theorem cofinal {a b : LDTerm} (h : Expands a b) : ∃ n, Expands b (developments a n) := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ st ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, (stepToDevelop st).trans (developMono hn)⟩

private def Join (a b : LDTerm) := ∃ w, Expands a w ∧ Expands b w

private theorem confluence {a b c : LDTerm} (ab : Expands a b) (ac : Expands a c) : Join b c := by
  have extend (i j : Nat) (h : i ≤ j) : Expands (developments a i) (developments a j) := by
    induction h with
    | refl => exact .refl
    | step _ ih => exact ih.trans (toDevelop _)
  obtain ⟨i, hi⟩ := cofinal ab
  obtain ⟨j, hj⟩ := cofinal ac
  exact ⟨_, hi.trans (extend i (max i j) (Nat.le_max_left ..)),
    hj.trans (extend j (max i j) (Nat.le_max_right ..))⟩

private def joinSetoid : Setoid LDTerm where
  r := Join
  iseqv := {
    refl := fun a => ⟨a, .refl, .refl⟩
    symm := fun ⟨w, h, k⟩ => ⟨w, k, h⟩
    trans := by
      rintro a b c ⟨u, au, bu⟩ ⟨v, bv, cv⟩
      obtain ⟨w, uw, vw⟩ := confluence bu bv
      exact ⟨w, au.trans uw, cv.trans vw⟩ }

private abbrev Word := Quotient joinSetoid
private def word (t : LDTerm) : Word := Quotient.mk _ t

private def wordOp : Word → Word → Word := Quotient.map₂ app (by
  rintro a b ⟨u, au, bu⟩ c d ⟨v, cv, dv⟩
  exact ⟨u ⋆ v, expandBoth au cv, expandBoth bu dv⟩)

private theorem wordLD : LeftDistributive wordOp := by
  intro a b c
  induction a, b, c using Quotient.inductionOn₃ with
  | _ a b c => exact Quotient.sound ⟨_, .single (.distribute a b c), .refl⟩

private theorem evalWord (t : LDTerm) : t.eval wordOp (word gen) = word t := by
  induction t with
  | gen => rfl
  | app _ _ il ir => exact congrArg₂ wordOp il ir

/-- The successive left children of a tree, including the root. -/
inductive Prefix (s : LDTerm) : LDTerm → Prop where
  | self : Prefix s s
  | left {a} (h : Prefix s a) (b) : Prefix s (a ⋆ b)

private theorem prefixStep {s t u : LDTerm} (p : Prefix s t) (h : Step t u) :
    ∃ v, Expands s v ∧ Prefix v u := by
  induction p generalizing u with
  | self => exact ⟨_, .single h, .self⟩
  | left p b ih =>
    cases h with
    | distribute => exact ⟨_, .refl, .left (.left p _) _⟩
    | left st c =>
      obtain ⟨v, hv, pv⟩ := ih st
      exact ⟨v, hv, .left pv _⟩
    | right => exact ⟨_, .refl, .left p _⟩

private theorem prefixExpands {s t u : LDTerm} (p : Prefix s t) (h : Expands t u) :
    ∃ v, Expands s v ∧ Prefix v u := by
  induction h with
  | refl => exact ⟨s, .refl, p⟩
  | tail _ st ih =>
    obtain ⟨v, hv, pv⟩ := ih
    obtain ⟨v', vv', pv'⟩ := prefixStep pv st
    exact ⟨v', hv.trans vv', pv'⟩

/-- Expansions of any two terms occur on the same left branch. -/
theorem commonPrefixes (a b : LDTerm) :
    ∃ w a' b', Expands a a' ∧ Expands b b' ∧ Prefix a' w ∧ Prefix b' w := by
  let n := max a.depth b.depth
  have absorbs (t : LDTerm) (h : t.depth ≤ n) : word (t ⋆ comb n) = word (comb (n+1)) := by
    change wordOp (word t) (word (comb n)) = _
    simpa only [evalWord] using absorb wordLD (word gen) t n h
  obtain ⟨w, aw, bw⟩ : Join (a ⋆ comb n) (b ⋆ comb n) :=
    Quotient.exact ((absorbs a (Nat.le_max_left ..)).trans (absorbs b (Nat.le_max_right ..)).symm)
  obtain ⟨a', ha, pa⟩ := prefixExpands (.left (.self (s := a)) _) aw
  obtain ⟨b', hb, pb⟩ := prefixExpands (.left (.self (s := b)) _) bw
  exact ⟨w, a', b', ha, hb, pa, pb⟩

end LDTerm
end WA0Beeper
