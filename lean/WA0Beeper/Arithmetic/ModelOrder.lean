import WA0Beeper.Arithmetic.ModelSemiring
import Mathlib.Algebra.Order.Ring.Canonical

/-! The strict order is actual membership of the internal number names.
It agrees with the additive definition of < used in the arithmetic syntax. -/

namespace WA0Beeper.Arithmetic.Model
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open SetArithmetic (Holds three)
open VonNeumannArithmetic (ex andF entry eval_entry eval_ex eval_and eval_imp eval_mem eval_eq)
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

theorem lt_iff (x y : N h F) : x < y ↔ ∃ z : N h F, x + succ z = y := by
  let ρ := Fin.cases (motive := fun _ => V) (F.name x)
    (three F.omegaSet (F.name (0 : N h F)) (F.add x))
  let p : HF.Formula 5 := .mem 1 0
  let q : HF.Formula 5 :=
    ex (andF (.mem 0 3) (andF (.imp (.eq 0 4) .bot) (entry 5 0 1)))
  let φ := andF (.imp p q) (.imp q p)
  have spec (i : N h F) :
      Holds m q (Fin.cases (F.name i) ρ) ↔ ∃ z : N h F, x + succ z = i := by
    simp only [q, eval_ex, eval_and, eval_mem, eval_imp, eval_eq, eval_entry]
    change (∃ u, m u F.omegaSet ∧ u ≠ F.name (0 : N h F) ∧
      VonNeumannArithmetic.Entry m (F.add x) u (F.name i)) ↔ _
    obtain ⟨functional,all⟩ := F.addSpec x
    constructor
    · rintro ⟨u,hu,nz,e⟩
      obtain ⟨v,rfl⟩ := (F.omegaMembers _).mp hu
      rcases cases (h := h) (F := F) v with rfl|⟨z,rfl⟩
      · exact (nz rfl).elim
      · exact ⟨z,F.injective (functional _ _ _ (all _) e)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(F.omegaMembers _).mpr ⟨succ z,rfl⟩,
        fun e => succ_ne_zero _ (F.injective e),all (succ z)⟩
  refine induct h F φ ρ (fun i => x < i ↔ ∃ z : N h F, x + succ z = i) ?_ ?_ ?_ y
  · intro i
    rw [eval_and,eval_imp,eval_imp,spec]
    exact ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.mp,p.mpr⟩⟩
  · exact iff_of_false (F.empty _) (fun ⟨z,e⟩ => succ_ne_zero _ ((add_succ x z).symm.trans e))
  · intro i ih
    rw [lt_succ]
    constructor
    · rintro (hi|rfl)
      · obtain ⟨z,rfl⟩ := ih.mp hi
        exact ⟨_,add_succ x (succ z)⟩
      · exact ⟨0,by rw [add_succ,add_zero]⟩
    · rintro ⟨z,e⟩
      rw [add_succ] at e
      have eq := succ_inj e
      rcases cases z with rfl|⟨t,rfl⟩
      · exact Or.inr ((add_zero x).symm.trans eq)
      · exact Or.inl (ih.mpr ⟨t,eq⟩)

theorem le_iff (x y : N h F) : x ≤ y ↔ ∃ z : N h F, x + z = y := by
  constructor
  · rintro (lt|rfl)
    · obtain ⟨z,hz⟩ := (lt_iff ..).mp lt
      exact ⟨_,hz⟩
    · exact ⟨0,add_zero _⟩
  · rintro ⟨z,rfl⟩
    rcases cases z with rfl|⟨z,rfl⟩
    · exact Or.inr (add_zero _).symm
    · exact Or.inl ((lt_iff ..).mpr ⟨z,rfl⟩)

theorem succ_le (x y : N h F) : succ x ≤ y ↔ x < y := by
  rw [le_iff,lt_iff]
  simp only [succ_add,add_succ]

private theorem total (x y : N h F) : x ≤ y ∨ y ≤ x := by
  let p : Formula sig [ns,ns] [] := .disj
    (.existsE ns (.equal (add (up (up here)) here) (up here)))
    (.existsE ns (.equal (add (up here) here) (up (up here))))
  refine inductArith h F p ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ (push Env.empty x)
    (fun z => x ≤ z ∨ z ≤ x) ?_ ?_ ?_ y
  · intro z
    rw [le_iff,le_iff]
    rfl
  · exact Or.inr ((le_iff ..).mpr ⟨x,zero_add x⟩)
  · rintro z (le | lt | rfl)
    · obtain ⟨t,rfl⟩ := (le_iff ..).mp le
      exact Or.inl ((le_iff ..).mpr ⟨succ t,add_succ ..⟩)
    · exact Or.inr ((succ_le ..).mpr lt)
    · exact Or.inl (Or.inl ((lt_succ ..).mpr (Or.inr rfl)))

noncomputable instance : LinearOrder (N h F) where
  lt := (· < ·)
  le_refl _ := Or.inr rfl
  le_trans x y z := by
    rintro (xy|rfl) (yz|rfl)
    · exact Or.inl (F.transitive _ _ _ xy yz)
    · exact Or.inl xy
    · exact Or.inl yz
    · exact Or.inr rfl
  le_antisymm x y := by
    rintro (xy|rfl) yx
    · rcases yx with yx|rfl
      · exact (asymm xy yx).elim
      · rfl
    · rfl
  lt_iff_le_not_ge x y := by
    constructor
    · intro xy
      refine ⟨Or.inl xy,?_⟩
      rintro (yx|rfl)
      · exact asymm xy yx
      · exact asymm xy xy
    · rintro ⟨xy,no⟩
      exact xy.elim id (fun e => (no (Or.inr e.symm)).elim)
  le_total := total
  toDecidableLE := Classical.decRel _

instance : CanonicallyOrderedAdd (N h F) where
  exists_add_of_le le := by
    obtain ⟨z,e⟩ := (le_iff ..).mp le
    exact ⟨_,e.symm⟩
  le_add_self x y := (le_iff ..).mpr ⟨y,add_comm ..⟩
  le_self_add x y := (le_iff ..).mpr ⟨y,rfl⟩

private theorem strict_mul {x y z : N h F} (pos : 0 < x) (lt : y < z) : x*y < x*z := by
  obtain ⟨v,rfl⟩ := (lt_iff ..).mp lt
  rcases cases x with rfl|⟨u,rfl⟩
  · exact (lt_irrefl _ pos).elim
  · rw [mul_add,mul_succ,add_succ]
    exact (lt_iff ..).mpr ⟨_,rfl⟩

instance : IsStrictOrderedRing (N h F) where
  zero_le_one := (le_iff ..).mpr ⟨1,zero_add _⟩
  exists_pair_ne := ⟨succ 0,0,succ_ne_zero _⟩
  add_le_add_left := by
    intro a b le c
    obtain ⟨z,rfl⟩ := (le_iff ..).mp le
    exact (le_iff ..).mpr ⟨z,by rw [add_assoc,add_assoc,add_comm c z]⟩
  le_of_add_le_add_left := by
    intro a b c le
    obtain ⟨z,eq⟩ := (le_iff ..).mp le
    rw [add_assoc, add_comm a (b+z), add_comm a c] at eq
    exact (le_iff ..).mpr ⟨z,cancel eq⟩
  mul_lt_mul_of_pos_left := fun _ hp _ _ lt => strict_mul hp lt
  mul_lt_mul_of_pos_right := by
    intro x hp y z lt
    rw [mul_comm y, mul_comm z]
    exact strict_mul hp lt

end WA0Beeper.Arithmetic.Model
