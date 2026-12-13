import WA0Beeper.Arithmetic.ModelOrder

/-!
# Internal Euclidean division

Induction in the number sort proves existence of quotient and remainder.
A strict comparison of distinct quotients proves uniqueness of the
remainder. This supplies the order and remainder interface needed to
interpret the bounded table tests in any model of ZF + WA₀.
-/

noncomputable section
namespace WA0Beeper.Arithmetic

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel RawEndpoint
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

namespace Model

theorem le_succ (x : N h F) : x ≤ succ x := by rw [succ_eq]; exact le_self_add

theorem succ_mono {x y : N h F} (le : x ≤ y) : succ x ≤ succ y :=
  (succ_le ..).mpr ((lt_succ ..).mpr le)

theorem pos_of_ne_zero {x : N h F} (ne : x ≠ 0) : 0 < x :=
  lt_of_le_of_ne zero_le ne.symm

/-- The bounded graph, read directly as an arithmetic predicate. -/
def IsRem (a d z : N h F) : Prop :=
  (d = 0 ∨ z < d) ∧ ∃ q : N h F, q ≤ a ∧ z + d*q = a

/-- Reinterpret the order abbreviation before defining the remainder. -/
theorem eval_lt (h : SatisfiesZFWA0 m j) (F : Numbers m I)
    {B : Context} (x y : Expr B) (η : Valuation I B) :
    (lt x y).satisfies η ↔ (show N h F from value x η) < (show N h F from value y η) := by
  change (∃ z : Number I, Number.add I (value (up x) (push η z)) (Number.succ I z) =
    value (up y) (push η z)) ↔ _
  simp only [value_up]
  exact (lt_iff (h := h) (F := F) (value x η) (value y η)).symm

private theorem eval_rem (h : SatisfiesZFWA0 m j) (F : Numbers m I)
    {B : Context} (a d z : Expr B) (η : Valuation I B) :
    (Delta.remEq a d z).raw.satisfies η ↔
      IsRem (h := h) (F := F) (value a η) (value d η) (value z η) := by
  change ((value d η = Number.zero I ∨ (lt z d).satisfies η) ∧
    ∃ q : Number I, (lt here (up (suc a))).satisfies (push η q) ∧
      value (add (up z) (mul (up d) here)) (push η q) = value (up a) (push η q)) ↔ _
  simp only [eval_lt h F, value_up, value_here, value_suc, value_add, value_mul]
  apply and_congr Iff.rfl
  apply exists_congr
  intro q
  exact and_congr (lt_succ ..) Iff.rfl

theorem exists_rem (a d : N h F) : ∃ z, IsRem a d z := by
  let body : Delta [ns,ns,ns] := .remEq (up here) (up (up here)) here
  let p : Formula sig [ns,ns] [] := .existsE ns body.raw
  refine inductArith h F p ⟨rfl,body.bounded.arithmetic⟩ (push Env.empty d)
    (fun x => ∃ z, IsRem x d z) ?_ ?_ ?_ a
  · intro x
    apply exists_congr
    intro z
    exact eval_rem h F (up here) (up (up here)) here (push (push (push Env.empty d) x) z)
  · refine ⟨0,?_,0,le_rfl,by rw [mul_zero,add_zero]⟩
    exact (eq_or_ne d 0).imp_right pos_of_ne_zero
  · rintro x ⟨z,lt,q,le,e⟩
    by_cases hd : d = 0
    · exact ⟨succ z,Or.inl hd,q,le.trans (le_succ x),by rw [succ_add,e]⟩
    have bound : succ z ≤ d := (succ_le ..).mpr (lt.resolve_left hd)
    rcases bound.eq_or_lt with rfl|hlt
    · refine ⟨0, Or.inr (pos_of_ne_zero hd), succ q, succ_mono le, ?_⟩
      rw [zero_add, mul_succ, add_comm, succ_add, e]
    · exact ⟨succ z,Or.inr hlt,q,le.trans (le_succ x),by rw [succ_add,e]⟩

private theorem smaller {z d q t w : N h F} (zd : z < d) (lt : q < t) :
    z + d*q < w + d*t := by
  calc
    z + d*q < d + d*q := add_lt_add_left zd _
    _ = d * succ q := by rw [mul_succ,add_comm]
    _ ≤ d*t := mul_le_mul_of_nonneg_left ((succ_le ..).mpr lt) zero_le
    _ ≤ w + d*t := le_add_self

theorem IsRem.unique {a d z w : N h F} (hz : IsRem a d z) (hw : IsRem a d w) : z = w := by
  obtain ⟨l,q,_,e⟩ := hz
  obtain ⟨r,t,_,f⟩ := hw
  by_cases hd : d = 0
  · rw [hd,zero_mul,add_zero] at e f
    exact e.trans f.symm
  rcases lt_trichotomy q t with lt|rfl|gt
  · exact (ne_of_lt (smaller (w := w) (l.resolve_left hd) lt) (e.trans f.symm)).elim
  · exact cancel (e.trans f.symm)
  · exact (ne_of_lt (smaller (w := z) (r.resolve_left hd) gt) (f.trans e.symm)).elim

instance : Mod (N h F) := ⟨fun a d => (exists_rem a d).choose⟩

theorem rem_spec (a d : N h F) : IsRem a d (a % d) := (exists_rem a d).choose_spec

theorem rem_iff (a d z : N h F) : IsRem a d z ↔ a % d = z :=
  ⟨fun e => (rem_spec a d).unique e,fun e => e ▸ rem_spec a d⟩

instance : Div (N h F) := ⟨fun a d => (rem_spec a d).2.choose⟩

theorem div_le (a d : N h F) : a / d ≤ a := (rem_spec a d).2.choose_spec.1

theorem mod_add_div (a d : N h F) : a % d + d * (a / d) = a :=
  (rem_spec a d).2.choose_spec.2

theorem mod_le (a d : N h F) : a % d ≤ a :=
  (le_iff ..).mpr ⟨_,mod_add_div a d⟩

theorem mod_lt (a : N h F) {d : N h F} (hd : 0 < d) : a % d < d :=
  (rem_spec a d).1.resolve_left (ne_of_gt hd)

end Model

/-- The model's order is membership of its internal finite ordinals. Its
remainder function uses internal division even for nonstandard arguments. -/
def modelNumberSystem (h : SatisfiesZFWA0 m j) (F : Numbers m I) : NumberSystem I where
  lt x y := (show Model.N h F from x) < (show Model.N h F from y)
  rem x y := (show Model.N h F from x) % (show Model.N h F from y)
  lt_spec x y := (Model.lt_iff (h := h) (F := F) x y).symm
  rem_spec a d z := by
    apply Iff.trans _ (Model.rem_iff (h := h) (F := F) a d z)
    apply and_congr Iff.rfl
    apply exists_congr
    intro q
    exact and_congr (Model.lt_succ (h := h) (F := F) q a) Iff.rfl
  rem_bound a d := (Model.lt_succ ..).mpr (Model.mod_le (h := h) (F := F) a d)

end WA0Beeper.Arithmetic
