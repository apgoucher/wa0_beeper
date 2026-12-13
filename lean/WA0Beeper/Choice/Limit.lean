import WA0Beeper.Choice.Tower
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-!
# Passing from arbitrarily long finite towers to WA₀

Take an ultraproduct over the lengths of the towers. Retain only sequences
lying in a *fixed* level on a large set of indices. In particular, j is
always defined one level higher. For pure formulas the truth lemma uses
elementarity of the inclusions. For bounded formulas with j it uses
transitivity instead. Both arguments work with externally ill-founded ranks.
-/

noncomputable section
namespace WA0Beeper.Choice.Limit
open LaverWA0 CutoffReflection Filter Ultrafilter

abbrev Towers := ∀ n, RankTower n
abbrev Seq (D : Towers) := ∀ n, (D n).V
local notation "U" => hyperfilter ℕ

theorem large (i : Nat) : ∀ᶠ n in U, i ≤ n :=
  (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop

variable {D : Towers}

def At (D : Towers) (i : Nat) (x : Seq D) : Prop :=
  ∀ᶠ n in U, (D n).cut i (x n)

def Name (D : Towers) := { x : Seq D // ∃ i, At D i x }

def val (x : Name D) : Seq D := x.val
theorem small (x : Name D) : ∃ i, At D i (val x) := x.property

theorem higher {i k} {x : Seq D} (h : At D i x) (le : i ≤ k) : At D k x :=
  (h.and (large k)).mono fun n hn => (D n).nested le hn.2 _ hn.1

def base (D : Towers) : Name D :=
  ⟨fun n => (D n).base.choose, 0, Eventually.of_forall fun n => (D n).base.choose_spec⟩

def eqv (D : Towers) : Setoid (Name D) where
  r x y := ∀ᶠ n in U, val x n = val y n
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h k => (h.and k).mono fun _ e => e.1.trans e.2⟩

abbrev Obj (D : Towers) := Quotient (eqv D)
def obj (x : Name D) : Obj D := Quotient.mk (eqv D) x

theorem eq_obj {x y : Name D} : obj x = obj y ↔ ∀ᶠ n in U, val x n = val y n :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := eqv D) h⟩

theorem out (x : Obj D) : obj x.out = x := Quotient.out_eq x

def mem (x y : Obj D) : Prop :=
  ∀ᶠ n in U, (D n).mem (val x.out n) (val y.out n)

theorem mem_obj (x y : Name D) :
    mem (obj x) (obj y) ↔ ∀ᶠ n in U, (D n).mem (val x n) (val y n) :=
  eventually_congr (((eq_obj.mp (out (obj x))).and (eq_obj.mp (out (obj y)))).mono
    fun _ h => by rw [h.1,h.2])

def shift (x : Name D) : Name D :=
  ⟨fun n => (D n).j (val x n), by
    obtain ⟨i,hi⟩ := small x
    exact ⟨i+1,(hi.and (large (i+1))).mono fun n h => (D n).into i h.2 _ h.1⟩⟩

def j (x : Obj D) : Obj D := obj (shift x.out)

theorem j_obj (x : Name D) : j (obj x) = obj (shift x) :=
  eq_obj.mpr ((eq_obj.mp (out (obj x))).mono fun n h => congrArg (D n).j h)

/-- Choose representatives pointwise, using the base outside the large set. -/
theorem realize {P : ∀ n, (D n).V → Prop} (h : ∀ᶠ n in U, ∃ z, P n z) :
    ∃ x : Seq D, ∀ᶠ n in U, P n (x n) := by
  classical
  let x : Seq D := fun n => if e : ∃ z, P n z then e.choose else val (base D) n
  exact ⟨x,h.mono fun n e => by simp only [x,dif_pos e]; exact e.choose_spec⟩

theorem below {x : Name D} {y : Seq D}
    (h : ∀ᶠ n in U, (D n).mem (y n) (val x n)) : ∃ i, At D i y := by
  obtain ⟨i,hi⟩ := small x
  exact ⟨i,((hi.and h).and (large i)).mono fun n e =>
    (D n).transitive e.2 e.1.1 e.1.2⟩

theorem at_below {i} {x y : Name D} (h : At D i (val x)) (a : mem (obj y) (obj x)) :
    At D i (val y) :=
  ((h.and ((mem_obj _ _).mp a)).and (large i)).mono fun n e =>
    (D n).transitive e.2 e.1.1 e.1.2

/-- Restricted universal quantification. A counterexample inside a member
of the limit also belongs to the limit. -/
theorem all_mem {x : Name D} {P : Obj D → Prop} {Q : ∀ n, (D n).V → Prop}
    (ih : ∀ y : Name D, mem (obj y) (obj x) → (P (obj y) ↔ ∀ᶠ n in U, Q n (val y n))) :
    (∀ y, mem y (obj x) → P y) ↔ ∀ᶠ n in U, ∀ y, (D n).mem y (val x n) → Q n y := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨y,hy⟩ := realize (D := D) (P := fun n z => (D n).mem z (val x n) ∧ ¬Q n z)
      ((eventually_not.mpr bad).mono fun _ hn => by simpa using hn)
    obtain ⟨hm,hn⟩ := eventually_and.mp hy
    let w : Name D := ⟨y,below hm⟩
    have hw : mem (obj w) (obj x) := (mem_obj _ _).mpr hm
    exact eventually_not.mp hn ((ih w hw).mp (h _ hw))
  · intro h y
    induction y using Quotient.inductionOn with
    | _ z =>
      intro hz
      exact (ih z hz).mpr ((h.and ((mem_obj _ _).mp hz)).mono fun _ e => e.1 _ e.2)

theorem ex_mem {x : Name D} {P : Obj D → Prop} {Q : ∀ n, (D n).V → Prop}
    (ih : ∀ y : Name D, mem (obj y) (obj x) → (P (obj y) ↔ ∀ᶠ n in U, Q n (val y n))) :
    (∃ y, mem y (obj x) ∧ P y) ↔ ∀ᶠ n in U, ∃ y, (D n).mem y (val x n) ∧ Q n y := by
  have a := all_mem (x := x) (P := fun y => ¬P y) (Q := fun n y => ¬Q n y)
    (fun y h => (not_congr (ih y h)).trans eventually_not.symm)
  simpa only [not_forall, Classical.not_imp, exists_prop, not_not, ← eventually_not] using not_congr a

abbrev tuple {r} (ρ : Fin r → Name D) (n : Nat) : Fin r → (D n).V :=
  fun a => val (ρ a) n

theorem cons {A B : Type} (f : A → B) {r} (x : A) (ρ : Fin r → A) :
    f ∘ Fin.cases x ρ = Fin.cases (f x) (f ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

def Fits (D : Towers) (i : Nat) {r} (ρ : Fin r → Name D) : Prop :=
  ∀ a, At D i (val (ρ a))

theorem fits_cons {r i} {ρ : Fin r → Name D} {x : Name D}
    (hx : At D i (val x)) (h : Fits D i ρ) : Fits D i (Fin.cases x ρ) :=
  Fin.cases hx h

theorem common {r} (ρ : Fin r → Name D) : ∃ i, Fits D i ρ := by
  induction r with
  | zero => exact ⟨0,fun a => a.elim0⟩
  | succ r ih =>
    obtain ⟨i,hi⟩ := ih (fun a => ρ a.succ)
    obtain ⟨k,hk⟩ := small (ρ 0)
    exact ⟨max i k,Fin.cases (higher hk (le_max_right ..))
      fun a => higher (hi a) (le_max_left ..)⟩

theorem fits_large {r i} {ρ : Fin r → Name D} (h : Fits D i ρ) :
    ∀ᶠ n in U, ∀ a, (D n).cut i (tuple ρ n a) :=
  eventually_all.mpr h

abbrev holds {r} (p : HF.Formula r) (ρ : Fin r → Name D) (i n : Nat) :=
  Eval (· = ·) (D n).mem ((D n).cut i) p (tuple ρ n)

theorem change_level {r i k} {ρ : Fin r → Name D} (p : HF.Formula r)
    (h : Fits D i ρ) (le : i ≤ k) :
    (∀ᶠ n in U, holds p ρ i n) ↔ ∀ᶠ n in U, holds p ρ k n := by
  induction le with
  | refl => rfl
  | @step k le ih =>
    apply ih.trans
    have fit : Fits D k ρ := fun a => higher (h a) le
    exact eventually_congr (((fits_large fit).and (large (k+1))).mono fun n e =>
      (D n).inclusion k e.2 p _ e.1)

theorem tuple_cons {r} (x : Name D) (ρ : Fin r → Name D) (n : Nat) :
    tuple (Fin.cases x ρ) n = Fin.cases (val x n) (tuple ρ n) :=
  cons (fun y => val y n) x ρ

/-- A pure formula can be evaluated in any level containing its parameters.
The forward direction for ∀ uses a witness from that very level. The converse
can raise the level to accommodate an arbitrary element of the limit. -/
theorem truth {r} (p : HF.Formula r) (ρ : Fin r → Name D) {i} (h : Fits D i ρ) :
    Eval (· = ·) mem (fun _ => True) p (obj ∘ ρ) ↔ ∀ᶠ n in U, holds p ρ i n := by
  induction p generalizing i with
  | bot => exact ⟨False.elim, fun h => h.exists.choose_spec⟩
  | eq a b => exact eq_obj
  | mem a b => exact mem_obj ..
  | imp p q ih jh => exact (imp_congr (ih ρ h) (jh ρ h)).trans eventually_imp.symm
  | all p ih =>
    constructor
    · intro ha
      by_contra bad
      obtain ⟨x,hx⟩ := realize (D := D) (P := fun n z => (D n).cut i z ∧
        ¬Eval (· = ·) (D n).mem ((D n).cut i) p (Fin.cases z (tuple ρ n)))
        ((eventually_not.mpr bad).mono fun n hn => by simpa [holds,Eval] using hn)
      obtain ⟨hi,hn⟩ := eventually_and.mp hx
      let y : Name D := ⟨x,i,hi⟩
      have fit : Fits D i (Fin.cases y ρ) := fits_cons hi h
      have hy := (ih _ fit).mp (by rw [cons]; exact ha (obj y) trivial)
      exact eventually_not.mp hn (hy.mono fun n he => by
        unfold holds at he; rw [tuple_cons] at he; exact he)
    · intro ha z _
      induction z using Quotient.inductionOn with
      | _ x =>
        obtain ⟨k,hk⟩ := small x
        have f : Fits D (max i k) ρ := fun a => higher (h a) (le_max_left ..)
        have fx : At D (max i k) (val x) := higher hk (le_max_right ..)
        have ha' := (change_level (.all p) h (le_max_left i k)).mp ha
        change Eval (· = ·) mem (fun _ => True) p (Fin.cases (obj x) (obj ∘ ρ))
        rw [← cons obj x ρ]
        apply (ih _ (fits_cons fx f)).mpr
        exact (ha'.and fx).mono fun n e => by
          unfold holds; rw [tuple_cons]; exact e.1 _ e.2

theorem sentence (D : Towers) (p : HF.Formula 0) :
    Eval (· = ·) (mem (D := D)) (fun _ => True) p Fin.elim0 ↔
    ∀ᶠ n in U, Eval (· = ·) (D n).mem ((D n).cut 0) p Fin.elim0 := by
  have e := truth (D := D) p Fin.elim0 (i := 0) (fun a => a.elim0)
  have a : (obj (D := D)) ∘ (Fin.elim0 : Fin 0 → Name D) = Fin.elim0 := funext fun a => a.elim0
  have b (n) : tuple (D := D) (Fin.elim0 : Fin 0 → Name D) n = Fin.elim0 := funext fun a => a.elim0
  simpa only [a, holds, b] using e

theorem elementary {r} (p : HF.Formula r) (ρ : Fin r → Obj D) :
    Eval (· = ·) mem (fun _ => True) p ρ ↔ Eval (· = ·) mem (fun _ => True) p (j ∘ ρ) := by
  let t : Fin r → Name D := fun a => (ρ a).out
  obtain ⟨i,h⟩ := common t
  have h' : Fits D (i+1) (shift ∘ t) := fun a =>
    ((h a).and (large (i+1))).mono fun n e => (D n).into i e.2 _ e.1
  have e : obj ∘ t = ρ := funext fun a => out (ρ a)
  have e' : obj ∘ (shift ∘ t) = j ∘ ρ := rfl
  conv_lhs => rw [← e, truth p t h]
  rw [← e', truth p _ h']
  exact eventually_congr (((fits_large h).and (large (i+1))).mono fun n q =>
    (D n).elementary i q.2 p _ q.1)

theorem moves (D : Towers) : ∃ x : Obj D, j x ≠ x := by
  obtain ⟨x,hx⟩ := realize (D := D) (P := fun n z => (D n).cut 1 z ∧ (D n).j z ≠ z)
    ((large 2).mono fun n h => (D n).moves h)
  obtain ⟨hi,hn⟩ := eventually_and.mp hx
  let y : Name D := ⟨x,1,hi⟩
  exact ⟨obj y,fun h => eventually_not.mp hn (eq_obj.mp ((j_obj y).symm.trans h))⟩

end WA0Beeper.Choice.Limit
