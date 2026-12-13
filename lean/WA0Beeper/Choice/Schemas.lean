import WA0Beeper.Choice.Limit

/-! # The axiom schemata in the bounded part of the ultraproduct -/
noncomputable section
namespace WA0Beeper.Choice.Limit
open LaverWA0 CutoffReflection Filter Ultrafilter Restriction

local notation "U" => hyperfilter ℕ

variable {D : Towers}

abbrev coord (ρ : Nat → Name D) (n : Nat) := fun a => val (ρ a) n

def term (ρ : Nat → Name D) : Restriction.Term → Name D
  | .var a => ρ a
  | .appJ t => shift (term ρ t)

theorem term_obj (ρ : Nat → Name D) (t : Restriction.Term) :
    t.eval j (obj ∘ ρ) = obj (term ρ t) := by
  induction t with
  | var => rfl
  | appJ t ih => rw [Term.eval, ih, j_obj]; rfl

theorem term_val (ρ : Nat → Name D) (t : Restriction.Term) (n : Nat) :
    t.eval (D n).j (coord ρ n) = val (term ρ t) n := by
  induction t with
  | var => rfl
  | appJ t ih => rw [Term.eval, ih]; rfl

theorem obj_assign (ρ : Nat → Name D) (k : Nat) (x : Name D) :
    obj ∘ assign ρ k x = assign (obj ∘ ρ) k (obj x) := by
  funext a; by_cases h : a = k <;> simp [assign,h]

theorem coord_assign (ρ : Nat → Name D) (k : Nat) (x : Name D) (n : Nat) :
    coord (assign ρ k x) n = assign (coord ρ n) k (val x n) := by
  funext a; by_cases h : a = k <;> simp [assign,coord,h]

/-- There is no bound on the ranks of the entire environment. Each
individual bounded quantifier is controlled by the name of its bound. -/
theorem bounded_truth (p : Restriction.Bounded) (ρ : Nat → Name D) :
    p.Holds mem j (obj ∘ ρ) ↔ ∀ᶠ n in U, p.Holds (D n).mem (D n).j (coord ρ n) := by
  induction p generalizing ρ with
  | eq a b => simp only [Bounded.Holds, term_obj, term_val, eq_obj]
  | mem a b => simp only [Bounded.Holds, term_obj, term_val, mem_obj]
  | neg p ih => exact (not_congr (ih ρ)).trans eventually_not.symm
  | conj p q ih jh => exact (and_congr (ih ρ) (jh ρ)).trans eventually_and.symm
  | disj p q ih jh => exact (or_congr (ih ρ) (jh ρ)).trans eventually_or.symm
  | exMem a t p ih =>
    simp only [Bounded.Holds,term_obj,term_val]
    apply ex_mem
    intro y _
    simpa only [obj_assign, coord_assign] using ih (assign ρ a y)
  | allMem a t p ih =>
    simp only [Bounded.Holds,term_obj,term_val]
    apply all_mem
    intro y _
    simpa only [obj_assign, coord_assign] using ih (assign ρ a y)

theorem boundedSep (D : Towers) : BoundedSeparation (mem (D := D)) j := by
  intro p env a
  let ρ := fun i => (env i).out
  have hρ : obj ∘ ρ = env := funext fun i => out (env i)
  rw [← hρ, ← out a]
  let x := a.out
  obtain ⟨i,hi⟩ := small x
  let b := fun n => ((D n).bounded p (coord ρ n) (val x n)).choose
  have hb (n) := ((D n).bounded p (coord ρ n) (val x n)).choose_spec
  have hs : At D i b := (hi.and (large i)).mono fun n h =>
    (D n).subsets h.2 h.1 (fun z e => ((hb n z).mp e).1)
  let y : Name D := ⟨b,i,hs⟩
  refine ⟨obj y,fun w => ?_⟩
  rw [← out w,mem_obj,mem_obj,← obj_assign,bounded_truth,← eventually_and]
  exact eventually_congr (Eventually.of_forall fun n => by
    rw [coord_assign]; exact hb n (val w.out n))

/-- The pure formula and its ambient set have a common level. -/
theorem fitWith {r} (ρ : Fin r → Name D) (x : Name D) :
    ∃ i, Fits D i ρ ∧ At D i (val x) := by
  obtain ⟨k,hk⟩ := common ρ
  obtain ⟨l,hl⟩ := small x
  exact ⟨max k l,fun a => higher (hk a) (le_max_left ..),higher hl (le_max_right ..)⟩

theorem separation {r} (p : HF.Formula (r+1)) (ρ : Fin r → Name D) (x : Name D) :
    ∃ b, ∀ y, mem y b ↔ mem y (obj x) ∧
      Eval (· = ·) mem (fun _ => True) p (Fin.cases y (obj ∘ ρ)) := by
  obtain ⟨i,hρ,hx⟩ := fitWith ρ x
  obtain ⟨b,hb⟩ := realize (D := D) (P := fun n b => (D n).cut i b ∧ ∀ y,
    (D n).mem y b ↔ (D n).mem y (val x n) ∧
    Eval (· = ·) (D n).mem ((D n).cut i) p (Fin.cases y (tuple ρ n)))
    (((fits_large hρ).and (hx.and (large i))).mono fun n h =>
      (D n).separation i h.2.2 p _ h.1 _ h.2.1)
  obtain ⟨hs,he⟩ := eventually_and.mp hb
  let w : Name D := ⟨b,i,hs⟩
  refine ⟨obj w,fun z => ?_⟩
  rw [← out z]
  let y := z.out
  have hh : mem (obj y) (obj w) ↔ mem (obj y) (obj x) ∧ ∀ᶠ n in U, holds p (Fin.cases y ρ) i n := by
    rw [mem_obj,mem_obj,← eventually_and]
    exact eventually_congr (he.mono fun n h => by unfold holds; rw [tuple_cons]; exact h _)
  apply hh.trans
  by_cases hy : mem (obj y) (obj x)
  · rw [← cons obj y ρ,truth p _ (fits_cons (at_below hx hy) hρ)]
  · exact ⟨fun h => (hy h.1).elim,fun h => (hy h.1).elim⟩

/-- Existential truth can be witnessed at the same level as the parameters.
This is where elementarity, beyond transitivity, is needed for Collection. -/
theorem exists_truth {r i} (p : HF.Formula (r+1)) (ρ : Fin r → Name D) (h : Fits D i ρ) :
    (∃ z, Eval (· = ·) mem (fun _ => True) p (Fin.cases z (obj ∘ ρ))) ↔
    ∀ᶠ n in U, ∃ z, (D n).cut i z ∧
      Eval (· = ·) (D n).mem ((D n).cut i) p (Fin.cases z (tuple ρ n)) := by
  have e := not_congr (truth (.all (.imp p .bot)) ρ h)
  rw [← eventually_not] at e
  simpa [holds,Eval] using e

theorem collection {r} (p : HF.Formula (r+2)) (ρ : Fin r → Name D) (x : Name D)
    (tot : ∀ y, mem y (obj x) → ∃ z,
      Eval (· = ·) mem (fun _ => True) p (Fin.cases z (Fin.cases y (obj ∘ ρ)))) :
    ∃ b, ∀ y, mem y (obj x) → ∃ z, mem z b ∧
      Eval (· = ·) mem (fun _ => True) p (Fin.cases z (Fin.cases y (obj ∘ ρ))) := by
  obtain ⟨i,hρ,hx⟩ := fitWith ρ x
  let Q := fun n (y z : (D n).V) =>
    Eval (· = ·) (D n).mem ((D n).cut i) p (Fin.cases z (Fin.cases y (tuple ρ n)))
  have ht : ∀ᶠ n in U, ∀ y, (D n).mem y (val x n) → ∃ z, (D n).cut i z ∧ Q n y z := by
    refine (all_mem (x := x) (P := fun y => ∃ z,
      Eval (· = ·) mem (fun _ => True) p (Fin.cases z (Fin.cases y (obj ∘ ρ)))) ?_).mp tot
    intro y hy
    simpa only [cons,tuple_cons,Q] using exists_truth p _ (fits_cons (at_below hx hy) hρ)
  obtain ⟨b,hb⟩ := realize (D := D) (P := fun n b => (D n).cut i b ∧ ∀ y,
    (D n).mem y (val x n) → ∃ z, (D n).mem z b ∧ Q n y z)
    ((((fits_large hρ).and (hx.and (large i))).and ht).mono fun n h =>
      (D n).collection i h.1.2.2 p _ h.1.1 _ h.1.2.1 h.2)
  obtain ⟨hs,he⟩ := eventually_and.mp hb
  let w : Name D := ⟨b,i,hs⟩
  refine ⟨obj w,(all_mem (x := x) (Q := fun n y => ∃ z, (D n).mem z (b n) ∧ Q n y z) ?_).mpr he⟩
  intro y hy
  apply ex_mem (x := w)
  intro z hz
  have hw : At D i (val w) := hs
  simpa only [cons,holds,tuple_cons,Q] using
    truth p _ (fits_cons (at_below hw hz) (fits_cons (at_below hx hy) hρ))

theorem wholeness (D : Towers) : HereditaryModel.SatisfiesZFWA0 (mem (D := D)) j where
  core a := (sentence D _).mpr (Eventually.of_forall fun n => (D n).core a)
  moves := moves D
  elementary := elementary
  boundedSeparation := boundedSep D
  separation := by
    intro r p ρ a
    have e : obj ∘ (fun i => (ρ i).out) = ρ := funext fun i => out (ρ i)
    rw [← e, ← out a]
    exact separation p _ _
  collection := by
    intro r p a ρ
    have e : obj ∘ (fun i => (ρ i).out) = ρ := funext fun i => out (ρ i)
    rw [← e, ← out a]
    exact collection p _ _

end WA0Beeper.Choice.Limit
