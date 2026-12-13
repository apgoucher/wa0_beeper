import WA0Beeper.Theory.Recursion
import WA0Beeper.Arithmetic.ModelInduction

/-!
# Iterating a definable operation on a set

The values need not be numbers. We use the least relation from the
model's ω to the specified set containing the initial pair and closed
under the step rule. At a fixed index, deleting any competing values
again leaves a closed relation, so the value there is unique.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.Embeddings

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel VonNeumannArithmetic
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)
open WA0Beeper.Arithmetic Arithmetic.Model
open SetArithmetic (Holds rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure.{0,0,0,0} sig}
  (h : SatisfiesZFWA0 m j) (F : Numbers m I)

open WA0Beeper.Theory.Sets (env graph)

namespace Iteration

private def Closed (s start : V) (f : V → V) (g : V) :=
  Entry m g (F.name (0 : N h F)) start ∧
    ∀ i : N h F, ∀ x, m x s → Entry m g (F.name i) x → Entry m g (F.name (Model.succ i)) (f x)

/-- At the innermost position the slots hold k, y, x, i, g, three
auxiliaries, ω, s, 0, start and the parameters of the step formula. -/
private def slots {n} : Fin (n+2) → Fin (n+12) :=
  Fin.cases 2 (Fin.cases 1
    (fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ))

private def least {n} (p : HF.Formula (n+2)) : HF.Formula (n+7) :=
  let step : HF.Formula (n+12) := .imp (.mem 3 8) (.imp (.mem 2 9) (.imp (.mem 1 9)
    (.imp (VonNeumannArithmetic.entry 4 3 2) (.imp (successor 3 0)
      (.imp (rename slots p) (VonNeumannArithmetic.entry 4 0 1))))))
  let closed : HF.Formula (n+8) := andF (VonNeumannArithmetic.entry 0 6 7)
    (.all (.all (.all (.all step))))
  .all (.imp closed (VonNeumannArithmetic.entry 0 1 2))

variable (s start : V) (hs : m start s) (f : V → V) (closure : ∀ x, m x s → m (f x) s)

include closure in
private theorem least_spec {n} (p : HF.Formula (n+2)) (ρ : Fin n → V)
    (spec : ∀ x y, m x s → m y s → (Holds m p (Fin.cases x (Fin.cases y ρ)) ↔ f x = y))
    (u v w : V) :
    Holds m (least p) (env u v w F.omegaSet s (Fin.cases (F.name (0 : N h F)) (Fin.cases start ρ))) ↔
      ∀ g, Closed h F s start f g → Entry m g u v := by
  let η := env u v w F.omegaSet s (Fin.cases (F.name (0 : N h F)) (Fin.cases start ρ))
  have ren (k y x i g : V) :
      (Fin.cases k (Fin.cases y (Fin.cases x (Fin.cases i (Fin.cases g η)))) :
        Fin (n+12) → V) ∘ slots = Fin.cases x (Fin.cases y ρ) := by
    funext t
    exact Fin.cases rfl (fun r => Fin.cases rfl (fun _ => rfl) r) t
  change Holds m (least p) η ↔ _
  simp only [least,eval_all,eval_imp,eval_and,eval_entry,eval_mem,eval_succ,holds_rename,ren]
  apply forall_congr'
  intro g
  apply imp_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro step i x hx e
    exact step _ x (f x) (F.name (Model.succ i)) ((F.omegaMembers _).mpr ⟨i,rfl⟩)
      hx (closure _ hx) e (F.successor i) ((spec _ _ hx (closure _ hx)).mpr rfl)
  · intro step i x y k hi hx hy e succ rel
    obtain ⟨i,rfl⟩ := (F.omegaMembers _).mp hi
    have eq : F.name (Model.succ (show N h F from i)) = k := by
      apply (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality) _ trivial _ trivial
      exact fun a _ => (F.successor i a).trans (succ a).symm
    have xy : f x = y := (spec x y hx hy).mp rel
    change Entry m g k y
    rw [← eq,← xy]
    exact step i x hx e

private def Single (g i : V) := ∃ y, Entry m g i y ∧ ∀ z, Entry m g i z → y = z

include hs closure in
private theorem total (g : V)
    (read : ∀ i y, Entry m g i y ↔ m i F.omegaSet ∧ m y s ∧
      ∀ b, Closed h F s start f b → Entry m b i y) :
    Closed h F s start f g ∧ ∀ i : N h F, Single (m := m) g (F.name i) := by
  have member (i : N h F) := (F.omegaMembers _).mpr ⟨i,rfl⟩
  have closed : Closed h F s start f g := by
    refine ⟨(read _ _).mpr ⟨member 0,hs,fun _ k => k.1⟩,?_⟩
    intro i x hx e
    exact (read _ _).mpr ⟨member _,closure _ hx,fun b k => k.2 i x hx (((read _ _).mp e).2.2 b k)⟩
  have single (i : N h F) (y : V) (e : Entry m g (F.name i) y)
      (base : 0 = i → start = y)
      (step : ∀ u : N h F, ∀ x, Entry m g (F.name u) x → Model.succ u = i → f x = y) :
      Single (m := m) g (F.name i) := by
    let q : HF.Formula 8 := andF (VonNeumannArithmetic.entry 5 0 1) (.imp (.eq 0 6) (.eq 1 7))
    obtain ⟨b,hb⟩ := graph h F.omegaSet s q (SetArithmetic.three g (F.name i) y)
      (fun t z => Entry m g t z ∧ (t = F.name i → z = y))
      (by intro t z _; simp only [q,eval_and,eval_entry,eval_imp,eval_eq]; rfl)
    have keep : Closed h F s start f b := by
      refine ⟨(hb _ _).mpr ⟨member 0,hs,closed.1,fun e => base (F.injective e)⟩,?_⟩
      intro u x hx e
      have old := ((hb _ _).mp e).2.2.1
      exact (hb _ _).mpr ⟨member _,closure _ hx,closed.2 u x hx old,fun eq =>
        step u x old (F.injective eq)⟩
    refine ⟨y,e,fun z hz => ?_⟩
    have kept := ((read _ _).mp hz).2.2 b keep
    exact (((hb _ _).mp kept).2.2.2 rfl).symm
  let φ : HF.Formula 2 := ex (andF (VonNeumannArithmetic.entry 2 1 0)
    (.all (.imp (VonNeumannArithmetic.entry 3 2 0) (.eq 1 0))))
  refine ⟨closed,Model.induct h F φ (fun _ => g)
    (fun i => Single (m := m) g (F.name i)) ?_ ?_ ?_⟩
  · intro i
    simp only [φ,eval_ex,eval_and,eval_entry,eval_all,eval_imp,eval_eq]
    rfl
  · exact single 0 start closed.1 (fun _ => rfl)
      (fun u _ _ hu => False.elim (Model.succ_ne_zero u hu))
  · rintro i ⟨y,hy,unique⟩
    have mem := ((read _ _).mp hy).2.1
    apply single _ _ (closed.2 i y mem hy) (fun e => False.elim (Model.succ_ne_zero i e.symm))
    intro v z hz hv
    rw [Model.succ_inj hv] at hz
    exact congrArg f (unique z hz).symm

end Iteration

open Iteration

/-- A single set of pairs giving all iterates, including those at the
nonstandard indices of the number structure. -/
theorem iteration (s start : V) (hs : m start s) (f : V → V)
    (closure : ∀ x, m x s → m (f x) s) {n : Nat} (p : HF.Formula (n+2)) (ρ : Fin n → V)
    (spec : ∀ x y, m x s → m y s → (Holds m p (Fin.cases x (Fin.cases y ρ)) ↔ f x = y)) :
    ∃ g : V, ∃ power : N h F → V, (∀ i, m (power i) s) ∧ power 0 = start ∧
      (∀ i, power (Model.succ i) = f (power i)) ∧
      ∀ i : N h F, ∀ y, Entry m g (F.name i) y ↔ y = power i := by
  let η : Fin (n+2) → V := Fin.cases (F.name (0 : N h F)) (Fin.cases start ρ)
  let P (i y : V) := ∀ r, Closed h F s start f r → Entry m r i y
  have test : ∃ q : HF.Formula ((n+2)+5), ∀ i y w,
      Holds m q (env i y w F.omegaSet s η) ↔ P i y := by
    refine ⟨least p,?_⟩
    exact least_spec h F s start f closure p ρ spec
  obtain ⟨q,hq⟩ := test
  obtain ⟨g,hg⟩ := graph h F.omegaSet s (n := n+2) q η P hq
  obtain ⟨closed,unique⟩ := total h F s start hs f closure g hg
  let power (i : N h F) := (unique i).choose
  have e (i : N h F) : Entry m g (F.name i) (power i) := (unique i).choose_spec.1
  have mem (i : N h F) := ((hg ..).mp (e i)).2.1
  exact ⟨g,power,mem,(unique _).choose_spec.2 _ closed.1,
    fun i => (unique _).choose_spec.2 _ (closed.2 i _ (mem i) (e i)),
    fun i y => ⟨fun rel => ((unique i).choose_spec.2 y rel).symm,fun eq => eq.symm ▸ e i⟩⟩

end WA0Beeper.DoughertyJech.Embeddings
