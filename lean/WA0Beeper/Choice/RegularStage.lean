import WA0Beeper.Choice.Stages

/-!
# Bounding images of small sets at regular stages

At the critical ordinal κ, each element of Vα for α < κ is fixed.
Consequently the image under j of a partial function from Vα to κ
takes no new values on Vα. Its range is bounded by κ inside j(κ).
Elementarity reflects this bound strictly below κ.
-/

noncomputable section
namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open Theory (IsOrdinal ordinalFormula eval_ordinal)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The image bound uses arbitrary sets of sufficiently low rank as
domains. No well-ordering of those sets is assumed. -/
structure Regular (H : Hierarchy m) (σ : V) : Prop where
  ord : IsOrdinal m σ
  nonempty : ∃ i, m i σ
  limit : ∀ α, m α σ → ∃ β, m α β ∧ m β σ
  bound : ∀ α, m α σ → ∀ R, Functional m R → ∃ β, m β σ ∧
    ∀ d i, m d (H.level α) → m i σ → Entry m R d i → m i β

private def boundF : HF.Formula 3 :=
  -- At the innermost test the slots are [i,d,β,R,U,σ].
  ex (andF (.mem 0 3) (.all (.all (.imp (.mem 1 4)
    (.imp (.mem 0 5) (.imp (entry 3 1 0) (.mem 0 2)))))))

private theorem bound_spec (R U σ : V) :
    Holds m boundF (three R U σ) ↔
      ∃ β, m β σ ∧ ∀ d i, m d U → m i σ → Entry m R d i → m i β := by
  simp only [boundF,eval_ex,eval_and,eval_mem,eval_all,eval_imp,eval_entry]
  rfl

def regularFormula (H : Hierarchy m) : HF.Formula 1 :=
  -- After binding α and U, use U = Vα in the bound formula.
  let test : HF.Formula 3 := .all (.imp (functional 0) (rename (three 0 1 3) boundF))
  andF (ordinalFormula 0) <| andF (ex (.mem 0 1)) <|
    andF (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0) (.mem 0 2)))))
      (.all (.imp (.mem 0 1) (ex (andF (rename (two 0 1) H.level_def.choose) test))))

theorem regular_spec (H : Hierarchy m) (σ : V) :
    Holds m (regularFormula H) (fun _ => σ) ↔ Regular H σ := by
  have e (U α : V) : three U α σ ∘ two (0 : Fin 3) 1 = two U α :=
    funext (Fin.cases rfl fun _ => rfl)
  have f (R U α : V) : Fin.cases R (three U α σ) ∘ three (0 : Fin 4) 1 3 = three R U σ :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  simp only [regularFormula,eval_and,eval_ordinal,eval_ex,eval_mem,eval_all,eval_imp,
    eval_functional,holds_rename]
  have step (U α : V) : Holds m H.level_def.choose
      (Fin.cases U (Fin.cases α (fun _ : Fin 1 => σ)) ∘ two (0 : Fin 3) 1) ↔ U = H.level α := by
    change Holds m _ (three U α σ ∘ two (0 : Fin 3) 1) ↔ _
    rw [e,H.level_def.choose_spec]
  have endTest (R U α : V) : Holds m boundF
      (Fin.cases R (Fin.cases U (Fin.cases α (fun _ : Fin 1 => σ))) ∘ three (0 : Fin 4) 1 3) ↔
      ∃ β, m β σ ∧ ∀ d i, m d U → m i σ → Entry m R d i → m i β := by
    change Holds m _ (Fin.cases R (three U α σ) ∘ three (0 : Fin 4) 1 3) ↔ _
    rw [f,bound_spec]
  simp only [step,endTest,exists_eq_left]
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩,
    fun t => ⟨t.ord,t.nonempty,t.limit,t.bound⟩⟩

namespace Ground.StageSystem
variable {G : Ground m j} {ρ κ : V} (D : G.StageSystem ρ κ)
include D

private theorem below_fixed (α : V) (ha : m α κ) : j α = α :=
  (G.fixed _).mpr ((D.base α (D.initial.1.descend ha)).mpr ha)

theorem regular : Regular (Cumulative.ofModel G.theory) κ := by
  let H := Cumulative.ofModel G.theory
  refine ⟨D.initial.1,⟨ρ,D.initial.2.1⟩,D.initial.2.2.1,?_⟩
  intro α ha R func
  have low : j (H.level α) = H.level α := by
    rw [← Hierarchy.commute G.theory H.level_def,D.below_fixed α ha]
  have fixed (d) (hd : m d (H.level α)) := (G.fixed _).mpr
    (G.transitive ((G.fixed _).mp low) hd)
  have fn : Functional m (j R) := (eval_functional m 0 (j ∘ (fun _ : Fin 1 => R))).mp
    ((G.theory.elementary _ _).mp ((eval_functional m _ _).mpr func))
  have e : j ∘ three R (H.level α) κ = three (j R) (H.level α) (j κ) :=
    funext (Fin.cases rfl fun i => Fin.cases low (fun _ => rfl) i)
  apply (bound_spec R (H.level α) κ).mp
  apply (G.theory.elementary _ _).mpr
  rw [e]
  apply (bound_spec _ _ _).mpr
  refine ⟨κ,D.moves,?_⟩
  intro d i hd hi di
  let p : HF.Formula 3 := ex (andF (.mem 0 3) (entry 1 2 0))
  have test (r x b : V) : Holds m p (three r x b) ↔ ∃ z, m z b ∧ Entry m r x z := by
    simp only [p,eval_ex,eval_and,eval_mem,eval_entry]
    rfl
  have fd := fixed d hd
  have step := G.theory.elementary p (three R d κ)
  rw [show j ∘ three R d κ = three (j R) d (j κ) from
    funext (Fin.cases rfl fun l => Fin.cases fd (fun _ => rfl) l)] at step
  obtain ⟨z,hz,dz⟩ := (test R d κ).mp (step.mpr ((test _ _ _).mpr ⟨i,hi,di⟩))
  have dz' : Entry m (j R) (j d) (j z) := (eval_entry m 0 1 2 (j ∘ three R d z)).mp
    ((G.theory.elementary _ _).mp ((eval_entry m _ _ _ _).mpr dz))
  rw [fd,D.below_fixed z hz] at dz'
  exact (fn d _ _ dz' di) ▸ hz

/-- The two tests can be imposed simultaneously. At κ, reflect κ itself
as a witness between α and j(κ). The resulting universal statement
then transfers to each critical iterate. -/
theorem cofinal_regular_stages (n : Nat) :
    ∀ α, m α (j^[n] κ) → ∃ σ, m σ (j^[n] κ) ∧ m α σ ∧
      Stage (Cumulative.ofModel G.theory) ρ σ ∧ Regular (Cumulative.ofModel G.theory) σ := by
  let H := Cumulative.ofModel G.theory
  let p : HF.Formula 3 := ex (andF (.mem 0 2) (andF (.mem 1 0)
    (andF (rename (two 0 3) (stageFormula H)) (rename (fun _ => 0) (regularFormula H)))))
  have spec (α γ : V) : Holds m p (three α γ ρ) ↔
      ∃ σ, m σ γ ∧ m α σ ∧ Stage H ρ σ ∧ Regular H σ := by
    simp only [p,eval_ex,eval_and,eval_mem,holds_rename]
    apply exists_congr
    intro σ
    have e : Fin.cases σ (three α γ ρ) ∘ two (0 : Fin 4) 3 = two σ ρ :=
      funext (Fin.cases rfl fun _ => rfl)
    have f : Fin.cases σ (three α γ ρ) ∘ (fun _ : Fin 1 => (0 : Fin 4)) = fun _ => σ := rfl
    rw [e,f,stage_spec,regular_spec]
    rfl
  have fρ := D.below_fixed ρ D.initial.2.1
  let q : HF.Formula 2 := .all (.imp (.mem 0 1) p)
  have test (γ : V) : Holds m q (two γ ρ) ↔ ∀ α, m α γ → Holds m p (three α γ ρ) := by
    rw [eval_all]
    exact forall_congr' fun α => (eval_imp ..)
  have start : Holds m q (two κ ρ) := by
    apply (test _).mpr
    intro α ha
    apply (G.theory.elementary _ _).mpr
    rw [show j ∘ three α κ ρ = three α (j κ) ρ from
      funext (Fin.cases (D.below_fixed α ha) fun i => Fin.cases rfl (fun _ => fρ) i)]
    exact (spec ..).mpr ⟨κ,D.moves,ha,D.initial,D.regular⟩
  have endTest := (G.iterate_elementary n q _).mp start
  rw [show j^[n] ∘ two κ ρ = two (j^[n] κ) ρ from
    funext (Fin.cases rfl fun _ => Function.iterate_fixed fρ n)] at endTest
  exact fun α ha => (spec ..).mp ((test _).mp endTest α ha)

theorem cofinal_regular : ∀ α, m α κ → ∃ σ, m σ κ ∧ m α σ ∧
    Regular (Cumulative.ofModel G.theory) σ := by
  intro α ha
  obtain ⟨σ,lt,gt,_,reg⟩ := D.cofinal_regular_stages 0 α ha
  exact ⟨σ,lt,gt,reg⟩

end Ground.StageSystem
end WA0Beeper.Choice
