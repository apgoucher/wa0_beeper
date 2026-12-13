import WA0Beeper.Choice.RegularStage

/-!
# Limit stages and collapse coordinates

A regular stage with regular stages cofinal below it is a limit stage.
The remaining regular stages serve as coordinates. The first regular
stage above a prescribed lower bound is always a coordinate.
-/

noncomputable section
namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}

structure LimitStage (H : Hierarchy m) (σ : V) : Prop extends Regular H σ where
  cofinal : ∀ β, m β σ → ∃ τ, m β τ ∧ m τ σ ∧ Regular H τ

def limitStageFormula (H : Hierarchy m) : HF.Formula 1 :=
  andF (regularFormula H) (.all (.imp (.mem 0 1)
    (ex (andF (.mem 1 0) (andF (.mem 0 2) (rename (fun _ => 0) (regularFormula H)))))))

theorem limitStage_spec (H : Hierarchy m) (σ : V) :
    Holds m (limitStageFormula H) (fun _ => σ) ↔ LimitStage H σ := by
  have e (τ β : V) :
      Fin.cases τ (two β σ) ∘ (fun _ : Fin 1 => (0 : Fin 3)) = fun _ => τ := rfl
  rw [limitStageFormula,eval_and,regular_spec]
  have step (β : V) : Holds m (ex (andF (.mem 1 0)
      (andF (.mem 0 2) (rename (fun _ => 0) (regularFormula H))))) (two β σ) ↔
      ∃ τ, m β τ ∧ m τ σ ∧ Regular H τ := by
    simp only [eval_ex,eval_and,eval_mem,holds_rename,e,regular_spec]
    rfl
  rw [eval_all]
  constructor
  · rintro ⟨reg,cf⟩
    exact ⟨reg,fun β hb => (step β).mp ((eval_imp ..).mp (cf β) hb)⟩
  · exact fun ls => ⟨ls.toRegular,fun β => (eval_imp ..).mpr fun hb =>
      (step β).mpr (ls.cofinal β hb)⟩

theorem LimitStage.image {H : Hierarchy m} {σ} (h : SatisfiesZFWA0 m j)
    (ls : LimitStage H σ) : LimitStage H (j σ) :=
  (limitStage_spec H _).mp ((h.elementary _ _).mp ((limitStage_spec H _).mpr ls))

def Coordinate (H : Hierarchy m) (σ : V) : Prop := Regular H σ ∧ ¬LimitStage H σ

def coordinateFormula (H : Hierarchy m) : HF.Formula 1 :=
  andF (regularFormula H) (.imp (limitStageFormula H) .bot)

theorem coordinate_spec (H : Hierarchy m) (σ : V) :
    Holds m (coordinateFormula H) (fun _ => σ) ↔ Coordinate H σ := by
  rw [coordinateFormula,eval_and,eval_imp,regular_spec,limitStage_spec]
  rfl

theorem coordinate_between (H : Hierarchy m) (h : SatisfiesZFWA0 m j)
    {β σ} (lt : m β σ) (reg : Regular H σ) :
    ∃ τ, m β τ ∧ (m τ σ ∨ τ = σ) ∧ Coordinate H τ := by
  by_cases lim : LimitStage H σ
  · obtain ⟨i,bi,is,ri⟩ := lim.cofinal _ lt
    let φ : HF.Formula 2 := andF (.mem 1 0) (rename (fun _ => 0) (regularFormula H))
    obtain ⟨a,ha⟩ := h.separation φ (fun _ => β) σ
    have mem (x) : m x a ↔ m x σ ∧ m β x ∧ Regular H x := by
      apply (ha x).trans
      apply and_congr Iff.rfl
      change Holds m φ (two x β) ↔ _
      rw [eval_and,eval_mem,holds_rename]
      exact and_congr Iff.rfl (regular_spec H x)
    obtain ⟨τ,_,ht,min⟩ := (PureZFCore.sentence_spec ..).mp (h.core .foundation)
      a trivial ⟨i,trivial,(mem i).mpr ⟨is,bi,ri⟩⟩
    obtain ⟨ts,bt,rt⟩ := (mem τ).mp ht
    refine ⟨τ,bt,Or.inl ts,rt,?_⟩
    intro cf
    obtain ⟨u,bu,ut,ru⟩ := cf.cofinal _ bt
    exact min u trivial ((mem _).mpr ⟨reg.ord.1 _ ts _ ut,bu,ru⟩) ut
  · exact ⟨σ,lt,Or.inr rfl,reg,lim⟩

namespace Ground.StageSystem
variable {G : Ground m j} {ρ κ : V} (D : G.StageSystem ρ κ)
include D

theorem limitStage : LimitStage (Cumulative.ofModel G.theory) κ := by
  refine ⟨D.regular,?_⟩
  intro β hb
  obtain ⟨τ,ts,bt,r⟩ := D.cofinal_regular β hb
  exact ⟨τ,bt,ts,r⟩

/-- Reflect κ as a limit stage between α and j(κ), then transfer this
cofinality statement to each finite iterate. -/
theorem cofinal_limit_stages (n : Nat) :
    ∀ α, m α (j^[n] κ) → ∃ σ, m σ (j^[n] κ) ∧ m α σ ∧
      LimitStage (Cumulative.ofModel G.theory) σ := by
  let H := Cumulative.ofModel G.theory
  let p : HF.Formula 2 := ex (andF (.mem 0 2) (andF (.mem 1 0)
    (rename (fun _ => 0) (limitStageFormula H))))
  have spec (α γ : V) : Holds m p (two α γ) ↔
      ∃ σ, m σ γ ∧ m α σ ∧ LimitStage H σ := by
    have e (σ : V) : Fin.cases σ (two α γ) ∘ (fun _ : Fin 1 => (0 : Fin 3)) = fun _ => σ := rfl
    simp only [p,eval_ex,eval_and,eval_mem,holds_rename,e,limitStage_spec]
    rfl
  let q : HF.Formula 1 := .all (.imp (.mem 0 1) p)
  have test (γ : V) : Holds m q (fun _ => γ) ↔ ∀ α, m α γ → Holds m p (two α γ) := by
    rw [eval_all]
    exact forall_congr' fun α => (eval_imp ..)
  have start : Holds m q (fun _ => κ) := by
    apply (test _).mpr
    intro α ha
    have fix := (G.fixed α).mpr ((D.base α (D.initial.1.descend ha)).mpr ha)
    apply (G.theory.elementary _ _).mpr
    rw [show j ∘ two α κ = two α (j κ) from funext (Fin.cases fix fun _ => rfl)]
    exact (spec ..).mpr ⟨κ,D.moves,ha,D.limitStage⟩
  have cf := (test (j^[n] κ)).mp ((G.iterate_elementary n q _).mp start)
  exact fun α ha => (spec ..).mp (cf α ha)

end Ground.StageSystem
end WA0Beeper.Choice
