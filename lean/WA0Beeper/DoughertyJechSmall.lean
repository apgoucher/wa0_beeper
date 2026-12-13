import WA0Beeper.DoughertyJechMinima

/-!
# No lower rank surjects onto a critical iterate

The smallness condition in the internal descent proof only mentions
graphs in the model. It follows directly from the original embedding.
If a graph g covered the critical point, its image would have to hit
the critical point itself at two fixed arguments. But an ordinal output
at fixed arguments must be the image of an ordinal.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.RankEmbeddings

open LaverWA0 HereditaryModel

variable {E O : Type*} {V : Type} [LinearOrder O] (R : RankEmbeddings E O V)
  (pair : V → V → V)

/-- The exact smallness property required for comparison charts.
The graph can be partial, and it can also take values outside γ. -/
def SmallLevel (γ : O) : Prop :=
  ∀ δ < γ, ∀ g, ¬ ∀ ξ < γ, ∃ f x, R.inLevel δ f ∧ R.inLevel δ x ∧
    R.applies g (pair f x) (R.name ξ)

private def coversFormula : RankFormula :=
  .allO 2 <| .imp (.less 2 0) <| .exV 1 <| .exV 2 <|
    .conj (.low 1 1) <| .conj (.low 2 1) (.appPair 0 1 2 2)

private theorem covers_spec (v : Nat → V) (o : Nat → O) :
    R.holds pair coversFormula v o ↔
      ∀ ξ < o 0, ∃ f x, R.inLevel (o 1) f ∧ R.inLevel (o 1) x ∧
        R.applies (v 0) (pair f x) (R.name ξ) := by
  simp [coversFormula,holds,Function.update]

private def smallFormula : RankFormula :=
  .allO 1 <| .imp (.less 1 0) <| .allV 0 <| .imp coversFormula (.less 0 0)

private theorem small_spec (v : Nat → V) (o : Nat → O) :
    R.holds pair smallFormula v o ↔ R.SmallLevel pair (o 0) := by
  rw [smallFormula, holds]
  apply forall_congr'
  intro δ
  rw [holds,holds,holds]
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro g
  rw [holds,R.covers_spec,holds]
  simp [Function.update]

variable {R pair} {a : E}

private theorem skips_critical (R : RankEmbeddings E O V) (a : E) (α : O) :
    R.act a α ≠ R.cr a := by
  rcases lt_or_ge α (R.cr a) with lt|ge
  · rw [R.fixed a α lt]
    exact lt.ne
  · have move := lt_of_le_of_ne (R.inflationary a (R.cr a)) (Ne.symm (R.moves a))
    exact (lt_of_lt_of_le move ((R.strict a).monotone ge)).ne'

/-- The argument needs only elementarity for a single map. -/
def ElementaryAt (R : RankEmbeddings E O V) (pair : V → V → V) (a : E) : Prop :=
  ∀ φ v o, R.holds pair φ v o → R.holds pair φ (R.map a ∘ v) (R.act a ∘ o)

private theorem reflect (elem : R.ElementaryAt pair a) (φ : RankFormula)
    (v : Nat → V) (o : Nat → O)
    (h : R.holds pair φ (R.map a ∘ v) (R.act a ∘ o)) : R.holds pair φ v o := by
  by_contra no
  have contra := elem (.imp φ (.less 0 0)) v o (fun hp => False.elim (no hp))
  exact lt_irrefl _ (contra h)

/-- Reflection supplies an ordinal output even when g is only a partial
function. The input pair need not itself be a fixed object because we
can use the formula with the two arguments as separate parameters. -/
private theorem misses_at_fixed (elem : R.ElementaryAt pair a)
    (functional : ∀ f x y z, R.applies f x y → R.applies f x z → y = z)
    (g f x : V) (hf : R.map a f = f) (hx : R.map a x = x) :
    ¬ R.applies (R.map a g) (pair f x) (R.name (R.cr a)) := by
  intro hit
  let v : Nat → V := fun i => if i = 0 then g else if i = 1 then f else x
  let o : Nat → O := fun _ => R.cr a
  have has := reflect elem (.exO 0 (.appPair 0 1 2 0)) v o (by
    refine ⟨R.cr a,?_⟩
    simpa [holds,v,Function.comp_apply,hf,hx] using hit)
  obtain ⟨α,app⟩ := (show ∃ α, R.applies g (pair f x) (R.name α) from has)
  have img := elem (.appPair 0 1 2 0) v (fun _ => α) app
  change R.applies (R.map a g) (pair (R.map a f) (R.map a x)) (R.name (R.act a α)) at img
  rw [hf,hx] at img
  exact skips_critical R a α (R.injective (functional _ _ _ _ img hit))

theorem small_critical (elem : R.ElementaryAt pair a)
    (functional : ∀ f x y z, R.applies f x y → R.applies f x z → y = z)
    (levels : ∀ {δ ε x}, δ ≤ ε → R.inLevel δ x → R.inLevel ε x) :
    R.SmallLevel pair (R.cr a) := by
  intro δ lt g onto
  let o : Nat → O := fun i => if i = 0 then R.cr a else δ
  have h := elem coversFormula (fun _ => g) o ((R.covers_spec ..).mpr onto)
  have move := lt_of_le_of_ne (R.inflationary a (R.cr a)) (Ne.symm (R.moves a))
  obtain ⟨f,x,hf,hx,hit⟩ := (R.covers_spec ..).mp h (R.cr a) move
  change R.inLevel (R.act a δ) f at hf
  change R.inLevel (R.act a δ) x at hx
  rw [R.fixed a _ lt] at hf hx
  exact misses_at_fixed elem functional g f x (R.fixes a f (levels lt.le hf))
    (R.fixes a x (levels lt.le hx)) hit

/-- The smallness assertion has no parameters other than the ordinal,
so the same map transfers it to each successive critical iterate. -/
theorem small_iterate (elem : R.ElementaryAt pair a)
    (functional : ∀ f x y z, R.applies f x y → R.applies f x z → y = z)
    (levels : ∀ {δ ε x}, δ ≤ ε → R.inLevel δ x → R.inLevel ε x) (k : Nat) :
    R.SmallLevel pair ((R.act a)^[k] (R.cr a)) := by
  induction k with
  | zero => exact small_critical elem functional levels
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let v : Nat → V := fun _ => R.name (R.cr a)
    let o : Nat → O := fun _ => (R.act a)^[k] (R.cr a)
    exact (R.small_spec pair _ _).mp (elem smallFormula v o ((R.small_spec pair v o).mpr ih))

/-- In an arbitrary WA₀ model the required transfer follows from the
ordinary pure-set elementarity scheme. Only the original map needs
to come from the wholeness axiom. -/
theorem DefinableAtoms.small {m : V → V → Prop} {j : V → V}
    (D : R.DefinableAtoms m pair) (h : SatisfiesZFWA0 m j) (original : R.map a = j)
    (functional : ∀ f x y z, R.applies f x y → R.applies f x z → y = z)
    (levels : ∀ {δ ε x}, δ ≤ ε → R.inLevel δ x → R.inLevel ε x) (k : Nat) :
    R.SmallLevel pair ((R.act a)^[k] (R.cr a)) := by
  apply small_iterate _ functional levels k
  apply D.elementaryAt a
  intro n φ ρ hφ
  rw [original]
  exact (h.elementary φ ρ).mp hφ

/-- Assemble an internal level at a critical iterate from the ordinary
graph laws and the ordinal collapse and composition constructions.
Foundation supplies minima, and the original embedding supplies smallness. -/
def DefinableAtoms.internalLevel {m : V → V → Prop} {j : V → V}
    {γ : O} (S : R.LevelStructure γ)
    (D : R.DefinableAtoms m S.pair) (h : SatisfiesZFWA0 m j) (original : R.map a = j)
    (k : Nat) (level : γ = (R.act a)^[k] (R.cr a))
    (collapse : ∀ (b : E) (δ : O), R.Collapse (R.represented δ b))
    (compose : ∀ δ < γ, ∀ g r : V, ∃ c,
      (∀ f x ξ, R.applies c (S.pair f x) (R.name ξ) ↔
        R.inLevel δ f ∧ R.inLevel δ x ∧
          ∃ α, R.Observe g f x α ∧ R.applies r (R.name α) (R.name ξ)) ∧
      ∀ β < γ, (∀ f x ξ, R.applies c (S.pair f x) (R.name ξ) → ξ < β) → R.inLevel γ c) :
    R.InternalLevel γ where
  toLevelStructure := S
  minima := D.hasMinima h
  collapse := collapse
  compose := compose
  small := by
    change R.SmallLevel S.pair γ
    exact level.symm ▸ D.small h original S.functional S.levels k

end WA0Beeper.DoughertyJech.RankEmbeddings
