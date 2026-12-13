import WA0Beeper.Theory.SetTheory

/-!
# Finite towers

In the intended application the cuts are the ranks at the first n+1
critical points inside a generic extension. Outside the largest cut the
values of j are immaterial, except that its graph must admit Separation
in the ambient model. This is automatic there for a set function (extended
by a default value). The index n is external to the model.
-/
namespace WA0Beeper.Choice
open LaverWA0 CutoffReflection

/-- A finite tower with levels 0 through n. Only the first n links of
the tower need to be elementary. No elementarity of the last level in the
ambient model is required. -/
structure RankTower (n : Nat) where
  V : Type
  mem : V → V → Prop
  j : V → V
  cut : Nat → V → Prop
  base : ∃ x, cut 0 x
  nested : ∀ {i k}, i ≤ k → k ≤ n → ∀ x, cut i x → cut k x
  transitive : ∀ {i}, i ≤ n → ∀ {x y}, cut i x → mem y x → cut i y
  subsets : ∀ {i}, i ≤ n → ∀ {x y}, cut i x → (∀ z, mem z y → mem z x) → cut i y
  moves : 1 < n → ∃ x, cut 1 x ∧ j x ≠ x
  into : ∀ i, i < n → ∀ x, cut i x → cut (i+1) (j x)
  inclusion : ∀ i, i < n → ∀ {r} (p : HF.Formula r) (ρ : Fin r → V),
    (∀ a, cut i (ρ a)) →
    (Eval (· = ·) mem (cut i) p ρ ↔ Eval (· = ·) mem (cut (i+1)) p ρ)
  elementary : ∀ i, i < n → ∀ {r} (p : HF.Formula r) (ρ : Fin r → V),
    (∀ a, cut i (ρ a)) →
    (Eval (· = ·) mem (cut i) p ρ ↔ Eval (· = ·) mem (cut (i+1)) p (j ∘ ρ))
  core : ∀ a : PureZFCore.Axiom, Eval (· = ·) mem (cut 0) (PureZFCore.sentence a) Fin.elim0
  separation : ∀ i, i ≤ n → ∀ {r} (p : HF.Formula (r+1)) (ρ : Fin r → V),
    (∀ a, cut i (ρ a)) → ∀ x, cut i x → ∃ b, cut i b ∧ ∀ y,
    mem y b ↔ mem y x ∧ Eval (· = ·) mem (cut i) p (Fin.cases y ρ)
  collection : ∀ i, i ≤ n → ∀ {r} (p : HF.Formula (r+2)) (ρ : Fin r → V),
    (∀ a, cut i (ρ a)) → ∀ x, cut i x →
    (∀ y, mem y x → ∃ z, cut i z ∧ Eval (· = ·) mem (cut i) p (Fin.cases z (Fin.cases y ρ))) →
    ∃ b, cut i b ∧ ∀ y, mem y x → ∃ z, mem z b ∧
      Eval (· = ·) mem (cut i) p (Fin.cases z (Fin.cases y ρ))
  bounded : Restriction.BoundedSeparation mem j

end WA0Beeper.Choice
