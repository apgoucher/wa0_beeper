import WA0Beeper.Embeddings.Basic
import WA0Beeper.Choice.Relativize

/-!
# Correctness of stages

For a fixed formula φ, agreement of a set B with the ambient universe
on all tuples from B is expressible by one pure formula. This also lets
us transfer agreement from B to its image under a local embedding,
including at tuples outside the range of the embedding.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 CutoffReflection
open SetArithmetic (Holds rename)
open WA0Beeper.Choice (CriticalRank)
open WA0Beeper.Choice.Relativize

variable {V : Type} {m : V → V → Prop} {j : V → V} {n : Nat}

def Correct (m : V → V → Prop) (U : V) {n} (φ : HF.Formula n) : Prop :=
  ∀ ρ : Fin n → V, (∀ i, m (ρ i) U) →
    (Holds m φ ρ ↔ Eval Eq m (fun x => m x U) φ ρ)

def correctF (φ : HF.Formula n) : HF.Formula 1 :=
  guarded 0 n (both (rename (slots 1 n) φ) (rel φ (old n 0) (slots 1 n)))

private theorem correct_inside {D : V → Prop} (φ : HF.Formula n) (B : V)
    (inside : ∀ x, m x B → D x) :
    Eval Eq m D (correctF φ) (fun _ => B) ↔
      ∀ ρ : Fin n → V, (∀ i, m (ρ i) B) →
        (Eval Eq m D φ ρ ↔ Eval Eq m (fun x => m x B) φ ρ) := by
  rw [correctF,guarded_spec _ _ _ inside]
  apply forall_congr'
  intro ρ
  apply imp_congr_right
  intro _
  have low : ∀ x, m x (push (fun _ : Fin 1 => B) n ρ (old n 0)) → D x := by
    rw [push_old]
    exact inside
  rw [both_spec,SetArithmetic.eval_rename,rel_spec _ _ _ _ low,push_slots,push_old]

theorem correct_spec (φ : HF.Formula n) (U : V) :
    Holds m (correctF φ) (fun _ => U) ↔ Correct m U φ :=
  correct_inside φ U (fun _ _ => trivial)

theorem Correct.transfer {U W B : V} {e : V → V} {φ : HF.Formula n}
    (cu : Correct m U φ) (cw : Correct m W φ) (cb : Correct m B φ)
    (transU : ∀ {x y}, m y U → m x y → m x U)
    (transW : ∀ {x y}, m y W → m x y → m x W)
    (low : m B U) (into : ∀ x, m x U → m (e x) W)
    (elem : ∀ {r} (p : HF.Formula r) (ρ : Fin r → V), (∀ i, m (ρ i) U) →
      (Eval Eq m (fun x => m x U) p ρ ↔ Eval Eq m (fun x => m x W) p (e ∘ ρ))) :
    Correct m (e B) φ := by
  have src := correct_inside (D := fun x => m x U) φ B (fun _ => transU low)
  have dst := correct_inside (D := fun x => m x W) φ (e B) (fun _ => transW (into B low))
  have move := (elem (correctF φ) (fun _ => B) (fun _ => low)).mp
  have agreement := dst.mp (move (src.mpr (fun ρ fits =>
    (cu ρ (fun i => transU low (fits i))).symm.trans (cb ρ fits))))
  exact fun ρ fits => (cw ρ (fun i => transW (into B low) (fits i))).trans (agreement ρ fits)

/-- Every stage in the ground cut is elementary in its union. The same
stage works simultaneously for every standard formula. -/
theorem correct_stage (C : CriticalRank m j) (i : Nat) (φ : HF.Formula n) :
    Correct C.mem (⟨C.stage i,i+1,C.higher_stage i⟩ : C.W) φ := by
  let U : C.W := ⟨C.stage i,i+1,C.higher_stage i⟩
  intro ρ fits
  let η : Fin (n+1) → C.W := Fin.cases U ρ
  have eq := C.truth (rel φ 0 Fin.succ) η
  rw [rel_spec (mem := C.mem) (D := fun _ => True) φ 0 Fin.succ η (fun _ _ => trivial),
    rel_spec (mem := m) (D := C.live) φ 0 Fin.succ (Subtype.val ∘ η) (fun _ hx => ⟨i,hx⟩)] at eq
  exact (C.reflect φ i ρ fits).trans eq.symm

end WA0Beeper.DoughertyJech.Embeddings
