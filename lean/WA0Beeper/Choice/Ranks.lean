import WA0Beeper.Choice.Check
import WA0Beeper.Choice.FiniteTower
import WA0Beeper.Choice.Conservation

/-! Truth and basic set theory in the type of members of a rank. -/

namespace WA0Beeper.Choice
open LaverWA0 CutoffReflection

namespace Ranks
variable {S : Type} (R : Ranks S) (s : S)

def inner (x y : R.At s) := R.mem x.val y.val

theorem relativize {k} (p : HF.Formula k) (ρ : Fin k → R.At s) :
    SetArithmetic.Holds (R.inner s) p ρ ↔
    Eval Eq R.mem (R.rank s) p (Subtype.val ∘ ρ) := by
  induction p with
  | bot | mem => rfl
  | eq => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | imp p q ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all p ih =>
    constructor
    · intro h x hx
      have e := (ih (Fin.cases ⟨x,hx⟩ ρ)).mp (h _ trivial)
      rw [Limit.cons] at e
      exact e
    · intro h x _
      apply (ih (Fin.cases x ρ)).mpr
      rw [Limit.cons]
      exact h _ x.property

theorem sentence (p : HF.Formula 0) :
    SetArithmetic.Holds (R.inner s) p Fin.elim0 ↔ Eval Eq R.mem (R.rank s) p Fin.elim0 := by
  have e : Subtype.val ∘ (Fin.elim0 : Fin 0 → R.At s) = Fin.elim0 := funext fun i => i.elim0
  simpa only [e] using R.relativize s p Fin.elim0

theorem basicSets [Preorder S] {I : Iteration S} {δ : S}
    (laws : RankLaws R I δ) (hs : R.Reflects I s δ) : BasicSets (R.inner s) where
  core a := (PureZFCore.sentence_spec Eq (R.inner s) (fun _ => True) a Fin.elim0).mp
    ((R.sentence s _).mpr (laws.core hs a))
  sep := by
    intro n p ρ a
    obtain ⟨b,hb,sep⟩ := laws.separation hs p (Subtype.val ∘ ρ) (fun i => (ρ i).property)
      a.val a.property
    refine ⟨⟨b,hb⟩,fun x => (sep x.val).trans (and_congr Iff.rfl ?_)⟩
    rw [R.relativize,Limit.cons]

end Ranks

end WA0Beeper.Choice
