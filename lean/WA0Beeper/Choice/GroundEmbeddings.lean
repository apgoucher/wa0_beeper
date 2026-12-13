import WA0Beeper.Choice.Ground
import WA0Beeper.Theory.Arithmetic

/-!
# Iterates in the smaller ground model

The fixed points form the base rank. Its standard iterates cover W,
and each finite iterate of the embedding preserves every standard formula.
-/
namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel
variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The base consists exactly of the fixed sets. In particular every
parameter-free definable object belongs to the first rank. -/
structure Ground (m : V → V → Prop) (j : V → V) where
  theory : SatisfiesZFWA0 m j
  base : V
  fixed : ∀ x, j x = x ↔ m x base
  cover : ∀ x, ∃ n : Nat, m x (j^[n] base)
  higher : m base (j base)
  transitive : ∀ {x y}, m x base → m y x → m y base

namespace Ground
variable (G : Ground m j)

include G in
theorem iterate_elementary (n : Nat) {r} (p : HF.Formula r) (ρ : Fin r → V) :
    SetArithmetic.Holds m p ρ ↔ SetArithmetic.Holds m p (j^[n] ∘ ρ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_assoc]
    exact ih.trans (G.theory.elementary p _)

end Ground

namespace CriticalRank
variable (C : CriticalRank m j)

def base : C.W := ⟨C.level,1,C.higher⟩

theorem iterate_val (i : Nat) : (C.shift^[i] C.base).val = C.stage i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',C.stage_succ,← ih]
    rfl

def ground : Ground C.mem C.shift where
  theory := C.wholeness
  base := C.base
  cover := by
    intro x
    obtain ⟨i,hi⟩ := x.property
    exact ⟨i,by change m x.val (C.shift^[i] C.base).val; rw [C.iterate_val]; exact hi⟩
  fixed := by
    intro x
    refine ⟨fun hx => ?_,fun h => Subtype.ext (C.fixed x.val h)⟩
    have eq : j x.val = x.val := congrArg Subtype.val hx
    obtain ⟨i,hi⟩ := x.property
    induction i with
    | zero => exact hi
    | succ i ih =>
      apply ih
      apply (C.member x.val (C.stage i)).mpr
      rw [eq,← C.stage_succ]
      exact hi
  higher := C.higher
  transitive := fun h k => C.transitive h k

end CriticalRank
end WA0Beeper.Choice
