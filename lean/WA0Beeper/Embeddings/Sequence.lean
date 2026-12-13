import WA0Beeper.Embeddings.Algebra
import WA0Beeper.DoughertyJechComposition
import WA0Beeper.DoughertyJechOrders
import WA0Beeper.DoughertyJechSmall
import WA0Beeper.Arithmetic.PowerGraph
import WA0Beeper.Theory.Presentation

/-! The cutoff and its internal level at each standard critical iterate. -/

noncomputable section
namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0.HereditaryModel (SatisfiesZFWA0)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}

def cutoff (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) : Ordinal h H :=
  ((Map.original h H).act)^[k] (Map.original h H).cr

def level (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :
    (algebra h H).InternalLevel (cutoff h H k) :=
  let D := realization h H
  let a := Map.original h H
  (D.atoms h).internalLevel (D.structureAt h a k) h (a := a) rfl
    k rfl (D.collapse h) (D.compose h a k)

end WA0Beeper.DoughertyJech.Embeddings
