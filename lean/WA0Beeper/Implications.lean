import WA0Beeper.Compiler
import WA0Beeper.Equivalence
import WA0Beeper.Choice
import WA0Beeper.Reflection

/-!
# Relations between the five statements

The implications from either 1-consistency statement to infinite
beeping use the Dougherty–Jech construction in the choiceless theory.
Forcing gives the implication from (3) to (4).
-/

namespace WA0Beeper

/-- (3) ↔ (4). -/
theorem zfWA0OneConsistent_iff_zfcWA0OneConsistent :
    ZFWA0OneConsistent ↔ ZFCWA0OneConsistent :=
  Choice.oneConsistent_iff

/-- (2) ↔ (3). -/
theorem firstRowUnbounded_iff_zfWA0OneConsistent :
    FirstRowUnbounded ↔ ZFWA0OneConsistent :=
  ⟨zfWA0OneConsistent_of_firstRowUnbounded, firstRowUnbounded_of_zfWA0OneConsistent⟩

/-- (1) ↔ (3). -/
theorem beepsForever_iff_zfWA0OneConsistent :
    BeepsForever initial ↔ ZFWA0OneConsistent :=
  beepsForever_iff_firstRowUnbounded.trans firstRowUnbounded_iff_zfWA0OneConsistent

/-- (1) ↔ (4). The machine starts on a blank tape. -/
theorem beepsForever_iff_zfcWA0OneConsistent :
    BeepsForever initial ↔ ZFCWA0OneConsistent :=
  beepsForever_iff_zfWA0OneConsistent.trans zfWA0OneConsistent_iff_zfcWA0OneConsistent

/-- (4) ↔ (5). -/
theorem zfcWA0OneConsistent_iff_aInfinityFree :
    ZFCWA0OneConsistent ↔ AInfinity.Free :=
  beepsForever_iff_zfcWA0OneConsistent.symm.trans beepsForever_iff_aInfinityFree

end WA0Beeper
