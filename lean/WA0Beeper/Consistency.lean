import WA0Beeper.Theory

/-! Numerical soundness of the two theories, shared by both directions. -/
namespace WA0Beeper

open LaverWA0.RawEndpoint LaverWA0.WholenessProof

abbrev ZFWA0OneConsistent := OneConsistent ZFWA0
abbrev ZFCWA0OneConsistent := OneConsistent ZFCWA0

end WA0Beeper
