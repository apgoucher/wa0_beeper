import WA0Beeper.Compiler.Comprehension
import WA0Beeper.Compiler.Extraction
import WA0Beeper.Consistency
import WA0Beeper.Trials

/-!
# From unbounded first-row periods to numerical soundness

Extract a closed proof in the scoped calculus. The open compiler determines
the code and reserve before choosing a table. A table meeting the resulting
threshold suffices to verify the arithmetic conclusion.
-/
namespace LaverWA0

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Item1SchemaChallenge (sig fullModel)

theorem compileScoped {F : Ctx} {K : Book F} {Γ : Assumptions F} {p : Form F}
    (d : ScopeCalculus.Proof RawSharedPath.theory K Γ p) :
    MoveLive.Source.Open MoveLive.Source.declarations K Γ p :=
  MoveLive.Source.compileAll
    (MoveLive.Source.ClassPoint.leafOfFresh MoveLive.Source.ClassPoint.fresh) d

/-- A proof determines one period bound for its entire execution. -/
theorem proofThreshold (e : Sentence sig) (shape : RawEndpoint.SigmaOne e)
    (source : RawEndpoint.SetProof e) :
    ∃ h, ∀ m, (WA0Beeper.tables m).Meets h → e.TrueIn fullModel :=
  MoveLive.reply shape (MoveLive.Source.closed
    (compileScoped (RawRepresentedRequest.closeSource e shape source)))

theorem oneConsistency (U : ArithmeticPath.U) : WA0Beeper.ZFWA0OneConsistent := by
  intro e shape source
  obtain ⟨h,answer⟩ := proofThreshold e shape source
  obtain ⟨m,large⟩ := U h
  exact answer m large

end LaverWA0

namespace WA0Beeper

/-- (2) → (3). -/
theorem zfWA0OneConsistent_of_firstRowUnbounded (h : FirstRowUnbounded) :
    ZFWA0OneConsistent :=
  LaverWA0.oneConsistency (periodThresholds h)

end WA0Beeper
