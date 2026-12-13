import WA0Beeper.Choice.ProgressiveOrder
import WA0Beeper.Choice.TermMaster
import WA0Beeper.Choice.Conservation

/-!
# The Choice reduction

The embedding fixes ω. Use it as the lower bound for the stages of
the term forcing. For each translated sentence, the construction
preserves its arithmetic interpretation while adding Choice.
-/

namespace WA0Beeper.Choice
open YesMetaZFC.Logic FirstOrder
open LaverWA0 HereditaryModel WholenessProof RawEndpoint
open Item1SchemaChallenge (sig)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

/-- Each countable ground admits the required forcing. The stage
theorem takes any fixed ordinal below the critical point. -/
private theorem forcing {V : Type} [Countable V] {m : V → V → Prop} {j : V → V}
    (G : Ground m j) : Nonempty (ForcingData G.theory) := by
  let O := WA0Beeper.Theory.omegaOfZF G.theory
  have low := (G.fixed _).mp (Hierarchy.omega_fixed G.theory O)
  obtain ⟨κ,stages⟩ := G.stages O.ordinal low
  have mix : SetForcing.Term.Mixing G.theory :=
    fun lc ld lt => SetForcing.Term.mixes G.theory lc ld.toRegular lt
  obtain ⟨B,decisions,enums⟩ := SetForcing.Term.stages stages mix
  exact ⟨B.data decisions enums⟩

/-- Adding Choice preserves every sentence of first-order arithmetic. -/
theorem arithmeticConservation (e : Sentence sig) (ok : Arithmetic e) :
    Provable ZFWA0 (translation e) ↔ Provable ZFCWA0 (translation e) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨extendProof (fun _ h => Or.inl h) d⟩
  rintro ⟨d⟩
  by_contra hn
  obtain ⟨V,m,j,C,hc,hw⟩ := arithmetic_countermodel ok hn
  obtain ⟨B⟩ := forcing C.ground
  obtain ⟨n,ht⟩ := finite_height d
  obtain ⟨T,hac,neg⟩ := B.tower e ok hw n
  exact neg (ht T hac)

/-- Equivalence of the two external Σ₁ soundness assertions. -/
theorem oneConsistent_iff : OneConsistent ZFWA0 ↔ OneConsistent ZFCWA0 := by
  refine ⟨?_, oneConsistent_zf_of_zfc⟩
  intro h e shape d
  obtain ⟨proof⟩ := (arithmeticConservation e shape.arithmetic).mpr ⟨d⟩
  exact h e shape proof

end WA0Beeper.Choice
