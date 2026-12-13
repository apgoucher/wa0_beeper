import WA0Beeper.Consistency
import WA0Beeper.Choice.Conservation
import WA0Beeper.DoughertyJechSize
import WA0Beeper.Embeddings.Construction

/-!
# From 1-consistency to unbounded first-row periods

Fix a positive standard column K. In a model of ZF + WA₀, pass to the
union of the ranks at the standard critical iterates. This cut has the
same arithmetic and supplies the local embeddings used by the
Dougherty–Jech argument. Its witness is a table finite in the model's
own arithmetic. Completeness gives a proof of the corresponding Σ₁
sentence, and 1-consistency gives an actual finite table.
-/

namespace WA0Beeper

open YesMetaZFC.Logic FirstOrder
open LaverWA0 RawEndpoint WholenessProof HereditaryModel
open Arithmetic DoughertyJech DoughertyJech.Embeddings

/-- ZF + WA₀ proves the existence of a cyclic LD table with a nonzero
entry at (1,K), separately for each positive standard K. -/
theorem table_proof_zf (K : Nat) (pos : 0 < K) :
    Provable ZFWA0 (translation (witnessSentence K)) := by
  by_contra no
  obtain ⟨V,m,j,C,_,bad⟩ := Choice.arithmetic_countermodel
    (witnessSentence_sigmaOne K).arithmetic no
  obtain ⟨D⟩ := partialFamily C.wholeness (Choice.Cumulative.ofModel C.wholeness)
    (K+1) (windows C)
  have inh : Nonempty C.W := ⟨⟨C.level,1,C.higher⟩⟩
  exact bad ((pureSentence_spec inh C.mem C.shift _).mp
    ((D.witness pos).trueIn inh C.shift))

/-- The numerical reflection step applies to any theory proving the
individual translated table sentences. -/
theorem firstRowUnbounded_of_table_proofs {T : Theory lang} (h : OneConsistent T)
    (proofs : ∀ K, 0 < K → Provable T (translation (witnessSentence K))) :
    FirstRowUnbounded := by
  apply firstRowUnbounded_of_witnesses
  intro K pos
  obtain ⟨d⟩ := proofs K pos
  exact witness_of_proof h K d

/-- (3) → (2). The construction works without the axiom of choice. -/
theorem firstRowUnbounded_of_zfWA0OneConsistent (h : ZFWA0OneConsistent) :
    FirstRowUnbounded :=
  firstRowUnbounded_of_table_proofs h table_proof_zf

end WA0Beeper
