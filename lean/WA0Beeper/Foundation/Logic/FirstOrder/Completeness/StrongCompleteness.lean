-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.FirstOrder.Completeness.TruthLemma
import WA0Beeper.Foundation.Logic.FirstOrder.Completeness.Schedule
import WA0Beeper.Foundation.Logic.FirstOrder.HenkinConservativity

/-!
# Henkin 反模型的构造

本模块先收束已经处于 `HSignature σ` 中、且背景公理不含见证常量的理论。典范模型
直接解释该内在签名，不再携带 admissibility、句子闭合证书或任意变量环境。

任意原签名理论到本终点的保守提升属于独立的签名迁移层，不在这里恢复旧兼容接口。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Completeness
namespace Henkin

open HenkinSignature

universe u v w x

namespace CanonicalModel

/-- 任意 Henkin 完成结果的典范模型都满足背景理论。 -/
theorem models_background {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} {background : Background T}
    (result : Result background) :
    Theory.Models (model result) T := by
  intro sentence hSentence
  have hCandidate := result.contains_background hSentence
  simpa [Formula.TrueIn, canonical_env] using
    (truth_lemma result sentence).mpr hCandidate

end CanonicalModel

namespace Construction

noncomputable section

/-- 从目标否定开始完成背景理论。 -/
def refutation_result {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    Result background :=
  result (Stage.refutation_seed background sentence hNotDerives) schedule

/-- 反例完成结果保留种子中的目标否定。 -/
theorem refutation_result_contains_neg {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    (refutation_result background schedule sentence hNotDerives).candidate
      (.neg sentence) := by
  change
    candidate (Stage.refutation_seed background sentence hNotDerives)
      schedule (.neg sentence)
  exact candidate_of_initial (by
    simp [Stage.refutation_seed, Stage.seed])

end

end Construction
end Henkin

end Completeness
end FirstOrder
end Logic
end YesMetaZFC
