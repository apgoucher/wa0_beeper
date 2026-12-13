-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Quantifier
import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic

/-!
# 用新变量引入存在量词
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

namespace Derives

/-- fresh 上下文中的公式可用 newest 变量引入对应存在式。 -/
theorem exists_intro_newest {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ} {sort : σ.SortSymbol}
    {Γ : Context σ (sort :: free)}
    {body : OpenFormula σ (sort :: free)}
    (hBody : Derives T Γ body) :
    Derives T Γ
      ((body.existsFreeTop sort).weakenFree sort) := by
  have hInstance : Derives T Γ
      (((body.abstractFreeTop).weakenFree sort).instantiateTop
        (FreshVariable.newest sort)) := by
    simpa [FreshVariable.newest] using hBody
  have hExistential :=
    exists_intro (body := (body.abstractFreeTop).weakenFree sort)
      (FreshVariable.newest sort) hInstance
  simpa [Formula.existsFreeTop] using hExistential

end Derives
end FirstOrder
end Logic
end YesMetaZFC
