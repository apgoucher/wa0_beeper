import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Propositional

/-!
# 经典命题接口

本模块只使用 Hilbert 核中的 classical 模式和命题规则，不携带检查证书。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Derives

universe u v w

/-- 若在额外假设 ¬φ 下可推出 φ，则卸载该假设。 -/
theorem neg_assumption_elim {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ}
    {Γ : Context σ free} {formula : OpenFormula σ free}
    (hFormula : Derives T (.neg formula :: Γ) formula) :
    Derives T Γ formula :=
  imp_elim
    (logical_axiom (.classical formula))
    (imp_intro hFormula)

/-- 反证法。 -/
theorem by_contradiction {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ}
    {Γ : Context σ free} {formula : OpenFormula σ free}
    (hRefute : Derives T (.neg formula :: Γ) .falsum) :
    Derives T Γ formula :=
  neg_assumption_elim (falsum_elim hRefute)

/-- 双重否定消去。 -/
theorem neg_neg_elim {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ}
    {Γ : Context σ free} {formula : OpenFormula σ free}
    (hDoubleNegation : Derives T Γ (.neg (.neg formula))) :
    Derives T Γ formula := by
  apply by_contradiction
  exact neg_elim
    (assumption List.mem_cons_self)
    hDoubleNegation.context_weaken_cons

end Derives
end FirstOrder
end Logic
end YesMetaZFC
