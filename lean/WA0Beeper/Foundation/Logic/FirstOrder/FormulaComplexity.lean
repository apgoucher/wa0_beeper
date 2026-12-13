-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.Syntax

/-!
# 一阶公式复杂度

复杂度只计算公式构造树的高度。类型化替换保持公式骨架，因此实例化最外层
量词时，其量词体的复杂度保持不变。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Formula

universe u v w

/-- 一阶公式构造树的高度。 -/
def complexity {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} : Formula σ bound free → Nat
  | .falsum => 1
  | .truth => 1
  | .rel _ _ => 1
  | .equal _ _ => 1
  | .neg body => complexity body + 1
  | .conj left right
  | .disj left right
  | .imp left right
  | .iff left right =>
      Nat.max (complexity left) (complexity right) + 1
  | .forallE _ body
  | .existsE _ body => complexity body + 1

/-- 任意类型化替换保持公式复杂度。 -/
@[simp] theorem complexity_substitute {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (τ : Substitution σ sourceBound sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    complexity (formula.substitute τ) = complexity formula := by
  induction formula generalizing targetBound targetFree with
  | falsum => cases τ <;> rfl
  | truth => cases τ <;> rfl
  | rel relation arguments => cases τ <;> rfl
  | equal left right => cases τ <;> rfl
  | neg body ih =>
      cases τ with
      | id => rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change complexity (body.substitute τ) + 1 = complexity body + 1
          rw [ih τ]
  | conj left right ihLeft ihRight
  | disj left right ihLeft ihRight
  | imp left right ihLeft ihRight
  | iff left right ihLeft ihRight =>
      cases τ with
      | id => rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change Nat.max (complexity (left.substitute τ))
              (complexity (right.substitute τ)) + 1 =
            Nat.max (complexity left) (complexity right) + 1
          rw [ihLeft τ, ihRight τ]
  | forallE sort body ih
  | existsE sort body ih =>
      cases τ with
      | id => rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change complexity (body.substitute (τ.liftBound sort)) + 1 =
            complexity body + 1
          rw [ih (τ.liftBound sort)]

/-- 实例化最外层 binder 不改变公式构造树复杂度。 -/
@[simp] theorem complexity_instantiateTop
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (formula : Formula σ (sort :: bound) free) :
    complexity (formula.instantiateTop replacement) = complexity formula :=
  complexity_substitute (Substitution.instantiateTop replacement) formula

end Formula
end FirstOrder
end Logic
end YesMetaZFC
