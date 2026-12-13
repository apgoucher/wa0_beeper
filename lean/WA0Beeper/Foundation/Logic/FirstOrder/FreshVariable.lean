-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic

/-!
# 结构化自由变量新鲜性

新鲜变量不再通过扫描自然数编号获得。给 free 上下文头部加入一个排序后：

* `Term.newestFree` 是新引入的规范变量；
* 旧项与旧公式通过 `weakenFree` 嵌入扩展上下文。

因此本层没有支持上界、最大编号或“选择足够大编号”的证明。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace FreshVariable

universe u v w

/-- 在 free 上下文头部引入的规范新变量。 -/
def newest {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol) :
    OpenTerm σ (sort :: free) sort :=
  Term.newestFree sort

/-- 将有限局部上下文整体嵌入一个 fresh 扩展。 -/
def extendContext {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol) :
    Context σ free → Context σ (sort :: free) :=
  List.map (Formula.weakenFree sort)

/-! ## 跨推导规则保持位置的持久新变量 -/

/-- 在上下文尾部加入一个在后续头部扩展下位置稳定的新变量。 -/
abbrev persistentContext {σ : Signature.{u, v, w}}
    (free : SortContext σ) (sort : σ.SortSymbol) :=
  free ++ [sort]

/-- 将旧 free 变量嵌入持久 fresh 扩展。 -/
def persistentRenaming {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol) :
    VariableRenaming free (persistentContext free sort) :=
  VariableRenaming.appendRight sort

/-- 持久 fresh 扩展中的末位新变量。 -/
def persistent {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol) :
    OpenTerm σ (persistentContext free sort) sort :=
  .fvar (Variable.last free sort)

/-- free 替换在源、目标两侧同步保留同一个持久新变量。 -/
def preservePersistent {σ : Signature.{u, v, w}}
    {source target : SortContext σ} (sort : σ.SortSymbol)
    (substitution : VariableSubstitution σ source []
      (persistentContext target sort)) :
    VariableSubstitution σ (persistentContext source sort) []
      (persistentContext target sort) :=
  match source with
  | [] =>
      fun entry =>
        match entry with
        | .here => persistent sort
  | _ :: _ =>
      fun entry =>
        match entry with
        | .here => substitution .here
        | .there previous =>
            preservePersistent sort
              (fun entry => substitution (.there entry)) previous

/-- 保留持久变量时，原上下文中的变量仍取给定项像。 -/
@[simp] theorem preservePersistent_appendRight
    {σ : Signature.{u, v, w}}
    {source target : SortContext σ} (sort : σ.SortSymbol)
    (substitution : VariableSubstitution σ source []
      (persistentContext target sort))
    {resultSort : σ.SortSymbol} (entry : Variable source resultSort) :
    preservePersistent sort substitution (Variable.appendRight sort entry) =
      substitution entry := by
  induction entry with
  | here =>
      rfl
  | there previous ih =>
      exact ih (substitution := fun entry => substitution (.there entry))

/-- 保留持久变量时，源上下文末位变量映到目标末位变量。 -/
@[simp] theorem preservePersistent_last
    {σ : Signature.{u, v, w}}
    {source target : SortContext σ} (sort : σ.SortSymbol)
    (substitution : VariableSubstitution σ source []
      (persistentContext target sort)) :
    preservePersistent sort substitution (Variable.last source sort) =
      persistent (σ := σ) (free := target) sort := by
  induction source with
  | nil =>
      rfl
  | cons _ tail ih =>
      exact ih (substitution := fun entry => substitution (.there entry))

end FreshVariable

namespace Formula

/-! ## 最外层 binder 的规范打开 -/

/--
把闭合于最外层 binder 的公式体直接打开为 free 上下文顶部的规范新变量。该实现把
bound 实例化与旧 free 变量嵌入合并为一次公式遍历。
-/
def openBoundTop {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    OpenFormula σ (sort :: free) :=
  body.substituteMapped
    (VariableSubstitution.instantiateTop
      (FreshVariable.newest (σ := σ) (free := free) sort))
      (VariableSubstitution.of_renaming (σ := σ) (bound := [])
      (VariableRenaming.weaken sort))

/-- 规范打开后的顶部 free 变量重新抽象时严格恢复原量词体。 -/
@[simp] theorem abstractFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).abstractFreeTop = body := by
  change
    (body.substituteMapped
      (VariableSubstitution.instantiateTop
        (FreshVariable.newest (σ := σ) (free := free) sort))
      (VariableSubstitution.of_renaming (σ := σ) (bound := [])
        (VariableRenaming.weaken sort))).substituteMapped
          (VariableSubstitution.abstractBound (σ := σ) sort)
          (VariableSubstitution.abstractFreeTop (σ := σ)) = body
  rw [Formula.substituteMapped_comp]
  have hBound :
      (fun {resultSort} (entry : Variable [sort] resultSort) =>
        (VariableSubstitution.instantiateTop
          (FreshVariable.newest (σ := σ) (free := free) sort)
          entry).substituteMapped
            (VariableSubstitution.abstractBound (σ := σ) sort)
            (VariableSubstitution.abstractFreeTop (σ := σ))) =
        (VariableSubstitution.boundId :
          VariableSubstitution σ [sort] [sort] free) := by
    funext resultSort entry
    cases entry with
    | here => rfl
    | there previous => exact nomatch previous
  have hFree :
      (fun {resultSort} (entry : Variable free resultSort) =>
        (VariableSubstitution.of_renaming (σ := σ) (bound := [])
          (VariableRenaming.weaken sort) entry).substituteMapped
            (VariableSubstitution.abstractBound (σ := σ) sort)
            (VariableSubstitution.abstractFreeTop (σ := σ))) =
        (VariableSubstitution.freeId :
          VariableSubstitution σ free [sort] free) := by
    funext resultSort entry
    cases entry <;> rfl
  calc
    body.substituteMapped
        (fun entry =>
          (VariableSubstitution.instantiateTop
            (FreshVariable.newest (σ := σ) (free := free) sort)
            entry).substituteMapped
              (VariableSubstitution.abstractBound (σ := σ) sort)
              (VariableSubstitution.abstractFreeTop (σ := σ)))
        (fun entry =>
          (VariableSubstitution.of_renaming (σ := σ) (bound := [])
            (VariableRenaming.weaken sort) entry).substituteMapped
              (VariableSubstitution.abstractBound (σ := σ) sort)
              (VariableSubstitution.abstractFreeTop (σ := σ))) =
      body.substituteMapped VariableSubstitution.boundId
        VariableSubstitution.freeId := by
      rw [hBound, hFree]
    _ = body := Formula.substituteMapped_id body

/-- 规范打开后重新全称封闭，严格恢复原全称式。 -/
@[simp] theorem forallFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).forallFreeTop sort =
      (.forallE sort body : OpenFormula σ free) := by
  simp [Formula.forallFreeTop]

/-- 规范打开后重新存在封闭，严格恢复原存在式。 -/
@[simp] theorem existsFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).existsFreeTop sort =
      (.existsE sort body : OpenFormula σ free) := by
  simp [Formula.existsFreeTop]

end Formula
end FirstOrder
end Logic
end YesMetaZFC
