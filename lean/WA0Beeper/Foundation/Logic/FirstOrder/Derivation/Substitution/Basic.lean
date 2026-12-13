-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.FirstOrder.Context.Basic

/-!
# 类型化 free 替换

本模块不再实现第二套按自然数编号递归的替换器。free 替换被表示为源 free 上下文到
目标语法中的保排序项映射，再统一交给语法核的 `Substitution` 执行。

替换项的排序、作用域与终止性全部由类型保证，因此不存在 `BoundClosed`、
well-sorted 或 admissible 前提。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

namespace VariableSubstitution

/-- 将保排序 free 重命名视为项值替换。 -/
def of_renaming {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree) :
    VariableSubstitution σ sourceFree bound targetFree :=
  fun entry => .fvar (ρ entry)

end VariableSubstitution

namespace Substitution

/-- 只替换 free 变量并保持 bound 上下文。 -/
def free_map {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (freeSubstitution :
      VariableSubstitution σ sourceFree bound targetFree) :
    Substitution σ bound sourceFree bound targetFree :=
  .map VariableSubstitution.boundId freeSubstitution

end Substitution

namespace Formula

/-- 按类型化上下文映射替换公式中的全部 free 变量。 -/
def substituteFree {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (freeSubstitution :
      VariableSubstitution σ sourceFree bound targetFree)
    (formula : Formula σ bound sourceFree) :
    Formula σ bound targetFree :=
  formula.substitute (Substitution.free_map freeSubstitution)

end Formula

@[simp] theorem VariableSubstitution.weakenBound_of_renaming
    {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (ρ : VariableRenaming sourceFree targetFree) :
    (VariableSubstitution.weakenBound introduced
        (VariableSubstitution.of_renaming (bound := bound) ρ) :
      VariableSubstitution σ sourceFree
        (introduced :: bound) targetFree) =
      (VariableSubstitution.of_renaming
        (bound := introduced :: bound) ρ :
      VariableSubstitution σ sourceFree
        (introduced :: bound) targetFree) := by
  funext sort entry
  simp [VariableSubstitution.weakenBound,
    VariableSubstitution.of_renaming, Term.weakenBound,
    Term.rename, Renaming.weakenBound, Renaming.bound,
    Term.renameMapped, VariableRenaming.id]

mutual

/-- 映射替换中的 free 重命名与底层专用重命名递归一致。 -/
@[simp] theorem Term.substituteMapped_of_renaming
    {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree)
    {sort : σ.SortSymbol} (term : Term σ bound sourceFree sort) :
    term.substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.of_renaming ρ) =
      term.renameMapped VariableRenaming.id ρ := by
  cases term with
  | bvar entry =>
      rfl
  | fvar entry =>
      rfl
  | app function arguments =>
      simp [Term.substituteMapped, Term.renameMapped,
        Arguments.substituteMapped_of_renaming]

/-- 异质参数列上的映射替换与重命名递归一致。 -/
@[simp] theorem Arguments.substituteMapped_of_renaming
    {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ bound sourceFree sorts) :
    arguments.substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.of_renaming ρ) =
      arguments.renameMapped VariableRenaming.id ρ := by
  cases arguments with
  | nil =>
      rfl
  | cons term rest =>
      simp [Arguments.substituteMapped, Arguments.renameMapped,
        Term.substituteMapped_of_renaming,
        Arguments.substituteMapped_of_renaming]

end

/-- 公式上的映射替换与 free 重命名递归一致。 -/
@[simp] theorem Formula.substituteMapped_of_renaming
    {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree) :
    (formula : Formula σ bound sourceFree) →
      formula.substituteMapped VariableSubstitution.boundId
          (VariableSubstitution.of_renaming ρ) =
        formula.renameMapped VariableRenaming.id ρ
  | .falsum => rfl
  | .truth => rfl
  | .rel relation arguments => by
      simp [Formula.substituteMapped, Formula.renameMapped]
  | .equal left right => by
      simp [Formula.substituteMapped, Formula.renameMapped]
  | .neg body => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .conj left right => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .disj left right => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .imp left right => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .iff left right => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .forallE sort body => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]
  | .existsE sort body => by
      simp [Formula.substituteMapped, Formula.renameMapped,
        Formula.substituteMapped_of_renaming]

mutual

/-- 显式恒等变量像在项上不产生 AST 变化。 -/
@[simp] theorem Term.substituteMapped_id {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    {sort : σ.SortSymbol} → (term : Term σ bound free sort) →
      term.substituteMapped VariableSubstitution.boundId
          VariableSubstitution.freeId = term
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app function arguments => by
      simp [Term.substituteMapped, Arguments.substituteMapped_id]

/-- 显式恒等变量像在参数列上不产生 AST 变化。 -/
@[simp] theorem Arguments.substituteMapped_id
    {σ : Signature.{u, v, w}} {bound free : SortContext σ} :
    {sorts : List σ.SortSymbol} →
      (arguments : Arguments σ bound free sorts) →
      arguments.substituteMapped VariableSubstitution.boundId
          VariableSubstitution.freeId = arguments
  | _, .nil => rfl
  | _, .cons term rest => by
      simp [Arguments.substituteMapped, Term.substituteMapped_id,
        Arguments.substituteMapped_id]

end

/-- 显式恒等变量像在公式上不产生 AST 变化。 -/
@[simp] theorem Formula.substituteMapped_id
    {σ : Signature.{u, v, w}} {bound free : SortContext σ} :
    (formula : Formula σ bound free) →
      formula.substituteMapped VariableSubstitution.boundId
          VariableSubstitution.freeId = formula
  | .falsum => rfl
  | .truth => rfl
  | .rel relation arguments => by
      simp [Formula.substituteMapped]
  | .equal left right => by
      simp [Formula.substituteMapped]
  | .neg body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .conj left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .disj left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .imp left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .iff left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .forallE sort body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]
  | .existsE sort body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_id]

/--
free 上下文顶部变量抽象成 binder 后，在扩展上下文中以规范新变量重新打开，
严格恢复原公式。证明只复合变量像，不重复遍历公式。
-/
@[simp] theorem Formula.instantiateTop_weakenFree_abstractFreeTop
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol)
    (body : Formula σ bound (introduced :: free)) :
    ((body.abstractFreeTop).weakenFree introduced).instantiateTop
        (Term.newestFree introduced) = body := by
  change
    (((body.substituteMapped
          (fun entry => VariableSubstitution.abstractBound introduced entry)
          (fun entry => VariableSubstitution.abstractFreeTop entry)).renameMapped
        VariableRenaming.id (VariableRenaming.weaken introduced)).substituteMapped
      (VariableSubstitution.instantiateTop (Term.newestFree introduced))
      VariableSubstitution.freeId) = body
  rw [← Formula.substituteMapped_of_renaming]
  rw [Formula.substituteMapped_comp, Formula.substituteMapped_comp]
  have hBound :
      (fun {resultSort} (entry : Variable bound resultSort) =>
        (VariableSubstitution.abstractBound introduced entry).substituteMapped
          (fun middleEntry =>
            (VariableSubstitution.boundId middleEntry).substituteMapped
              (VariableSubstitution.instantiateTop
                (Term.newestFree introduced))
              VariableSubstitution.freeId)
          (fun middleEntry =>
            (VariableSubstitution.of_renaming
                (VariableRenaming.weaken introduced) middleEntry).substituteMapped
              (VariableSubstitution.instantiateTop
                (Term.newestFree introduced))
              VariableSubstitution.freeId)) =
        (VariableSubstitution.boundId :
          VariableSubstitution σ bound bound (introduced :: free)) := by
    funext resultSort entry
    rfl
  have hFree :
      (fun {resultSort}
          (entry : Variable (introduced :: free) resultSort) =>
        (VariableSubstitution.abstractFreeTop entry).substituteMapped
          (fun middleEntry =>
            (VariableSubstitution.boundId middleEntry).substituteMapped
              (VariableSubstitution.instantiateTop
                (Term.newestFree introduced))
              VariableSubstitution.freeId)
          (fun middleEntry =>
            (VariableSubstitution.of_renaming
                (VariableRenaming.weaken introduced) middleEntry).substituteMapped
              (VariableSubstitution.instantiateTop
                (Term.newestFree introduced))
              VariableSubstitution.freeId)) =
        (VariableSubstitution.freeId :
          VariableSubstitution σ (introduced :: free) bound
            (introduced :: free)) := by
    funext resultSort entry
    cases entry <;> rfl
  rw [hBound, hFree]
  exact Formula.substituteMapped_id body

/-- 项穿过一个 binder 后再以任意项实例化该 binder，严格恢复原项。 -/
@[simp] theorem Term.instantiateTop_weakenBound
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort resultSort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (term : Term σ bound free resultSort) :
    (term.weakenBound sort).instantiateTop replacement = term := by
  exact Term.rec
    (motive_1 := fun _ term =>
      (term.weakenBound sort).instantiateTop replacement = term)
    (motive_2 := fun _ arguments =>
      (arguments.weakenBound sort).instantiateTop replacement = arguments)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function arguments ih => by
      change Term.app function
          ((arguments.weakenBound sort).instantiateTop replacement) =
        Term.app function arguments
      rw [ih])
    rfl
    (fun head tail ihHead ihTail => by
      change Arguments.cons
          ((head.weakenBound sort).instantiateTop replacement)
          ((tail.weakenBound sort).instantiateTop replacement) =
        Arguments.cons head tail
      rw [ihHead, ihTail])
    term

/-- 参数列穿过一个 binder 后再以任意项实例化该 binder，严格恢复原参数列。 -/
@[simp] theorem Arguments.instantiateTop_weakenBound
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    {sorts : List σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (arguments : Arguments σ bound free sorts) :
    (arguments.weakenBound sort).instantiateTop replacement = arguments := by
  exact Arguments.rec
    (motive_1 := fun _ term =>
      (term.weakenBound sort).instantiateTop replacement = term)
    (motive_2 := fun _ nested =>
      (nested.weakenBound sort).instantiateTop replacement = nested)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function nested ih => by
      change Term.app function
          ((nested.weakenBound sort).instantiateTop replacement) =
        Term.app function nested
      rw [ih])
    rfl
    (fun head tail ihHead ihTail => by
      change Arguments.cons
          ((head.weakenBound sort).instantiateTop replacement)
          ((tail.weakenBound sort).instantiateTop replacement) =
        Arguments.cons head tail
      rw [ihHead, ihTail])
    arguments

/-- 最新 bound 变量以给定项实例化为该项。 -/
@[simp] theorem Term.instantiateTop_bvar_here
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    (Term.bvar (.here) : Term σ (sort :: bound) free sort).instantiateTop
        replacement = replacement :=
  rfl

@[simp] theorem Term.instantiateTop_app
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (function : σ.FuncSymbol)
    (arguments : Arguments σ (sort :: bound) free
      (σ.funcDomain function)) :
    (Term.app function arguments).instantiateTop replacement =
      .app function (arguments.instantiateTop replacement) :=
  rfl

/-- 参数列顶部实例化逐项执行。 -/
@[simp] theorem Arguments.instantiateTop_cons
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort headSort : σ.SortSymbol}
    {sorts : List σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (head : Term σ (sort :: bound) free headSort)
    (tail : Arguments σ (sort :: bound) free sorts) :
    (Arguments.cons head tail).instantiateTop replacement =
      .cons (head.instantiateTop replacement)
        (tail.instantiateTop replacement) :=
  rfl

/-- 关系原子的顶部实例化只作用于参数列。 -/
@[simp] theorem Formula.instantiateTop_rel
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (relation : σ.RelSymbol)
    (arguments : Arguments σ (sort :: bound) free
      (σ.relDomain relation)) :
    (Formula.rel relation arguments).instantiateTop replacement =
      Formula.rel relation (arguments.instantiateTop replacement) :=
  rfl

/-- 等式公式的顶部实例化只分别实例化两端。 -/
@[simp] theorem Formula.instantiateTop_equal
    {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort equalitySort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (left right : Term σ (sort :: bound) free equalitySort) :
    (Formula.equal left right).instantiateTop replacement =
      Formula.equal (left.instantiateTop replacement)
        (right.instantiateTop replacement) :=
  rfl

end FirstOrder
end Logic
end YesMetaZFC
