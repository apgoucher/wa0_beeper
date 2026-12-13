-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.Signature

/-!
# 内在良构的一阶语法核

本模块只允许构造排序正确、元数正确且作用域正确的项和公式。

* bound 与 free 变量分别由有限排序上下文索引；
* 函数和关系的参数由签名中的排序列表索引；
* 等式两端在类型上具有同一排序；
* 量词体直接处于扩展后的 bound 上下文；
* 重命名与替换统一表达为上下文之间的保排序映射。

因此本层不存在 raw AST、良构谓词、作用域谓词、合法性 Bool 检查器或 checked
包装。稳定自然数变量编号属于后续序列化层，不进入语法核。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

/-- 排序上下文。列表头表示最近引入的变量。 -/
abbrev SortContext (σ : Signature.{u, v, w}) := List σ.SortSymbol

/--
排序上下文中的变量。构造子同时证明变量存在于上下文并具有指定排序。
-/
inductive Variable {S : Type u} : List S → S → Type u where
  | here {Γ : List S} {s : S} : Variable (s :: Γ) s
  | there {Γ : List S} {s t : S} : Variable Γ s → Variable (t :: Γ) s

namespace Variable

/-- 变量的 de Bruijn 位置，仅供后续序列化使用。 -/
def index {S : Type u} {Γ : List S} {s : S} : Variable Γ s → Nat
  | .here => 0
  | .there entry => entry.index + 1

/-- 在上下文尾部加入变量后，原变量保持原有 de Bruijn 位置。 -/
def appendRight {S : Type u} {Γ : List S} {s : S}
    (introduced : S) : Variable Γ s → Variable (Γ ++ [introduced]) s
  | .here => .here
  | .there previous => .there (appendRight introduced previous)

/-- 上下文尾部新加入的变量。 -/
def last {S : Type u} (Γ : List S) (s : S) : Variable (Γ ++ [s]) s :=
  match Γ with
  | [] => .here
  | _ :: tail => .there (last tail s)

end Variable

/-- 两个排序上下文之间的保排序变量映射。 -/
abbrev VariableRenaming {S : Type u} (source target : List S) :=
  {s : S} → Variable source s → Variable target s

namespace VariableRenaming

/-- 恒等变量映射。 -/
def id {S : Type u} {Γ : List S} : VariableRenaming Γ Γ :=
  fun entry => entry

/-- 从空上下文到任意上下文的唯一重命名。 -/
def empty {S : Type u} {Γ : List S} : VariableRenaming [] Γ :=
  fun entry => nomatch entry

/-- 将整个源上下文嵌入扩展后的上下文。 -/
def weaken {S : Type u} {Γ : List S} (introduced : S) :
    VariableRenaming Γ (introduced :: Γ) :=
  fun entry => .there entry

/-- 将整个源上下文嵌入其尾扩展。 -/
def appendRight {S : Type u} {Γ : List S} (introduced : S) :
    VariableRenaming Γ (Γ ++ [introduced]) :=
  Variable.appendRight introduced

/-- 重命名穿过同一个新 binder。 -/
def lift {S : Type u} {source target : List S} {introduced : S}
    (ρ : VariableRenaming source target) :
    VariableRenaming (introduced :: source) (introduced :: target) :=
  fun entry =>
    match entry with
    | .here => .here
    | .there previous => .there (ρ previous)

end VariableRenaming

/--
同时作用于 bound/free 上下文的重命名。`.id` 是显式快路径，不把恒等性藏在函数
外延等式里。
-/
inductive Renaming (σ : Signature.{u, v, w}) :
    SortContext σ → SortContext σ → SortContext σ → SortContext σ →
      Type (max u v w) where
  | id {bound free : SortContext σ} : Renaming σ bound free bound free
  | map {sourceBound sourceFree targetBound targetFree : SortContext σ} :
      VariableRenaming sourceBound targetBound →
      VariableRenaming sourceFree targetFree →
      Renaming σ sourceBound sourceFree targetBound targetFree

namespace Renaming

/-- 仅改变 bound 上下文。 -/
def bound {σ : Signature.{u, v, w}}
    {sourceBound targetBound free : SortContext σ}
    (ρ : VariableRenaming sourceBound targetBound) :
    Renaming σ sourceBound free targetBound free :=
  .map ρ VariableRenaming.id

/-- 仅改变 free 上下文。 -/
def free {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree) :
    Renaming σ bound sourceFree bound targetFree :=
  .map VariableRenaming.id ρ

/-- 在 bound 上下文头部加入一个变量。 -/
def weakenBound {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    Renaming σ bound free (introduced :: bound) free :=
  .bound (VariableRenaming.weaken introduced)

/-- 在 free 上下文头部加入一个变量。 -/
def weakenFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    Renaming σ bound free bound (introduced :: free) :=
  .free (VariableRenaming.weaken introduced)

/-- 将空 free 上下文嵌入任意 free 上下文。 -/
def emptyFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    Renaming σ bound [] bound free :=
  match free with
  | [] => .id
  | _ :: _ => .free VariableRenaming.empty

/-- 重命名穿过同一个新 binder；恒等重命名保持 `.id`。 -/
def liftBound {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol) :
    Renaming σ sourceBound sourceFree targetBound targetFree →
      Renaming σ (introduced :: sourceBound) sourceFree
        (introduced :: targetBound) targetFree
  | .id => .id
  | .map boundRenaming freeRenaming =>
      .map (VariableRenaming.lift boundRenaming) freeRenaming

end Renaming

mutual

/-- 内在排序的一阶项。 -/
inductive Term (σ : Signature.{u, v, w})
    (bound free : SortContext σ) : σ.SortSymbol → Type (max u v w) where
  | bvar {sort : σ.SortSymbol} :
      Variable bound sort → Term σ bound free sort
  | fvar {sort : σ.SortSymbol} :
      Variable free sort → Term σ bound free sort
  | app (function : σ.FuncSymbol) :
      Arguments σ bound free (σ.funcDomain function) →
        Term σ bound free (σ.funcCodomain function)

/-- 由排序列表索引的异质参数列。 -/
inductive Arguments (σ : Signature.{u, v, w})
    (bound free : SortContext σ) : List σ.SortSymbol →
    Type (max u v w) where
  | nil : Arguments σ bound free []
  | cons {sort : σ.SortSymbol} {sorts : List σ.SortSymbol} :
      Term σ bound free sort → Arguments σ bound free sorts →
        Arguments σ bound free (sort :: sorts)

end

/-- 内在排序且内在作用域正确的一阶公式。 -/
inductive Formula (σ : Signature.{u, v, w}) :
    SortContext σ → SortContext σ → Type (max u v w) where
  | falsum {bound free : SortContext σ} : Formula σ bound free
  | truth {bound free : SortContext σ} : Formula σ bound free
  | rel {bound free : SortContext σ} (relation : σ.RelSymbol) :
      Arguments σ bound free (σ.relDomain relation) → Formula σ bound free
  | equal {bound free : SortContext σ} {sort : σ.SortSymbol} :
      Term σ bound free sort → Term σ bound free sort → Formula σ bound free
  | neg {bound free : SortContext σ} :
      Formula σ bound free → Formula σ bound free
  | conj {bound free : SortContext σ} :
      Formula σ bound free → Formula σ bound free → Formula σ bound free
  | disj {bound free : SortContext σ} :
      Formula σ bound free → Formula σ bound free → Formula σ bound free
  | imp {bound free : SortContext σ} :
      Formula σ bound free → Formula σ bound free → Formula σ bound free
  | iff {bound free : SortContext σ} :
      Formula σ bound free → Formula σ bound free → Formula σ bound free
  | forallE {bound free : SortContext σ} (sort : σ.SortSymbol) :
      Formula σ (sort :: bound) free → Formula σ bound free
  | existsE {bound free : SortContext σ} (sort : σ.SortSymbol) :
      Formula σ (sort :: bound) free → Formula σ bound free

/-- 没有外层 bound 变量的项。 -/
abbrev OpenTerm (σ : Signature.{u, v, w})
    (free : SortContext σ) (sort : σ.SortSymbol) :=
  Term σ [] free sort

/-- 没有外层 bound 变量的公式。 -/
abbrev OpenFormula (σ : Signature.{u, v, w})
    (free : SortContext σ) :=
  Formula σ [] free

/-- 没有 bound 或 free 变量的闭句。 -/
abbrev Sentence (σ : Signature.{u, v, w}) :=
  Formula σ [] []

mutual

/-- 执行非恒等项重命名。公共入口 `Term.rename` 负责恒等快路径。 -/
def Term.renameMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree) :
    {sort : σ.SortSymbol} →
      Term σ sourceBound sourceFree sort → Term σ targetBound targetFree sort
  | _, .bvar entry => .bvar (boundRenaming entry)
  | _, .fvar entry => .fvar (freeRenaming entry)
  | _, .app function arguments =>
      .app function
        (Arguments.renameMapped boundRenaming freeRenaming arguments)

/-- 执行非恒等参数列重命名。 -/
def Arguments.renameMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree) :
    {sorts : List σ.SortSymbol} →
      Arguments σ sourceBound sourceFree sorts →
        Arguments σ targetBound targetFree sorts
  | _, .nil => .nil
  | _, .cons term rest =>
      .cons (term.renameMapped boundRenaming freeRenaming)
        (Arguments.renameMapped boundRenaming freeRenaming rest)

end

/-- 同时重命名项的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def Term.rename {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (ρ : Renaming σ sourceBound sourceFree targetBound targetFree)
    {sort : σ.SortSymbol} (term : Term σ sourceBound sourceFree sort) :
    Term σ targetBound targetFree sort :=
  match ρ with
  | .id => term
  | .map boundRenaming freeRenaming =>
      term.renameMapped boundRenaming freeRenaming

/-- 同时重命名参数列的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def Arguments.rename {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (ρ : Renaming σ sourceBound sourceFree targetBound targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ sourceBound sourceFree sorts) :
    Arguments σ targetBound targetFree sorts :=
  match ρ with
  | .id => arguments
  | .map boundRenaming freeRenaming =>
      arguments.renameMapped boundRenaming freeRenaming

/-- 项穿过一个新 binder。 -/
def Term.weakenBound {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (introduced : σ.SortSymbol) (term : Term σ bound free sort) :
    Term σ (introduced :: bound) free sort :=
  term.rename (Renaming.weakenBound introduced)

/-- 参数列穿过一个新 binder。 -/
def Arguments.weakenBound {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sorts : List σ.SortSymbol}
    (introduced : σ.SortSymbol)
    (arguments : Arguments σ bound free sorts) :
    Arguments σ (introduced :: bound) free sorts :=
  arguments.rename (Renaming.weakenBound introduced)

/-- 无 bound 变量的项可规范嵌入任意 binder 上下文。 -/
def Term.embedBoundClosed {σ : Signature.{u, v, w}}
    {free : SortContext σ} {sort : σ.SortSymbol} :
    (targetBound : SortContext σ) →
      Term σ [] free sort → Term σ targetBound free sort
  | [], term => term
  | introduced :: rest, term =>
      (term.embedBoundClosed rest).weakenBound introduced

/-- 扩展 free 上下文中新引入的规范自由变量项。 -/
def Term.newestFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (sort : σ.SortSymbol) :
    Term σ bound (sort :: free) sort :=
  .fvar .here

/-- 项穿过一个新 free 变量。 -/
def Term.weakenFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (introduced : σ.SortSymbol) (term : Term σ bound free sort) :
    Term σ bound (introduced :: free) sort :=
  term.rename (Renaming.weakenFree introduced)

/-- 参数列穿过一个新 free 变量。 -/
def Arguments.weakenFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sorts : List σ.SortSymbol}
    (introduced : σ.SortSymbol)
    (arguments : Arguments σ bound free sorts) :
    Arguments σ bound (introduced :: free) sorts :=
  arguments.rename (Renaming.weakenFree introduced)

namespace Formula

/-- 执行非恒等公式重命名。公共入口 `Formula.rename` 负责恒等快路径。 -/
def renameMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree) :
    Formula σ sourceBound sourceFree → Formula σ targetBound targetFree
  | .falsum => .falsum
  | .truth => .truth
  | .rel relation arguments =>
      .rel relation
        (Arguments.renameMapped boundRenaming freeRenaming arguments)
  | .equal left right =>
      .equal (left.renameMapped boundRenaming freeRenaming)
        (right.renameMapped boundRenaming freeRenaming)
  | .neg body => .neg (renameMapped boundRenaming freeRenaming body)
  | .conj left right =>
      .conj (renameMapped boundRenaming freeRenaming left)
        (renameMapped boundRenaming freeRenaming right)
  | .disj left right =>
      .disj (renameMapped boundRenaming freeRenaming left)
        (renameMapped boundRenaming freeRenaming right)
  | .imp left right =>
      .imp (renameMapped boundRenaming freeRenaming left)
        (renameMapped boundRenaming freeRenaming right)
  | .iff left right =>
      .iff (renameMapped boundRenaming freeRenaming left)
        (renameMapped boundRenaming freeRenaming right)
  | .forallE sort body =>
      .forallE sort
        (renameMapped (VariableRenaming.lift boundRenaming)
          freeRenaming body)
  | .existsE sort body =>
      .existsE sort
        (renameMapped (VariableRenaming.lift boundRenaming)
          freeRenaming body)

/-- 同时重命名公式的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def rename {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (ρ : Renaming σ sourceBound sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    Formula σ targetBound targetFree :=
  match ρ with
  | .id => formula
  | .map boundRenaming freeRenaming =>
      renameMapped boundRenaming freeRenaming formula

/-- 公式穿过一个新 free 变量。新变量在结果中按构造不可出现。 -/
def weakenFree {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol)
    (formula : Formula σ bound free) :
    Formula σ bound (introduced :: free) :=
  formula.rename (Renaming.weakenFree introduced)

/-- 将闭句嵌入任意 free 上下文。 -/
def fromSentence {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sentence : Sentence σ) :
    OpenFormula σ free :=
  sentence.rename Renaming.emptyFree

end Formula

/-- 将一个变量上下文解释为目标上下文中的同排序项。 -/
abbrev VariableSubstitution (σ : Signature.{u, v, w})
    (source targetBound targetFree : SortContext σ) :=
  {sort : σ.SortSymbol} →
    Variable source sort → Term σ targetBound targetFree sort

namespace VariableSubstitution

/-- 从空变量上下文到任意项上下文的唯一替换。 -/
def empty {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    VariableSubstitution σ [] bound free :=
  fun entry => nomatch entry

/-- 在变量替换头部指定一个项像，其余变量沿用既有替换。 -/
def cons {σ : Signature.{u, v, w}}
    {source bound free : SortContext σ} {sort : σ.SortSymbol}
    (head : Term σ bound free sort)
    (tail : VariableSubstitution σ source bound free) :
    VariableSubstitution σ (sort :: source) bound free :=
  fun entry =>
    match entry with
    | .here => head
    | .there previous => tail previous

/-- bound 变量的恒等替换。 -/
def boundId {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    VariableSubstitution σ bound bound free :=
  fun entry => .bvar entry

/-- free 变量的恒等替换。 -/
def freeId {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    VariableSubstitution σ free bound free :=
  fun entry => .fvar entry

/-- 替换结果整体穿过一个新 binder。 -/
def weakenBound {σ : Signature.{u, v, w}}
    {source targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (substitution : VariableSubstitution σ source targetBound targetFree) :
    VariableSubstitution σ source (introduced :: targetBound) targetFree :=
  fun entry => (substitution entry).weakenBound introduced

/-- bound 替换穿过同一个新 binder。 -/
def liftBound {σ : Signature.{u, v, w}}
    {source targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (substitution : VariableSubstitution σ source targetBound targetFree) :
    VariableSubstitution σ (introduced :: source)
      (introduced :: targetBound) targetFree :=
  fun entry =>
    match entry with
    | .here => .bvar .here
    | .there previous =>
        (substitution previous).weakenBound introduced

/-- 用一个项实例化上下文顶部的 bound 变量。 -/
def instantiateTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    VariableSubstitution σ (sort :: bound) bound free :=
  fun entry =>
    match entry with
    | .here => replacement
    | .there previous => .bvar previous

/-- 原 bound 变量在引入新 binder 后整体后移。 -/
def abstractBound {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    VariableSubstitution σ bound (introduced :: bound) free
  | _, entry => .bvar (.there entry)

/-- free 上下文顶部变量转为最新 binder，其余 free 变量保持不变。 -/
def abstractFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol} :
    VariableSubstitution σ (sort :: free) (sort :: bound) free
  | _, .here => .bvar .here
  | _, .there previous => .fvar previous

end VariableSubstitution

/--
同时作用于 bound/free 变量的替换。`.id` 使恒等替换无需检查语法树根节点以下内容。
-/
inductive Substitution (σ : Signature.{u, v, w}) :
    SortContext σ → SortContext σ → SortContext σ → SortContext σ →
      Type (max u v w) where
  | id {bound free : SortContext σ} :
      Substitution σ bound free bound free
  | map {sourceBound sourceFree targetBound targetFree : SortContext σ} :
      VariableSubstitution σ sourceBound targetBound targetFree →
      VariableSubstitution σ sourceFree targetBound targetFree →
      Substitution σ sourceBound sourceFree targetBound targetFree

namespace Substitution

/-- 替换穿过同一个新 binder；恒等替换保持 `.id`。 -/
def liftBound {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol) :
    Substitution σ sourceBound sourceFree targetBound targetFree →
      Substitution σ (introduced :: sourceBound) sourceFree
        (introduced :: targetBound) targetFree
  | .id => .id
  | .map boundSubstitution freeSubstitution =>
      .map (VariableSubstitution.liftBound introduced boundSubstitution)
        (VariableSubstitution.weakenBound introduced freeSubstitution)

/-- 用一个项实例化上下文顶部的 bound 变量。 -/
def instantiateTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    Substitution σ (sort :: bound) free bound free :=
  .map (VariableSubstitution.instantiateTop replacement)
    VariableSubstitution.freeId

/-- free 上下文顶部变量转为最新 binder。 -/
def abstractFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol} :
    Substitution σ bound (sort :: free) (sort :: bound) free :=
  .map (VariableSubstitution.abstractBound sort)
    VariableSubstitution.abstractFreeTop

end Substitution

mutual

/-- 执行非恒等项替换。公共入口 `Term.substitute` 负责恒等快路径。 -/
def Term.substituteMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree) :
    {sort : σ.SortSymbol} →
      Term σ sourceBound sourceFree sort → Term σ targetBound targetFree sort
  | _, .bvar entry => boundSubstitution entry
  | _, .fvar entry => freeSubstitution entry
  | _, .app function arguments =>
      .app function
        (Arguments.substituteMapped boundSubstitution freeSubstitution arguments)

/-- 执行非恒等参数列替换。 -/
def Arguments.substituteMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree) :
    {sorts : List σ.SortSymbol} →
      Arguments σ sourceBound sourceFree sorts →
        Arguments σ targetBound targetFree sorts
  | _, .nil => .nil
  | _, .cons term rest =>
      .cons (term.substituteMapped boundSubstitution freeSubstitution)
        (Arguments.substituteMapped boundSubstitution freeSubstitution rest)

end

/-- 同时替换项的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def Term.substitute {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (τ : Substitution σ sourceBound sourceFree targetBound targetFree)
    {sort : σ.SortSymbol} (term : Term σ sourceBound sourceFree sort) :
    Term σ targetBound targetFree sort :=
  match τ with
  | .id => term
  | .map boundSubstitution freeSubstitution =>
      term.substituteMapped boundSubstitution freeSubstitution

/-- 同时替换参数列的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def Arguments.substitute {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (τ : Substitution σ sourceBound sourceFree targetBound targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ sourceBound sourceFree sorts) :
    Arguments σ targetBound targetFree sorts :=
  match τ with
  | .id => arguments
  | .map boundSubstitution freeSubstitution =>
      arguments.substituteMapped boundSubstitution freeSubstitution

/-- 用同排序项实例化项最外层的 binder。 -/
def Term.instantiateTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort resultSort : σ.SortSymbol}
    (body : Term σ (sort :: bound) free resultSort)
    (replacement : Term σ bound free sort) :
    Term σ bound free resultSort :=
  body.substitute (Substitution.instantiateTop replacement)

/-- 用同排序项实例化异质参数列最外层的 binder。 -/
def Arguments.instantiateTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ (sort :: bound) free sorts)
    (replacement : Term σ bound free sort) :
    Arguments σ bound free sorts :=
  arguments.substitute (Substitution.instantiateTop replacement)

namespace Formula

/-- 执行非恒等公式替换。公共入口 `Formula.substitute` 负责恒等快路径。 -/
def substituteMapped {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree) :
    Formula σ sourceBound sourceFree → Formula σ targetBound targetFree
  | .falsum => .falsum
  | .truth => .truth
  | .rel relation arguments =>
      .rel relation
        (Arguments.substituteMapped boundSubstitution freeSubstitution arguments)
  | .equal left right =>
      .equal (left.substituteMapped boundSubstitution freeSubstitution)
        (right.substituteMapped boundSubstitution freeSubstitution)
  | .neg body =>
      .neg (substituteMapped boundSubstitution freeSubstitution body)
  | .conj left right =>
      .conj (substituteMapped boundSubstitution freeSubstitution left)
        (substituteMapped boundSubstitution freeSubstitution right)
  | .disj left right =>
      .disj (substituteMapped boundSubstitution freeSubstitution left)
        (substituteMapped boundSubstitution freeSubstitution right)
  | .imp left right =>
      .imp (substituteMapped boundSubstitution freeSubstitution left)
        (substituteMapped boundSubstitution freeSubstitution right)
  | .iff left right =>
      .iff (substituteMapped boundSubstitution freeSubstitution left)
        (substituteMapped boundSubstitution freeSubstitution right)
  | .forallE sort body =>
      .forallE sort
        (substituteMapped
          (VariableSubstitution.liftBound sort boundSubstitution)
          (VariableSubstitution.weakenBound sort freeSubstitution)
          body)
  | .existsE sort body =>
      .existsE sort
        (substituteMapped
          (VariableSubstitution.liftBound sort boundSubstitution)
          (VariableSubstitution.weakenBound sort freeSubstitution)
          body)

/-- 同时替换公式的 bound 与 free 变量；恒等情形在根节点直接返回。 -/
def substitute {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (τ : Substitution σ sourceBound sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    Formula σ targetBound targetFree :=
  match τ with
  | .id => formula
  | .map boundSubstitution freeSubstitution =>
      substituteMapped boundSubstitution freeSubstitution formula

/-- 用同排序项实例化公式体最外层的 binder。 -/
def instantiateTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (body : Formula σ (sort :: bound) free) :
    Formula σ bound free :=
  body.substitute (Substitution.instantiateTop replacement)

/--
把 free 上下文顶部变量转为最新 binder。该操作不需要 freshness 或自然数避让证明。
-/
def abstractFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (body : Formula σ bound (sort :: free)) :
    Formula σ (sort :: bound) free :=
  body.substitute Substitution.abstractFreeTop

/-- 量化 free 上下文顶部变量。 -/
def forallFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ bound (sort :: free)) :
    Formula σ bound free :=
  .forallE sort body.abstractFreeTop

/-- 存在量化 free 上下文顶部变量。 -/
def existsFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ bound (sort :: free)) :
    Formula σ bound free :=
  .existsE sort body.abstractFreeTop

end Formula

mutual

/-- 项的结构节点数。 -/
def Term.size {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol} :
    Term σ bound free sort → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .app _ arguments => arguments.size + 1

/-- 参数列中所有项的结构节点数。 -/
def Arguments.size {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} :
    {sorts : List σ.SortSymbol} → Arguments σ bound free sorts → Nat
  | _, .nil => 0
  | _, .cons term rest => term.size + rest.size

end

namespace VariableRenaming

/-- 恒等变量映射穿过 binder 后仍与恒等映射外延相等。 -/
@[simp] theorem lift_id {S : Type u} {Γ : List S} {introduced : S} :
    (lift (introduced := introduced) (id (Γ := Γ)) :
      VariableRenaming (introduced :: Γ) (introduced :: Γ)) =
      (id : VariableRenaming (introduced :: Γ) (introduced :: Γ)) := by
  funext sort entry
  cases entry <;> rfl

end VariableRenaming

/-!
## 局部归约方程

这些方程只展开一个语法构造子。后续证明使用它们，而不把完整重命名执行器加入
`simp` 展开集。
-/

@[simp] theorem Term.weakenBound_bvar {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort introduced : σ.SortSymbol}
    (entry : Variable bound sort) :
    (Term.bvar entry : Term σ bound free sort).weakenBound introduced =
      .bvar (.there entry) :=
  rfl

@[simp] theorem Term.weakenBound_fvar {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort introduced : σ.SortSymbol}
    (entry : Variable free sort) :
    (Term.fvar entry : Term σ bound free sort).weakenBound introduced =
      .fvar entry :=
  rfl

@[simp] theorem Term.weakenBound_app {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {introduced : σ.SortSymbol}
    (function : σ.FuncSymbol)
    (arguments : Arguments σ bound free (σ.funcDomain function)) :
    (Term.app function arguments).weakenBound introduced =
      .app function (arguments.weakenBound introduced) :=
  rfl

@[simp] theorem Arguments.weakenBound_nil {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {introduced : σ.SortSymbol} :
    (Arguments.nil : Arguments σ bound free []).weakenBound introduced =
      .nil :=
  rfl

@[simp] theorem Arguments.weakenBound_cons {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort introduced : σ.SortSymbol}
    {sorts : List σ.SortSymbol} (term : Term σ bound free sort)
    (rest : Arguments σ bound free sorts) :
    (Arguments.cons term rest).weakenBound introduced =
      .cons (term.weakenBound introduced) (rest.weakenBound introduced) :=
  rfl

@[simp] theorem Term.embedBoundClosed_fvar {σ : Signature.{u, v, w}}
    {free : SortContext σ} {sort : σ.SortSymbol}
    (targetBound : SortContext σ) (entry : Variable free sort) :
    (Term.fvar entry : Term σ [] free sort).embedBoundClosed targetBound =
      .fvar entry := by
  induction targetBound with
  | nil => rfl
  | cons introduced rest ih =>
      simp [Term.embedBoundClosed, ih]

@[simp] theorem Formula.weakenFree_forallE {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {introduced sort : σ.SortSymbol}
    (body : Formula σ (sort :: bound) free) :
    (Formula.forallE sort body).weakenFree introduced =
      .forallE sort (body.weakenFree introduced) :=
  by
    simp [Formula.weakenFree, Formula.rename, Renaming.weakenFree,
      Renaming.free, Formula.renameMapped]

@[simp] theorem Formula.weakenFree_existsE {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {introduced sort : σ.SortSymbol}
    (body : Formula σ (sort :: bound) free) :
    (Formula.existsE sort body).weakenFree introduced =
      .existsE sort (body.weakenFree introduced) :=
  by
    simp [Formula.weakenFree, Formula.rename, Renaming.weakenFree,
      Renaming.free, Formula.renameMapped]

/-!
## 基础代数律

这些定律只依赖语法结构，在内核中统一证明；下游不再为每一种对象公式重复恢复
重命名与替换的恒等性。
-/

mutual

/-- 两次非恒等项替换可合并为一次遍历。 -/
@[simp] theorem Term.substituteMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableSubstitution σ middleBound targetBound targetFree)
    (outerFree : VariableSubstitution σ middleFree targetBound targetFree)
    (innerBound : VariableSubstitution σ sourceBound middleBound middleFree)
    (innerFree : VariableSubstitution σ sourceFree middleBound middleFree) :
    {sort : σ.SortSymbol} → (term : Term σ sourceBound sourceFree sort) →
      (term.substituteMapped innerBound innerFree).substituteMapped
          outerBound outerFree =
        term.substituteMapped
          (fun entry => (innerBound entry).substituteMapped
            outerBound outerFree)
          (fun entry => (innerFree entry).substituteMapped
            outerBound outerFree)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app function arguments => by
      simp [Term.substituteMapped, Arguments.substituteMapped_comp]

/-- 两次非恒等参数列替换可合并为一次遍历。 -/
@[simp] theorem Arguments.substituteMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableSubstitution σ middleBound targetBound targetFree)
    (outerFree : VariableSubstitution σ middleFree targetBound targetFree)
    (innerBound : VariableSubstitution σ sourceBound middleBound middleFree)
    (innerFree : VariableSubstitution σ sourceFree middleBound middleFree) :
    {sorts : List σ.SortSymbol} →
      (arguments : Arguments σ sourceBound sourceFree sorts) →
        (arguments.substituteMapped innerBound innerFree).substituteMapped
            outerBound outerFree =
          arguments.substituteMapped
            (fun entry => (innerBound entry).substituteMapped
              outerBound outerFree)
            (fun entry => (innerFree entry).substituteMapped
              outerBound outerFree)
  | _, .nil => rfl
  | _, .cons term rest => by
      simp [Arguments.substituteMapped, Term.substituteMapped_comp,
        Arguments.substituteMapped_comp]

end

mutual

/-- 非恒等项替换与 bound weakening 交换。 -/
@[simp] theorem Term.substituteMapped_weakenBound
    {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree) :
    {sort : σ.SortSymbol} → (term : Term σ sourceBound sourceFree sort) →
      (term.weakenBound introduced).substituteMapped
          (VariableSubstitution.liftBound introduced boundSubstitution)
          (VariableSubstitution.weakenBound introduced freeSubstitution) =
        (term.substituteMapped boundSubstitution freeSubstitution).weakenBound
          introduced
  | _, .bvar entry => by
      simp [Term.substituteMapped, VariableSubstitution.liftBound]
  | _, .fvar entry => by
      simp [Term.substituteMapped, VariableSubstitution.weakenBound]
  | _, .app function arguments => by
      simp [Term.substituteMapped,
        Arguments.substituteMapped_weakenBound]

/-- 非恒等参数列替换与 bound weakening 交换。 -/
@[simp] theorem Arguments.substituteMapped_weakenBound
    {σ : Signature.{u, v, w}}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree) :
    {sorts : List σ.SortSymbol} →
      (arguments : Arguments σ sourceBound sourceFree sorts) →
        (arguments.weakenBound introduced).substituteMapped
            (VariableSubstitution.liftBound introduced boundSubstitution)
            (VariableSubstitution.weakenBound introduced freeSubstitution) =
          (arguments.substituteMapped boundSubstitution
            freeSubstitution).weakenBound introduced
  | _, .nil => rfl
  | _, .cons term rest => by
      simp [Arguments.substituteMapped,
        Term.substituteMapped_weakenBound,
        Arguments.substituteMapped_weakenBound]

end

namespace VariableSubstitution

/-- bound 恒等替换穿过 binder 后仍是恒等替换。 -/
@[simp] theorem liftBound_boundId {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    (liftBound introduced (boundId (bound := bound) (free := free)) :
      VariableSubstitution σ (introduced :: bound)
        (introduced :: bound) free) =
      (boundId (bound := introduced :: bound) (free := free) :
        VariableSubstitution σ (introduced :: bound)
          (introduced :: bound) free) := by
  funext sort entry
  cases entry <;>
    simp [liftBound, boundId, Term.weakenBound, Term.rename,
      Renaming.weakenBound, Renaming.bound, Term.renameMapped,
      VariableRenaming.weaken]

/-- free 恒等替换的结果穿过 binder 后仍是 free 恒等替换。 -/
@[simp] theorem weakenBound_freeId {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    (weakenBound introduced (freeId (bound := bound) (free := free)) :
      VariableSubstitution σ free (introduced :: bound) free) =
      (freeId (bound := introduced :: bound) (free := free) :
        VariableSubstitution σ free (introduced :: bound) free) := by
  funext sort entry
  simp [weakenBound, freeId, Term.weakenBound, Term.rename,
    Renaming.weakenBound, Renaming.bound, Term.renameMapped,
    VariableRenaming.id]

/-- lifted 变量替换保持非恒等替换复合。 -/
@[simp] theorem liftBound_substituteMapped
    {σ : Signature.{u, v, w}}
    {source middleBound middleFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (outerBound : VariableSubstitution σ middleBound targetBound targetFree)
    (outerFree : VariableSubstitution σ middleFree targetBound targetFree)
    (inner : VariableSubstitution σ source middleBound middleFree) :
    (liftBound introduced
        (fun {sort} (entry : Variable source sort) =>
          (inner entry).substituteMapped outerBound outerFree) :
      VariableSubstitution σ (introduced :: source)
        (introduced :: targetBound) targetFree) =
      (fun {sort} (entry : Variable (introduced :: source) sort) =>
        (liftBound introduced inner entry).substituteMapped
          (liftBound introduced outerBound)
          (weakenBound introduced outerFree) :
        VariableSubstitution σ (introduced :: source)
          (introduced :: targetBound) targetFree) := by
  funext sort entry
  cases entry with
  | here => rfl
  | there previous =>
      simp [liftBound, Term.substituteMapped_weakenBound]

/-- weakened 变量替换保持非恒等替换复合。 -/
@[simp] theorem weakenBound_substituteMapped
    {σ : Signature.{u, v, w}}
    {source middleBound middleFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (outerBound : VariableSubstitution σ middleBound targetBound targetFree)
    (outerFree : VariableSubstitution σ middleFree targetBound targetFree)
    (inner : VariableSubstitution σ source middleBound middleFree) :
    (weakenBound introduced
        (fun {sort} (entry : Variable source sort) =>
          (inner entry).substituteMapped outerBound outerFree) :
      VariableSubstitution σ source (introduced :: targetBound) targetFree) =
      (fun {sort} (entry : Variable source sort) =>
        (weakenBound introduced inner entry).substituteMapped
          (liftBound introduced outerBound)
          (weakenBound introduced outerFree) :
        VariableSubstitution σ source (introduced :: targetBound) targetFree) := by
  funext sort entry
  simp [weakenBound, Term.substituteMapped_weakenBound]

end VariableSubstitution

/-- 两次非恒等公式替换可合并为一次遍历。 -/
@[simp] theorem Formula.substituteMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableSubstitution σ middleBound targetBound targetFree)
    (outerFree : VariableSubstitution σ middleFree targetBound targetFree)
    (innerBound : VariableSubstitution σ sourceBound middleBound middleFree)
    (innerFree : VariableSubstitution σ sourceFree middleBound middleFree) :
    (formula : Formula σ sourceBound sourceFree) →
      (formula.substituteMapped innerBound innerFree).substituteMapped
          outerBound outerFree =
        formula.substituteMapped
          (fun entry => (innerBound entry).substituteMapped
            outerBound outerFree)
          (fun entry => (innerFree entry).substituteMapped
            outerBound outerFree)
  | .falsum => rfl
  | .truth => rfl
  | .rel relation arguments => by
      simp [Formula.substituteMapped]
  | .equal left right => by
      simp [Formula.substituteMapped]
  | .neg body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .conj left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .disj left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .imp left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .iff left right => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .forallE sort body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]
  | .existsE sort body => by
      simp [Formula.substituteMapped, Formula.substituteMapped_comp]

end FirstOrder
end Logic
end YesMetaZFC
