-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.FirstOrder.HenkinTransport
import WA0Beeper.Foundation.Logic.FirstOrder.Derivation.Soundness

/-!
# 原签名到 Henkin 签名的内在嵌入

本模块给出原签名语法、理论和语义向 Henkin 常量扩张的统一搬运。
所有映射都直接作用于内在排序语法；没有 raw AST、良构检查或兼容包装。

反向保守性需要先把有限证明中的见证常量消去，单独放在后续模块中。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace HenkinSignature

universe u v w x

variable {σ : Signature.{u, v, w}}

/-! ## 重命名与替换的提升 -/

/-- 原签名变量替换逐项提升到 Henkin 扩张。 -/
def liftVariableSubstitution
    {source targetBound targetFree : SortContext σ}
    (substitution : VariableSubstitution σ source targetBound targetFree) :
    VariableSubstitution (HSignature σ) source targetBound targetFree :=
  fun entry => liftTerm (substitution entry)

/-- 原签名替换逐项提升到 Henkin 扩张。 -/
def liftSubstitution
    {sourceBound sourceFree targetBound targetFree : SortContext σ} :
    Substitution σ sourceBound sourceFree targetBound targetFree →
      Substitution (HSignature σ) sourceBound sourceFree
        targetBound targetFree
  | .id => .id
  | .map boundSubstitution freeSubstitution =>
      .map (liftVariableSubstitution boundSubstitution)
        (liftVariableSubstitution freeSubstitution)

theorem liftTerm_renameMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree)
    {sort : σ.SortSymbol}
    (term : Term σ sourceBound sourceFree sort) :
    liftTerm (term.renameMapped boundRenaming freeRenaming) =
      Term.renameMapped (σ := HSignature σ)
        boundRenaming freeRenaming (liftTerm term) := by
  exact Term.rec
    (motive_1 := fun _ term =>
      liftTerm (term.renameMapped boundRenaming freeRenaming) =
        Term.renameMapped (σ := HSignature σ)
          boundRenaming freeRenaming (liftTerm term))
    (motive_2 := fun _ arguments =>
      liftArguments
          (arguments.renameMapped boundRenaming freeRenaming) =
        Arguments.renameMapped (σ := HSignature σ)
          boundRenaming freeRenaming (liftArguments arguments))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function _ ih => by
      simpa only [Term.renameMapped, liftTerm_app] using
        congrArg
          (fun arguments =>
            Term.app (σ := HSignature σ)
              (HenkinFunc.base function) arguments)
          ih)
    rfl
    (fun _ _ ihHead ihTail => by
      simp only [Arguments.renameMapped, liftArguments_cons,
        ihHead, ihTail])
    term

theorem liftArguments_renameMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ sourceBound sourceFree sorts) :
    liftArguments
        (arguments.renameMapped boundRenaming freeRenaming) =
      Arguments.renameMapped (σ := HSignature σ)
        boundRenaming freeRenaming (liftArguments arguments) := by
  exact Arguments.rec (σ := σ) (bound := sourceBound) (free := sourceFree)
    (motive_1 := fun _ term =>
      liftTerm (term.renameMapped boundRenaming freeRenaming) =
        Term.renameMapped (σ := HSignature σ)
          boundRenaming freeRenaming (liftTerm term))
    (motive_2 := fun _ arguments =>
      liftArguments
          (arguments.renameMapped boundRenaming freeRenaming) =
        Arguments.renameMapped (σ := HSignature σ)
          boundRenaming freeRenaming (liftArguments arguments))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function _ ih => by
      simpa only [Term.renameMapped, liftTerm_app] using
        congrArg
          (fun arguments =>
            Term.app (σ := HSignature σ)
              (HenkinFunc.base function) arguments)
          ih)
    rfl
    (fun _ _ ihHead ihTail => by
      simp only [Arguments.renameMapped, liftArguments_cons,
        ihHead, ihTail])
    arguments

@[simp] theorem liftFormula_renameMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundRenaming : VariableRenaming sourceBound targetBound)
    (freeRenaming : VariableRenaming sourceFree targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    liftFormula
        (formula.renameMapped boundRenaming freeRenaming) =
      Formula.renameMapped (σ := HSignature σ)
        boundRenaming freeRenaming (liftFormula formula) := by
  induction formula generalizing targetBound targetFree with
  | falsum => rfl
  | truth => rfl
  | rel relation arguments =>
      simpa only [Formula.renameMapped, liftFormula_rel] using
        congrArg (Formula.rel (σ := HSignature σ) relation)
          (liftArguments_renameMapped
            boundRenaming freeRenaming arguments)
  | equal left right =>
      simp only [Formula.renameMapped, liftFormula_equal]
      rw [liftTerm_renameMapped boundRenaming freeRenaming left,
        liftTerm_renameMapped boundRenaming freeRenaming right]
  | neg body ih =>
      simp only [Formula.renameMapped, liftFormula_neg]
      rw [ih boundRenaming freeRenaming]
  | conj left right ihLeft ihRight =>
      simp only [Formula.renameMapped, liftFormula_conj]
      rw [ihLeft boundRenaming freeRenaming,
        ihRight boundRenaming freeRenaming]
  | disj left right ihLeft ihRight =>
      simp only [Formula.renameMapped, liftFormula_disj]
      rw [ihLeft boundRenaming freeRenaming,
        ihRight boundRenaming freeRenaming]
  | imp left right ihLeft ihRight =>
      simp only [Formula.renameMapped, liftFormula_imp]
      rw [ihLeft boundRenaming freeRenaming,
        ihRight boundRenaming freeRenaming]
  | iff left right ihLeft ihRight =>
      simp only [Formula.renameMapped, liftFormula_iff]
      rw [ihLeft boundRenaming freeRenaming,
        ihRight boundRenaming freeRenaming]
  | forallE sort body ih =>
      simp only [Formula.renameMapped, liftFormula_forallE]
      exact congrArg (Formula.forallE (σ := HSignature σ) sort)
        (ih (VariableRenaming.lift boundRenaming) freeRenaming)
  | existsE sort body ih =>
      simp only [Formula.renameMapped, liftFormula_existsE]
      exact congrArg (Formula.existsE (σ := HSignature σ) sort)
        (ih (VariableRenaming.lift boundRenaming) freeRenaming)

@[simp] theorem liftTerm_weakenBound
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (introduced : σ.SortSymbol) (term : Term σ bound free sort) :
    liftTerm (term.weakenBound introduced) =
      Term.weakenBound (σ := HSignature σ) introduced
        (liftTerm term) := by
  change
    liftTerm (term.renameMapped
      (VariableRenaming.weaken introduced) VariableRenaming.id) =
    Term.renameMapped (σ := HSignature σ)
      (VariableRenaming.weaken introduced) VariableRenaming.id
      (liftTerm term)
  exact liftTerm_renameMapped
    (VariableRenaming.weaken introduced) VariableRenaming.id term

@[simp] theorem liftVariableSubstitution_liftBound
    {source targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (substitution :
      VariableSubstitution σ source targetBound targetFree) :
    (liftVariableSubstitution
        (VariableSubstitution.liftBound introduced substitution) :
      VariableSubstitution (HSignature σ) (introduced :: source)
        (introduced :: targetBound) targetFree) =
      (VariableSubstitution.liftBound (σ := HSignature σ) introduced
        (liftVariableSubstitution substitution) :
      VariableSubstitution (HSignature σ) (introduced :: source)
        (introduced :: targetBound) targetFree) := by
  funext resultSort entry
  cases entry with
  | here => rfl
  | there previous =>
      exact liftTerm_weakenBound introduced (substitution previous)

@[simp] theorem liftVariableSubstitution_weakenBound
    {source targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (substitution :
      VariableSubstitution σ source targetBound targetFree) :
    (liftVariableSubstitution
        (VariableSubstitution.weakenBound introduced substitution) :
      VariableSubstitution (HSignature σ) source
        (introduced :: targetBound) targetFree) =
      (VariableSubstitution.weakenBound (σ := HSignature σ) introduced
        (liftVariableSubstitution substitution) :
      VariableSubstitution (HSignature σ) source
        (introduced :: targetBound) targetFree) := by
  funext resultSort entry
  exact liftTerm_weakenBound introduced (substitution entry)

@[simp] theorem liftVariableSubstitution_boundId
    {bound free : SortContext σ} :
    (liftVariableSubstitution
        (VariableSubstitution.boundId (σ := σ)
          (bound := bound) (free := free)) :
      VariableSubstitution (HSignature σ) bound bound free) =
      (VariableSubstitution.boundId (σ := HSignature σ)
        (bound := bound) (free := free) :
      VariableSubstitution (HSignature σ) bound bound free) := by
  funext resultSort entry
  exact liftTerm_bvar entry

@[simp] theorem liftVariableSubstitution_freeId
    {bound free : SortContext σ} :
    (liftVariableSubstitution
        (VariableSubstitution.freeId (σ := σ)
          (bound := bound) (free := free)) :
      VariableSubstitution (HSignature σ) free bound free) =
      (VariableSubstitution.freeId (σ := HSignature σ)
        (bound := bound) (free := free) :
      VariableSubstitution (HSignature σ) free bound free) := by
  funext resultSort entry
  exact liftTerm_fvar entry

@[simp] theorem liftVariableSubstitution_instantiateTop
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    (liftVariableSubstitution
        (VariableSubstitution.instantiateTop replacement) :
      VariableSubstitution (HSignature σ) (sort :: bound) bound free) =
      (VariableSubstitution.instantiateTop (σ := HSignature σ)
        (liftTerm replacement) :
      VariableSubstitution (HSignature σ) (sort :: bound) bound free) := by
  funext resultSort entry
  cases entry with
  | here => rfl
  | there previous =>
      exact liftTerm_bvar previous

@[simp] theorem liftVariableSubstitution_abstractBound
    {bound free : SortContext σ} (introduced : σ.SortSymbol) :
    (liftVariableSubstitution
        (VariableSubstitution.abstractBound (σ := σ)
          (bound := bound) (free := free) introduced) :
      VariableSubstitution (HSignature σ) bound
        (introduced :: bound) free) =
      (VariableSubstitution.abstractBound (σ := HSignature σ)
        (bound := bound) (free := free) introduced :
      VariableSubstitution (HSignature σ) bound
        (introduced :: bound) free) := by
  funext resultSort entry
  exact liftTerm_bvar (.there entry)

@[simp] theorem liftVariableSubstitution_abstractFreeTop
    {bound free : SortContext σ} {sort : σ.SortSymbol} :
    (liftVariableSubstitution
        (VariableSubstitution.abstractFreeTop (σ := σ)
          (bound := bound) (free := free) (sort := sort)) :
      VariableSubstitution (HSignature σ) (sort :: free)
        (sort :: bound) free) =
      (VariableSubstitution.abstractFreeTop (σ := HSignature σ)
        (bound := bound) (free := free) (sort := sort) :
      VariableSubstitution (HSignature σ) (sort :: free)
        (sort :: bound) free) := by
  funext resultSort entry
  cases entry with
  | here => rfl
  | there previous =>
      exact liftTerm_fvar previous

@[simp] theorem liftSubstitution_instantiateTop
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    liftSubstitution (Substitution.instantiateTop replacement) =
      Substitution.instantiateTop (σ := HSignature σ)
        (liftTerm replacement) := by
  change
    Substitution.map
        (liftVariableSubstitution
          (VariableSubstitution.instantiateTop replacement))
        (liftVariableSubstitution
          (VariableSubstitution.freeId (σ := σ))) =
      Substitution.map
        (VariableSubstitution.instantiateTop (σ := HSignature σ)
          (liftTerm replacement))
        (VariableSubstitution.freeId (σ := HSignature σ))
  rw [liftVariableSubstitution_instantiateTop,
    liftVariableSubstitution_freeId]

@[simp] theorem liftSubstitution_abstractFreeTop
    {bound free : SortContext σ} {sort : σ.SortSymbol} :
    liftSubstitution
        (Substitution.abstractFreeTop (σ := σ)
          (bound := bound) (free := free) (sort := sort)) =
      (Substitution.abstractFreeTop (σ := HSignature σ)
        (bound := bound) (free := free) (sort := sort)) := by
  change
    Substitution.map
        (liftVariableSubstitution
          (VariableSubstitution.abstractBound (σ := σ) sort))
        (liftVariableSubstitution
          (VariableSubstitution.abstractFreeTop (σ := σ))) =
      Substitution.map
        (VariableSubstitution.abstractBound (σ := HSignature σ) sort)
        (VariableSubstitution.abstractFreeTop (σ := HSignature σ))
  rw [liftVariableSubstitution_abstractBound,
    liftVariableSubstitution_abstractFreeTop]

@[simp] theorem liftSubstitution_free_map
    {bound sourceFree targetFree : SortContext σ}
    (substitution :
      VariableSubstitution σ sourceFree bound targetFree) :
    liftSubstitution (Substitution.free_map substitution) =
      Substitution.free_map (σ := HSignature σ)
        (liftVariableSubstitution substitution) := by
  change
    Substitution.map
        (liftVariableSubstitution
          (VariableSubstitution.boundId (σ := σ)))
        (liftVariableSubstitution substitution) =
      Substitution.map
        (VariableSubstitution.boundId (σ := HSignature σ))
        (liftVariableSubstitution substitution)
  rw [liftVariableSubstitution_boundId]

theorem liftTerm_substituteMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree)
    {sort : σ.SortSymbol}
    (term : Term σ sourceBound sourceFree sort) :
    liftTerm
        (term.substituteMapped boundSubstitution freeSubstitution) =
      Term.substituteMapped (σ := HSignature σ)
        (liftVariableSubstitution boundSubstitution)
        (liftVariableSubstitution freeSubstitution) (liftTerm term) := by
  exact Term.rec
    (motive_1 := fun _ term =>
      liftTerm
          (term.substituteMapped boundSubstitution freeSubstitution) =
        Term.substituteMapped (σ := HSignature σ)
          (liftVariableSubstitution boundSubstitution)
          (liftVariableSubstitution freeSubstitution) (liftTerm term))
    (motive_2 := fun _ arguments =>
      liftArguments
          (arguments.substituteMapped boundSubstitution freeSubstitution) =
        Arguments.substituteMapped (σ := HSignature σ)
          (liftVariableSubstitution boundSubstitution)
          (liftVariableSubstitution freeSubstitution)
          (liftArguments arguments))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function _ ih => by
      simpa only [Term.substituteMapped, liftTerm_app] using
        congrArg
          (fun arguments =>
            Term.app (σ := HSignature σ)
              (HenkinFunc.base function) arguments)
          ih)
    rfl
    (fun _ _ ihHead ihTail => by
      simp only [Arguments.substituteMapped, liftArguments_cons,
        ihHead, ihTail])
    term

theorem liftArguments_substituteMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ sourceBound sourceFree sorts) :
    liftArguments
        (arguments.substituteMapped boundSubstitution freeSubstitution) =
      Arguments.substituteMapped (σ := HSignature σ)
        (liftVariableSubstitution boundSubstitution)
        (liftVariableSubstitution freeSubstitution)
        (liftArguments arguments) := by
  exact Arguments.rec (σ := σ) (bound := sourceBound) (free := sourceFree)
    (motive_1 := fun _ term =>
      liftTerm
          (term.substituteMapped boundSubstitution freeSubstitution) =
        Term.substituteMapped (σ := HSignature σ)
          (liftVariableSubstitution boundSubstitution)
          (liftVariableSubstitution freeSubstitution) (liftTerm term))
    (motive_2 := fun _ arguments =>
      liftArguments
          (arguments.substituteMapped boundSubstitution freeSubstitution) =
        Arguments.substituteMapped (σ := HSignature σ)
          (liftVariableSubstitution boundSubstitution)
          (liftVariableSubstitution freeSubstitution)
          (liftArguments arguments))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function _ ih => by
      simpa only [Term.substituteMapped, liftTerm_app] using
        congrArg
          (fun arguments =>
            Term.app (σ := HSignature σ)
              (HenkinFunc.base function) arguments)
          ih)
    rfl
    (fun _ _ ihHead ihTail => by
      simp only [Arguments.substituteMapped, liftArguments_cons,
        ihHead, ihTail])
    arguments

@[simp] theorem liftFormula_substituteMapped
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (boundSubstitution :
      VariableSubstitution σ sourceBound targetBound targetFree)
    (freeSubstitution :
      VariableSubstitution σ sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    liftFormula
        (formula.substituteMapped boundSubstitution freeSubstitution) =
      Formula.substituteMapped (σ := HSignature σ)
        (liftVariableSubstitution boundSubstitution)
        (liftVariableSubstitution freeSubstitution)
        (liftFormula formula) := by
  induction formula generalizing targetBound targetFree with
  | falsum => rfl
  | truth => rfl
  | rel relation arguments =>
      simpa only [Formula.substituteMapped, liftFormula_rel] using
        congrArg (Formula.rel (σ := HSignature σ) relation)
          (liftArguments_substituteMapped
            boundSubstitution freeSubstitution arguments)
  | equal left right =>
      simp only [Formula.substituteMapped, liftFormula_equal]
      rw [liftTerm_substituteMapped
          boundSubstitution freeSubstitution left,
        liftTerm_substituteMapped
          boundSubstitution freeSubstitution right]
  | neg body ih =>
      simp only [Formula.substituteMapped, liftFormula_neg]
      rw [ih boundSubstitution freeSubstitution]
  | conj left right ihLeft ihRight =>
      simp only [Formula.substituteMapped, liftFormula_conj]
      rw [ihLeft boundSubstitution freeSubstitution,
        ihRight boundSubstitution freeSubstitution]
  | disj left right ihLeft ihRight =>
      simp only [Formula.substituteMapped, liftFormula_disj]
      rw [ihLeft boundSubstitution freeSubstitution,
        ihRight boundSubstitution freeSubstitution]
  | imp left right ihLeft ihRight =>
      simp only [Formula.substituteMapped, liftFormula_imp]
      rw [ihLeft boundSubstitution freeSubstitution,
        ihRight boundSubstitution freeSubstitution]
  | iff left right ihLeft ihRight =>
      simp only [Formula.substituteMapped, liftFormula_iff]
      rw [ihLeft boundSubstitution freeSubstitution,
        ihRight boundSubstitution freeSubstitution]
  | forallE sort body ih =>
      simp only [Formula.substituteMapped, liftFormula_forallE]
      apply congrArg (Formula.forallE (σ := HSignature σ) sort)
      calc
        liftFormula
            (body.substituteMapped
              (VariableSubstitution.liftBound sort boundSubstitution)
              (VariableSubstitution.weakenBound sort freeSubstitution)) =
          Formula.substituteMapped (σ := HSignature σ)
            (liftVariableSubstitution
              (VariableSubstitution.liftBound sort boundSubstitution))
            (liftVariableSubstitution
              (VariableSubstitution.weakenBound sort freeSubstitution))
            (liftFormula body) :=
          ih (VariableSubstitution.liftBound sort boundSubstitution)
            (VariableSubstitution.weakenBound sort freeSubstitution)
        _ = Formula.substituteMapped (σ := HSignature σ)
            (VariableSubstitution.liftBound (σ := HSignature σ) sort
              (liftVariableSubstitution boundSubstitution))
            (VariableSubstitution.weakenBound (σ := HSignature σ) sort
              (liftVariableSubstitution freeSubstitution))
            (liftFormula body) := by
          rw [liftVariableSubstitution_liftBound,
            liftVariableSubstitution_weakenBound]
  | existsE sort body ih =>
      simp only [Formula.substituteMapped, liftFormula_existsE]
      apply congrArg (Formula.existsE (σ := HSignature σ) sort)
      calc
        liftFormula
            (body.substituteMapped
              (VariableSubstitution.liftBound sort boundSubstitution)
              (VariableSubstitution.weakenBound sort freeSubstitution)) =
          Formula.substituteMapped (σ := HSignature σ)
            (liftVariableSubstitution
              (VariableSubstitution.liftBound sort boundSubstitution))
            (liftVariableSubstitution
              (VariableSubstitution.weakenBound sort freeSubstitution))
            (liftFormula body) :=
          ih (VariableSubstitution.liftBound sort boundSubstitution)
            (VariableSubstitution.weakenBound sort freeSubstitution)
        _ = Formula.substituteMapped (σ := HSignature σ)
            (VariableSubstitution.liftBound (σ := HSignature σ) sort
              (liftVariableSubstitution boundSubstitution))
            (VariableSubstitution.weakenBound (σ := HSignature σ) sort
              (liftVariableSubstitution freeSubstitution))
            (liftFormula body) := by
          rw [liftVariableSubstitution_liftBound,
            liftVariableSubstitution_weakenBound]

@[simp] theorem liftFormula_substitute
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (τ : Substitution σ sourceBound sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    liftFormula (formula.substitute τ) =
      Formula.substitute (σ := HSignature σ) (liftSubstitution τ)
        (liftFormula formula) := by
  cases τ with
  | id => rfl
  | map boundSubstitution freeSubstitution =>
      exact liftFormula_substituteMapped
        boundSubstitution freeSubstitution formula

@[simp] theorem liftFormula_weakenFree
    {bound free : SortContext σ} (introduced : σ.SortSymbol)
    (formula : Formula σ bound free) :
    liftFormula (formula.weakenFree introduced) =
      Formula.weakenFree (σ := HSignature σ) introduced
        (liftFormula formula) := by
  change
    liftFormula (formula.renameMapped VariableRenaming.id
      (VariableRenaming.weaken introduced)) =
    Formula.renameMapped (σ := HSignature σ) VariableRenaming.id
      (VariableRenaming.weaken introduced) (liftFormula formula)
  exact liftFormula_renameMapped VariableRenaming.id
    (VariableRenaming.weaken introduced) formula

@[simp] theorem liftFormula_instantiateTop
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (formula : Formula σ (sort :: bound) free) :
    liftFormula (formula.instantiateTop replacement) =
      Formula.instantiateTop (σ := HSignature σ) (liftTerm replacement)
        (liftFormula formula) := by
  simpa only [Formula.instantiateTop,
    liftSubstitution_instantiateTop] using
    liftFormula_substitute
      (Substitution.instantiateTop replacement) formula

@[simp] theorem liftFormula_substituteFree
    {sourceFree targetFree : SortContext σ}
    (substitution : VariableSubstitution σ sourceFree [] targetFree)
    (formula : OpenFormula σ sourceFree) :
    liftFormula (formula.substituteFree substitution) =
      Formula.substituteFree (σ := HSignature σ)
        (liftVariableSubstitution substitution) (liftFormula formula) := by
  simpa only [Formula.substituteFree,
    liftSubstitution_free_map] using
    liftFormula_substitute
      (Substitution.free_map substitution) formula

@[simp] theorem liftFormula_forallFreeTop
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : OpenFormula σ (sort :: free)) :
    liftFormula (body.forallFreeTop sort) =
      Formula.forallFreeTop (σ := HSignature σ) sort
        (liftFormula body) := by
  unfold Formula.forallFreeTop Formula.abstractFreeTop
  apply congrArg (Formula.forallE (σ := HSignature σ) sort)
  simpa only [liftSubstitution_abstractFreeTop] using
    liftFormula_substitute
      (Substitution.abstractFreeTop (σ := σ)) body

@[simp] theorem liftFormula_existsFreeTop
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : OpenFormula σ (sort :: free)) :
    liftFormula (body.existsFreeTop sort) =
      Formula.existsFreeTop (σ := HSignature σ) sort
        (liftFormula body) := by
  unfold Formula.existsFreeTop Formula.abstractFreeTop
  apply congrArg (Formula.existsE (σ := HSignature σ) sort)
  simpa only [liftSubstitution_abstractFreeTop] using
    liftFormula_substitute
      (Substitution.abstractFreeTop (σ := σ)) body

@[simp] theorem liftFormula_fromSentence
    {free : SortContext σ} (sentence : Sentence σ) :
    liftFormula (Formula.fromSentence (free := free) sentence) =
      Formula.fromSentence (σ := HSignature σ) (free := free)
        (liftFormula sentence) := by
  cases free with
  | nil => rfl
  | cons head tail =>
      change
        liftFormula (Formula.renameMapped VariableRenaming.id
          (VariableRenaming.empty : VariableRenaming [] (head :: tail))
          sentence) =
        Formula.renameMapped (σ := HSignature σ) VariableRenaming.id
          (VariableRenaming.empty : VariableRenaming [] (head :: tail))
          (liftFormula sentence)
      exact liftFormula_renameMapped VariableRenaming.id
        VariableRenaming.empty sentence

/-! ## 无见证性与理论提升 -/

mutual

theorem liftTerm_not_usesWitness
    [DecidableEq σ.SortSymbol]
    (witnessSort : σ.SortSymbol) (witnessIndex : Nat)
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (term : Term σ bound free sort) :
    ¬ Term.usesWitness witnessSort witnessIndex (liftTerm term) := by
  exact Term.rec
    (motive_1 := fun _ term =>
      ¬ Term.usesWitness witnessSort witnessIndex (liftTerm term))
    (motive_2 := fun _ arguments =>
      ¬ Arguments.usesWitness witnessSort witnessIndex
        (liftArguments arguments))
    (fun _ hUses => by
      simp [liftTerm, Term.usesWitness] at hUses)
    (fun _ hUses => by
      simp [liftTerm, Term.usesWitness] at hUses)
    (fun _ _ ih => by
      simpa [liftTerm, Term.usesWitness] using ih)
    (by simp [liftArguments, Arguments.usesWitness])
    (fun _ _ ihHead ihTail => by
      simpa [liftArguments, Arguments.usesWitness] using
        And.intro ihHead ihTail)
    term

theorem liftArguments_not_usesWitness
    [DecidableEq σ.SortSymbol]
    (witnessSort : σ.SortSymbol) (witnessIndex : Nat)
    {bound free : SortContext σ} {sorts : List σ.SortSymbol}
    (arguments : Arguments σ bound free sorts) :
    ¬ Arguments.usesWitness witnessSort witnessIndex
      (liftArguments arguments) := by
  exact Arguments.rec (σ := σ) (bound := bound) (free := free)
    (motive_1 := fun _ term =>
      ¬ Term.usesWitness witnessSort witnessIndex (liftTerm term))
    (motive_2 := fun _ arguments =>
      ¬ Arguments.usesWitness witnessSort witnessIndex
        (liftArguments arguments))
    (fun _ hUses => by
      simp [liftTerm, Term.usesWitness] at hUses)
    (fun _ hUses => by
      simp [liftTerm, Term.usesWitness] at hUses)
    (fun _ _ ih => by
      simpa [liftTerm, Term.usesWitness] using ih)
    (by simp [liftArguments, Arguments.usesWitness])
    (fun _ _ ihHead ihTail => by
      simpa [liftArguments, Arguments.usesWitness] using
        And.intro ihHead ihTail)
    arguments

end

theorem liftFormula_not_usesWitness
    [DecidableEq σ.SortSymbol]
    (witnessSort : σ.SortSymbol) (witnessIndex : Nat)
    {bound free : SortContext σ}
    (formula : Formula σ bound free) :
    ¬ Formula.usesWitness witnessSort witnessIndex
      (liftFormula formula) := by
  induction formula with
  | falsum => simp [liftFormula, Formula.usesWitness]
  | truth => simp [liftFormula, Formula.usesWitness]
  | rel relation arguments =>
      exact liftArguments_not_usesWitness
        witnessSort witnessIndex arguments
  | equal left right =>
      simp [liftFormula, Formula.usesWitness,
        liftTerm_not_usesWitness witnessSort witnessIndex left,
        liftTerm_not_usesWitness witnessSort witnessIndex right]
  | neg body ih =>
      simpa [liftFormula, Formula.usesWitness] using ih
  | conj left right ihLeft ihRight =>
      simpa [liftFormula, Formula.usesWitness] using
        And.intro ihLeft ihRight
  | disj left right ihLeft ihRight =>
      simpa [liftFormula, Formula.usesWitness] using
        And.intro ihLeft ihRight
  | imp left right ihLeft ihRight =>
      simpa [liftFormula, Formula.usesWitness] using
        And.intro ihLeft ihRight
  | iff left right ihLeft ihRight =>
      simpa [liftFormula, Formula.usesWitness] using
        And.intro ihLeft ihRight
  | forallE sort body ih =>
      simpa [liftFormula, Formula.usesWitness] using ih
  | existsE sort body ih =>
      simpa [liftFormula, Formula.usesWitness] using ih

/-- 原理论在 Henkin 签名中的像。成员必须精确来自一条原理论闭句。 -/
def liftTheory (T : Theory σ) : Theory (HSignature σ) :=
  fun sentence =>
    ∃ source : Sentence σ, T source ∧ liftFormula source = sentence

theorem liftTheory_mem {T : Theory σ} {sentence : Sentence σ}
    (hSentence : T sentence) :
    liftTheory T (liftFormula sentence) :=
  ⟨sentence, hSentence, rfl⟩

theorem liftTheory_avoids
    [DecidableEq σ.SortSymbol] {T : Theory σ}
    {sentence : Sentence (HSignature σ)}
    (hSentence : liftTheory T sentence) :
    ∀ sort index, ¬ Formula.usesWitness sort index sentence := by
  rintro sort index
  rcases hSentence with ⟨source, _, rfl⟩
  exact liftFormula_not_usesWitness sort index source

/-! ## 结构还原与语义保持 -/

/-- 忘掉 Henkin 见证常量，得到原签名结构。 -/
def henkinReduct
    (M : Structure.{u, max u v, w, x} (HSignature σ)) :
    Structure.{u, v, w, x} σ where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp := fun function arguments =>
    M.funcInterp (.base function) arguments
  relInterp := M.relInterp

/-- Henkin 环境在原签名还原上的同载体环境。 -/
def henkinReductEnv
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    {bound free : SortContext σ} (env : Env M bound free) :
    Env (henkinReduct M) bound free where
  boundVal := env.boundVal
  freeVal := env.freeVal

@[simp] theorem henkinReductEnv_pushBound
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier sort) :
    henkinReductEnv (env.pushBound value) =
      (henkinReductEnv env).pushBound value :=
  by
    apply Env.ext
    · intro sort entry
      cases entry <;> rfl
    · intro sort entry
      rfl

@[simp] theorem henkinReductEnv_empty
    {M : Structure.{u, max u v, w, x} (HSignature σ)} :
    henkinReductEnv (Env.empty (M := M)) =
      Env.empty (M := henkinReduct M) :=
  by
    apply Env.ext
    · intro sort entry
      cases entry
    · intro sort entry
      cases entry

mutual

@[simp] theorem eval_liftTerm
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    {bound free : SortContext σ} (env : Env M bound free)
    {sort : σ.SortSymbol} (term : Term σ bound free sort) :
    Term.eval env (liftTerm term) =
      Term.eval (henkinReductEnv env) term := by
  exact Term.rec
    (motive_1 := fun _ term =>
      Term.eval env (liftTerm term) =
        Term.eval (henkinReductEnv env) term)
    (motive_2 := fun _ arguments =>
      Arguments.eval env (liftArguments arguments) =
        Arguments.eval (henkinReductEnv env) arguments)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function arguments ih => by
      change M.funcInterp (.base function)
          (Arguments.eval env (liftArguments arguments)) =
        M.funcInterp (.base function)
          (Arguments.eval (henkinReductEnv env) arguments)
      exact congrArg (M.funcInterp (.base function)) ih)
    rfl
    (fun head tail ihHead ihTail => by
      change Values.cons (Term.eval env (liftTerm head))
          (Arguments.eval env (liftArguments tail)) =
        Values.cons (Term.eval (henkinReductEnv env) head)
          (Arguments.eval (henkinReductEnv env) tail)
      rw [ihHead, ihTail]
      rfl)
    term

@[simp] theorem eval_liftArguments
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    {bound free : SortContext σ} (env : Env M bound free)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ bound free sorts) :
    Arguments.eval env (liftArguments arguments) =
      Arguments.eval (henkinReductEnv env) arguments := by
  exact Arguments.rec (σ := σ) (bound := bound) (free := free)
    (motive_1 := fun _ term =>
      Term.eval env (liftTerm term) =
        Term.eval (henkinReductEnv env) term)
    (motive_2 := fun _ arguments =>
      Arguments.eval env (liftArguments arguments) =
        Arguments.eval (henkinReductEnv env) arguments)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun function arguments ih => by
      change M.funcInterp (.base function)
          (Arguments.eval env (liftArguments arguments)) =
        M.funcInterp (.base function)
          (Arguments.eval (henkinReductEnv env) arguments)
      exact congrArg (M.funcInterp (.base function)) ih)
    rfl
    (fun head tail ihHead ihTail => by
      change Values.cons (Term.eval env (liftTerm head))
          (Arguments.eval env (liftArguments tail)) =
        Values.cons (Term.eval (henkinReductEnv env) head)
          (Arguments.eval (henkinReductEnv env) tail)
      rw [ihHead, ihTail]
      rfl)
    arguments

end

@[simp] theorem satisfies_liftFormula
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    {bound free : SortContext σ} (env : Env M bound free)
    (formula : Formula σ bound free) :
    Formula.satisfies env (liftFormula formula) ↔
      Formula.satisfies (henkinReductEnv env) formula := by
  induction formula with
  | falsum => simp [liftFormula, Formula.satisfies]
  | truth => simp [liftFormula, Formula.satisfies]
  | rel relation arguments =>
      change M.relInterp relation
          (Arguments.eval env (liftArguments arguments)) ↔
        M.relInterp relation
          (Arguments.eval (henkinReductEnv env) arguments)
      rw [eval_liftArguments]
  | equal left right =>
      change
        (Term.eval env (liftTerm left) = Term.eval env (liftTerm right)) ↔
          Term.eval (henkinReductEnv env) left =
            Term.eval (henkinReductEnv env) right
      rw [eval_liftTerm, eval_liftTerm]
      rfl
  | neg body ih =>
      simp [liftFormula, Formula.satisfies, ih]
  | conj left right ihLeft ihRight =>
      simp [liftFormula, Formula.satisfies, ihLeft, ihRight]
  | disj left right ihLeft ihRight =>
      simp [liftFormula, Formula.satisfies, ihLeft, ihRight]
  | imp left right ihLeft ihRight =>
      simp [liftFormula, Formula.satisfies, ihLeft, ihRight]
  | iff left right ihLeft ihRight =>
      simp [liftFormula, Formula.satisfies, ihLeft, ihRight]
  | forallE sort body ih =>
      constructor
      · intro hFormula value
        have hBody :=
          (ih (env := env.pushBound value)).mp (hFormula value)
        exact Eq.mp
          (congrArg (fun environment =>
            Formula.satisfies environment body)
            (henkinReductEnv_pushBound env value))
          hBody
      · intro hFormula value
        apply (ih (env := env.pushBound value)).mpr
        exact Eq.mp
          (congrArg (fun environment =>
            Formula.satisfies environment body)
            (henkinReductEnv_pushBound env value).symm)
          (hFormula value)
  | existsE sort body ih =>
      constructor
      · rintro ⟨value, hBody⟩
        have hLifted := (ih (env := env.pushBound value)).mp hBody
        exact ⟨value, Eq.mp
          (congrArg (fun environment =>
            Formula.satisfies environment body)
            (henkinReductEnv_pushBound env value))
          hLifted⟩
      · rintro ⟨value, hBody⟩
        apply Exists.intro value
        apply (ih (env := env.pushBound value)).mpr
        exact Eq.mp
          (congrArg (fun environment =>
            Formula.satisfies environment body)
            (henkinReductEnv_pushBound env value).symm)
          hBody

@[simp] theorem trueIn_liftFormula
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    (sentence : Sentence σ) :
    Formula.TrueIn M (liftFormula sentence) ↔
      Formula.TrueIn (henkinReduct M) sentence := by
  change Formula.satisfies (Env.empty (M := M)) (liftFormula sentence) ↔
    Formula.satisfies (Env.empty (M := henkinReduct M)) sentence
  rw [satisfies_liftFormula, henkinReductEnv_empty]

/-- Henkin 模型满足提升理论时，其原签名还原满足原理论。 -/
theorem models_henkinReduct
    {T : Theory σ}
    {M : Structure.{u, max u v, w, x} (HSignature σ)}
    (hModels : Theory.Models M (liftTheory T)) :
    Theory.Models (henkinReduct M) T := by
  intro sentence hSentence
  exact (trueIn_liftFormula sentence).mp
    (hModels (liftFormula sentence) (liftTheory_mem hSentence))

end HenkinSignature
end FirstOrder
end Logic
end YesMetaZFC
