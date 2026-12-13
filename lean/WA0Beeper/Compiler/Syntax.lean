import WA0Beeper.Theory
import WA0Beeper.Foundation.Automation.SyntaxNatCoding
import WA0Beeper.Foundation.Logic.FirstOrder.Completeness.StrongCompleteness

/-!
# Syntax and completeness for the scoped calculus

Free substitution and renaming let the compiler check an open body before
the caller provides its arguments. The extraction of the finite scoped proof
uses completeness for the signature with names for the cutoffs.

Adapted from the YesMetaZFC declarations in the Z2BM4 project.
See Foundation/NOTICE and Foundation/LICENSE.
-/

namespace YesMetaZFC.Logic.FirstOrder

universe u v w x

namespace VariableRenaming

/-- 重命名的复合。 -/
def comp {S : Type u} {source middle target : List S}
    (outer : VariableRenaming middle target)
    (inner : VariableRenaming source middle) :
    VariableRenaming source target :=
  fun entry => outer (inner entry)

/-- 提升保持变量映射复合。 -/
@[simp] theorem lift_comp {S : Type u}
    {source middle target : List S} {introduced : S}
    (outer : VariableRenaming middle target)
    (inner : VariableRenaming source middle) :
    (lift (introduced := introduced) (comp outer inner) :
      VariableRenaming (introduced :: source) (introduced :: target)) =
      (comp (lift outer) (lift inner) :
        VariableRenaming (introduced :: source) (introduced :: target)) := by
  funext sort entry
  cases entry <;> rfl

end VariableRenaming

/-- 按保排序映射改变项的 free 上下文。 -/
def Term.renameFree {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree)
    {sort : σ.SortSymbol} (term : Term σ bound sourceFree sort) :
    Term σ bound targetFree sort :=
  term.rename (Renaming.free ρ)

/-- 按保排序映射改变公式的 free 上下文。 -/
def Formula.renameFree {σ : Signature.{u, v, w}}
    {bound sourceFree targetFree : SortContext σ}
    (ρ : VariableRenaming sourceFree targetFree)
    (formula : Formula σ bound sourceFree) :
    Formula σ bound targetFree :=
  formula.rename (Renaming.free ρ)

namespace VariableSubstitution

/-- free 替换穿过同一个规范新变量。 -/
def liftFree {σ : Signature.{u, v, w}}
    {source bound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (substitution : VariableSubstitution σ source bound targetFree) :
    VariableSubstitution σ (introduced :: source) bound
      (introduced :: targetFree) :=
  fun entry =>
    match entry with
    | .here => .fvar .here
    | .there previous =>
        (substitution previous).weakenFree introduced

/-- 用一个项实例化 free 上下文顶部变量。 -/
def instantiateFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    VariableSubstitution σ (sort :: free) bound free
  | _, .here => replacement
  | _, .there previous => .fvar previous

end VariableSubstitution

/-- 用一个项实例化 free 上下文顶部变量。 -/
def Substitution.instantiateFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort) :
    Substitution σ bound (sort :: free) bound free :=
  .map VariableSubstitution.boundId
    (VariableSubstitution.instantiateFreeTop replacement)

/-- 用同排序项实例化公式 free 上下文顶部变量。 -/
def Formula.instantiateFreeTop {σ : Signature.{u, v, w}}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (replacement : Term σ bound free sort)
    (body : Formula σ bound (sort :: free)) :
    Formula σ bound free :=
  body.substitute (Substitution.instantiateFreeTop replacement)

mutual

/-- 两次非恒等项重命名可合并为一次遍历。 -/
@[simp] theorem Term.renameMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableRenaming middleBound targetBound)
    (outerFree : VariableRenaming middleFree targetFree)
    (innerBound : VariableRenaming sourceBound middleBound)
    (innerFree : VariableRenaming sourceFree middleFree) :
    {sort : σ.SortSymbol} → (term : Term σ sourceBound sourceFree sort) →
      (term.renameMapped innerBound innerFree).renameMapped
          outerBound outerFree =
        term.renameMapped
          (VariableRenaming.comp outerBound innerBound)
          (VariableRenaming.comp outerFree innerFree)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app function arguments => by
      simp [Term.renameMapped, Arguments.renameMapped_comp]

/-- 两次非恒等参数列重命名可合并为一次遍历。 -/
@[simp] theorem Arguments.renameMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableRenaming middleBound targetBound)
    (outerFree : VariableRenaming middleFree targetFree)
    (innerBound : VariableRenaming sourceBound middleBound)
    (innerFree : VariableRenaming sourceFree middleFree) :
    {sorts : List σ.SortSymbol} →
      (arguments : Arguments σ sourceBound sourceFree sorts) →
        (arguments.renameMapped innerBound innerFree).renameMapped
            outerBound outerFree =
          arguments.renameMapped
            (VariableRenaming.comp outerBound innerBound)
            (VariableRenaming.comp outerFree innerFree)
  | _, .nil => rfl
  | _, .cons term rest => by
      simp [Arguments.renameMapped, Term.renameMapped_comp,
        Arguments.renameMapped_comp]

end

/-- 两次非恒等公式重命名可合并为一次遍历。 -/
@[simp] theorem Formula.renameMapped_comp {σ : Signature.{u, v, w}}
    {sourceBound sourceFree middleBound middleFree targetBound targetFree :
      SortContext σ}
    (outerBound : VariableRenaming middleBound targetBound)
    (outerFree : VariableRenaming middleFree targetFree)
    (innerBound : VariableRenaming sourceBound middleBound)
    (innerFree : VariableRenaming sourceFree middleFree) :
    (formula : Formula σ sourceBound sourceFree) →
      (formula.renameMapped innerBound innerFree).renameMapped
          outerBound outerFree =
        formula.renameMapped
          (VariableRenaming.comp outerBound innerBound)
          (VariableRenaming.comp outerFree innerFree)
  | .falsum => rfl
  | .truth => rfl
  | .rel relation arguments => by
      simp [Formula.renameMapped]
  | .equal left right => by
      simp [Formula.renameMapped]
  | .neg body => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .conj left right => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .disj left right => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .imp left right => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .iff left right => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .forallE sort body => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]
  | .existsE sort body => by
      simp [Formula.renameMapped, Formula.renameMapped_comp]

namespace Metatheory.Formula

/-- Bind all the parameters in a comprehension or induction instance. -/
def forall_close {σ : Signature.{u, v, w}}
    {free : SortContext σ} (body : OpenFormula σ free) : Sentence σ :=
  match free, body with
  | List.nil, body => body
  | List.cons sort _, body => forall_close (body.forallFreeTop sort)

end Metatheory.Formula

def Theory.SemanticallyEntails {σ : Signature.{u, v, w}}
    (T : Theory σ) (sentence : Sentence σ) : Prop :=
  ∀ M : Structure.{u, v, w, x} σ, Theory.Models M T → sentence.TrueIn M

namespace Completeness

open HenkinSignature Henkin

/-- If the original sentence has no proof, the reduct of the Henkin
countermodel witnesses failure of the proposed semantic consequence. -/
theorem strong_completeness {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol] {T : Theory σ} (schedule : Schedule σ)
    {s : Sentence σ} (entails : Theory.SemanticallyEntails.{u, v, w, max v w} T s) :
    Derives T [] s := by
  apply Classical.byContradiction
  intro h
  have nd : ¬ Derives (liftTheory T) [] (liftFormula s) :=
    fun d => h (Derives.lowerHenkin d)
  let b : Background (liftTheory T) :=
    ⟨fun f => nd (Derives.falsum_elim f), fun t => liftTheory_avoids t⟩
  let r := Construction.refutation_result b schedule (liftFormula s) nd
  have hn : r.candidate (.neg (liftFormula s)) :=
    Construction.refutation_result_contains_neg b schedule _ nd
  have hn' := (CanonicalModel.truth_lemma r (.neg (liftFormula s))).mpr hn
  exact hn' ((trueIn_liftFormula s).mpr (entails _
    (models_henkinReduct (CanonicalModel.models_background r))))

end Completeness

end YesMetaZFC.Logic.FirstOrder

namespace Item1Comprehension

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

universe u v w

variable {σ : Signature.{u,v,w}} {N S : σ.SortSymbol} {Δ : SortContext σ}

/-- The binary membership symbol for the chosen pair of sorts. -/
structure Membership (σ : Signature.{u,v,w}) (N S : σ.SortSymbol) where
  rel : σ.RelSymbol
  arity : σ.relDomain rel = [N,S]

def Membership.atom (m : Membership σ N S) {B F : SortContext σ}
    (x : Term σ B F N) (s : Term σ B F S) : Formula σ B F :=
  .rel m.rel (m.arity.symm ▸ Arguments.cons x (.cons s .nil))

def bindings (N S : σ.SortSymbol) (Δ : SortContext σ) :
    Substitution σ [] (N :: Δ) [N,S] Δ :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here
    | .there v => .fvar v)

/-- Turn an open predicate into a comprehension instance. -/
def comprehension (m : Membership σ N S) (φ : OpenFormula σ (N :: Δ)) : OpenFormula σ Δ :=
  .existsE S (.forallE N (.iff (m.atom (.bvar .here) (.bvar (.there .here)))
    (φ.substitute (bindings N S Δ))))

end Item1Comprehension
