import WA0Beeper.Arithmetic.Beta
import WA0Beeper.Arithmetic.Definable

/-! Internal induction for the two invariants of the β construction. -/
namespace WA0Beeper.Arithmetic.Model.Beta
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}
open SetArithmetic (Holds rename holds_rename three)
open VonNeumannArithmetic (ex andF eval_ex eval_and eval_all eval_imp eval_eq eval_mem symbols)

open Definable

theorem scale (n B : N h F) : Scale n B := by
  let ρ : Fin 1 → V := fun _ => F.name B
  let env (x : N h F) := Fin.cases (motive := fun _ => V) (F.name x) ρ
  have x : Val env id := .slot 0 fun _ => rfl
  have b : Val env (fun _ => B) := .slot 1 fun _ => rfl
  have p : Pred m env (fun k => Scale k B) := by
    unfold Scale
    apply Pred.some
    apply Pred.and (b.up.lt .head)
    apply Pred.all
    apply Pred.imp (Val.head.lt x.up.up)
    apply Pred.some
    exact Val.head.up.up.eq ((Val.head.up.add .one).mul .head)
  obtain ⟨p,hp⟩ := p
  exact induct h F p ρ (fun k => Scale k B) hp (scale_zero B) (scale_step B) n

variable {r : N h F → N h F → Prop} {n b : N h F}

private theorem code_def {k : Nat} (p : HF.Formula (k+2)) (ρ : Fin k → V)
    (spec : ∀ i z : N h F, Holds m p (Fin.cases (F.name i) (Fin.cases (F.name z) ρ)) ↔ r i z) :
    Pred m (fun x : N h F => Fin.cases (F.name x)
      (Fin.cases (F.name n) (Fin.cases (F.name b) ρ))) (Code r n b) := by
  let env (x : N h F) : Fin (k+3) → V := Fin.cases (F.name x)
    (Fin.cases (F.name n) (Fin.cases (F.name b) ρ))
  have ix : Val env id := .slot 0 fun _ => rfl
  have bn : Val env (fun _ => n) := .slot 1 fun _ => rfl
  have bb : Val env (fun _ => b) := .slot 2 fun _ => rfl
  change Pred m env (fun x => Code r n b x)
  unfold Code
  apply Pred.imp (bn.lt ix).neg
  apply Pred.some
  apply Pred.some
  apply Pred.and
  · apply Pred.all
    apply Pred.imp (Val.head.lt ix.up.up.up)
    apply Pred.some
    exact Val.head.up.up.eq ((((Val.head.up.add .one).mul bb.up.up.up.up).add .one).mul .head)
  apply Pred.and
  · apply Pred.all
    apply Pred.imp (Val.head.lt ix.up.up.up).neg
    apply Pred.imp (Val.head.lt bn.up.up.up)
    unfold UnitAt
    apply Pred.some
    apply Pred.some
    exact (Val.head.up.up.up.mul Val.head.up).eq
      (Val.one.add ((((Val.head.up.up.add .one).mul bb.up.up.up.up.up).add .one).mul .head))
  apply Pred.all
  apply Pred.all
  apply Pred.imp (Val.head.up.lt ix.up.up.up.up)
  apply Pred.imp
  · let tail : Fin k → Fin (k+7) := fun i => i.succ.succ.succ.succ.succ.succ.succ
    refine ⟨rename (Fin.cases 1 (Fin.cases 0 tail)) p,fun a => ?_⟩
    rw [holds_rename]
    refine Iff.trans ?_ (spec a.2.1 a.1)
    apply iff_of_eq
    congr 1
    funext i
    exact Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) i
  · apply Pred.some
    exact Val.head.up.up.up.up.eq
      (Val.head.up.add ((((Val.head.up.up.add .one).mul bb.up.up.up.up.up).add .one).mul .head))

theorem encode (size B : N h F) {k : Nat} (p : HF.Formula (k+2)) (ρ : Fin k → V)
    (spec : ∀ i z : N h F, Holds m p (Fin.cases (F.name i) (Fin.cases (F.name z) ρ)) ↔ r i z)
    (single : ∀ i y z, r i y → r i z → y = z) :
    ∃ a b, B < b ∧ ∀ i y, i < size → r i y → ∃ q, a = y + modulus b i * q := by
  obtain ⟨b,hb,div⟩ := scale size B
  obtain ⟨q,hq⟩ := code_def (n := size) (b := b) p ρ spec
  have hi := induct h F q (Fin.cases (F.name size) (Fin.cases (F.name b) ρ))
    (Code r size b) hq code_zero (code_step (lt_of_le_of_lt zero_le hb) div single)
  obtain ⟨a,_,_,_,out⟩ := hi size (lt_irrefl _)
  exact ⟨a,b,hb,out⟩

end WA0Beeper.Arithmetic.Model.Beta
