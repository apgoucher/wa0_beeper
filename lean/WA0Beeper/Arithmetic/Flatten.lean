import WA0Beeper.Arithmetic.TableGraph
import WA0Beeper.Arithmetic.Definable

/-!
# From a binary operation table to a single sequence

For a table of side s, position (x,y) is read at s*x+y. The graph of the
flattened sequence is definable with one more parameter, the side length.
-/

namespace WA0Beeper.Arithmetic.Model
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)
open Definable (Val Pred)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

def flatten (s : N h F) (r : N h F → N h F → N h F → Prop) (i z : N h F) :=
  ∃ x y : N h F, x < s ∧ y < s ∧ z < s ∧ i = s*x+y ∧ r x y z

variable (s : N h F) {r : N h F → N h F → N h F → Prop}

theorem flatten_definable (graph : TableGraph h F r) :
    ∃ n, ∃ p : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ i z : N h F,
      SetArithmetic.Holds m p (Fin.cases (F.name i) (Fin.cases (F.name z) ρ)) ↔
        flatten s r i z := by
  obtain ⟨n,p,ρ,hp⟩ := graph
  let params := Fin.cases (motive := fun _ => V) (F.name s) ρ
  let env (a : N h F × N h F) := Fin.cases (motive := fun _ => V) (F.name a.1)
    (Fin.cases (motive := fun _ => V) (F.name a.2) params)
  let σ : (N h F × N h F × N h F × N h F) → Fin (n+5) → V :=
    Definable.push (Definable.push env)
  have rel : Pred m σ (fun a => r a.2.1 a.1 a.2.2.2) := by
    let slots : Fin (n+3) → Fin (n+5) :=
      Fin.cases 1 (Fin.cases 0 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ)))
    refine ⟨SetArithmetic.rename slots p,fun a => ?_⟩
    rw [SetArithmetic.holds_rename]
    refine Iff.trans ?_ (hp a.2.1 a.1 a.2.2.2)
    apply iff_of_eq
    apply congrArg (SetArithmetic.Holds m p)
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i) i
  have sy : Val σ (fun a => a.1) := .slot 0 fun _ => rfl
  have sx : Val σ (fun a => a.2.1) := .slot 1 fun _ => rfl
  have si : Val σ (fun a => a.2.2.1) := .slot 2 fun _ => rfl
  have sz : Val σ (fun a => a.2.2.2) := .slot 3 fun _ => rfl
  have ss : Val σ (fun _ => s) := .slot 4 fun _ => rfl
  have defn : Pred m env (fun a => flatten s r a.1 a.2) := by
    unfold flatten
    apply Pred.some
    apply Pred.some
    exact (sx.lt ss).and ((sy.lt ss).and ((sz.lt ss).and ((si.eq ((ss.mul sx).add sy)).and rel)))
  obtain ⟨q,hq⟩ := defn
  exact ⟨n+1,q,params,fun i z => hq (i,z)⟩

private theorem row_lt {x y x' y' : N h F} (lt : x < x') (hy : y < s) :
    s*x + y < s*x' + y' := by
  calc
    s*x + y < s*x + s := add_lt_add_right hy _
    _ = s * succ x := (mul_succ s x).symm
    _ ≤ s*x' := mul_le_mul_of_nonneg_left ((succ_le ..).mpr lt) zero_le
    _ ≤ s*x' + y' := le_self_add

theorem flatten_unique (unique : ∀ x : N h F, x < s → ∀ y : N h F, y < s →
    ∃! z : N h F, z < s ∧ r x y z) :
    ∀ i y z, flatten s r i y → flatten s r i z → y = z := by
  rintro i y z ⟨u,v,hu,hv,hy,rfl,ey⟩ ⟨a,b,_,hb,hz,eq,ez⟩
  rcases lt_trichotomy u a with lt | rfl | gt
  · exact (ne_of_lt (row_lt s lt hv) eq).elim
  · have e := add_left_cancel eq
    subst b
    exact (unique _ hu _ hv).unique ⟨hy,ey⟩ ⟨hz,ez⟩
  · exact (ne_of_lt (row_lt s gt hb) eq.symm).elim

end WA0Beeper.Arithmetic.Model
