import WA0Beeper.Arithmetic.TableGraph

/-!
# Definability of the table read from an internal sequence

Look up three powers in a set-coded sequence, then test the operation on
their three names. The operation only needs a defining formula on the
names, so the whole algebra need not be a set in the model.
-/

namespace WA0Beeper.Arithmetic.Model

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename)
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
  (h : SatisfiesZFWA0 m j) (F : Numbers m I) {E : Type*}

/-- Under the three existential binders the new arguments are in slots
0,1,2. Skip the three original indices and the sequence code to reach
the parameters of the operation. -/
private def opSlots {n} : Fin (n+3) → Fin (n+7) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (fun k => k.succ.succ.succ.succ.succ.succ.succ)))

private theorem opSlots_eval {n} (φ : HF.Formula (n+3)) (ρ : Fin n → V)
    (a b c x y z p : V) :
    Holds m (rename opSlots φ) (Fin.cases a (Fin.cases b (Fin.cases c
      (Fin.cases x (Fin.cases y (Fin.cases z (Fin.cases p ρ))))))) ↔
    Holds m φ (Fin.cases a (Fin.cases b (Fin.cases c ρ))) := by
  rw [holds_rename]
  apply Iff.of_eq
  apply congrArg (Holds m φ)
  funext i
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l =>
    Fin.cases rfl (fun _ => rfl) l) k) i

theorem powerGraph (op : E → E → E) (power : N h F → E) (enc : E → V)
    (p : V) (hp : ∀ x : N h F, ∀ y, Entry m p (F.name x) y ↔ y = enc (power x))
    {n} (φ : HF.Formula (n+3)) (ρ : Fin n → V)
    (spec : ∀ a b c : E,
      Holds m φ (Fin.cases (enc a) (Fin.cases (enc b) (Fin.cases (enc c) ρ))) ↔ op a b = c) :
    TableGraph h F (fun x y z => op (power x) (power y) = power z) := by
  let q : HF.Formula (n+4) := ex (ex (ex (andF (entry 6 3 0)
    (andF (entry 6 4 1) (andF (entry 6 5 2) (rename opSlots φ))))))
  refine ⟨n+1,q,Fin.cases p ρ,fun x y z => ?_⟩
  simp only [q,eval_ex,eval_and,eval_entry,opSlots_eval]
  change (∃ c b a, Entry m p (F.name x) a ∧ Entry m p (F.name y) b ∧ Entry m p (F.name z) c ∧
    Holds m φ (Fin.cases a (Fin.cases b (Fin.cases c ρ)))) ↔ _
  simp only [hp x,hp y,hp z]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,e⟩
    exact (spec ..).mp e
  · exact fun e => ⟨_,_,_,rfl,rfl,rfl,(spec ..).mpr e⟩

end WA0Beeper.Arithmetic.Model
