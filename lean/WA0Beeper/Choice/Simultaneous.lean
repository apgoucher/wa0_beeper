import WA0Beeper.Choice.Reading
import WA0Beeper.Choice.Factor

/-!
# Simultaneous bounds for requirements met by a fixed generic

If the original generic meets each downward closed requirement, the
quotient generic can meet them simultaneously. In the projected model
we ask for each requirement to be either met or ruled out. This makes
the rows dense independently of which generic will be used.
-/

namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName Theory
open SetArithmetic (Holds rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V} [Countable V]
  {P Q : Order m} (π : Projection P Q) (h : SatisfiesZFWA0 m j)

theorem simultaneous (F : Q.Generic) (k : V) (ok : IsOrdinal m k)
    (dc : DC (mem h (π.project h F)) (val h (π.project h F) (check h k)))
    (closed : π.Closed h (π.project h F) k)
    {n} (φ : HF.Formula (n+2)) (ξ : Fin n → V) (D : V → V → Prop)
    (spec : ∀ i r, Holds m φ (Fin.cases i (Fin.cases r ξ)) ↔ D i r)
    (mono : ∀ i q t, Q.Valid q → Q.Below t q → D i q → D i t)
    (meets : ∀ i, m i k → ∃ r, F.holds r ∧ D i r) :
    ∃ q, F.holds q ∧ ∀ i, m i k →
      ∃ r, F.holds r ∧ π.Extends (π.project h F) q r ∧ D i r := by
  let A := π.project h F
  let η : Fin (n+2) → V := Fin.cases Q.carrier (Fin.cases Q.relation ξ)
  let earlier : Fin (n+2) → Fin (n+5) :=
    Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ))
  let here : Fin (n+2) → Fin (n+4) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  let ψ : HF.Formula (n+4) := .imp
    (ex (andF (Certificate.belowF 0 2 3 4) (rename earlier φ))) (rename here φ)
  let B (i q) := (∃ t, Q.Below t q ∧ D i t) → D i q
  have eq (i q) : Holds m ψ (Fin.cases i (Fin.cases q η)) ↔ B i q := by
    have e : Fin.cases i (Fin.cases q η) ∘ here = Fin.cases i (Fin.cases q ξ) :=
      funext (Fin.cases rfl fun a => Fin.cases rfl (fun _ => rfl) a)
    have f (t) : Fin.cases t (Fin.cases i (Fin.cases q η)) ∘ earlier =
        Fin.cases i (Fin.cases t ξ) :=
      funext (Fin.cases rfl fun a => Fin.cases rfl (fun _ => rfl) a)
    simp only [ψ,Certificate.belowF,eval_imp,eval_ex,eval_and,eval_mem,eval_entry,
      holds_rename,e,f,spec]
    rfl
  have dense (i) (_ : m i k) (q) (hq : π.ActiveCond A q) :
      ∃ r, π.ActiveCond A r ∧ π.Extends A r q ∧ B i r := by
    obtain ⟨H,agree,hit⟩ := π.generic_over h A hq.1 hq.2
    let swap : Fin (n+4) → Fin (n+4) := Fin.cases 1 (Fin.cases 0 (fun u => u.succ.succ))
    have read (r) : Holds m (rename swap ψ) (Fin.cases r (Fin.cases i η)) ↔ B i r := by
      rw [holds_rename,show Fin.cases r (Fin.cases i η) ∘ swap = Fin.cases i (Fin.cases r η)
        from funext (Fin.cases rfl fun a => Fin.cases rfl (fun _ => rfl) a)]
      exact eq i r
    obtain ⟨v,hv,decision⟩ := H.meet_formula h _ _ _ read (by
      intro t vt
      by_cases yes : ∃ u, Q.Below u t ∧ D i u
      · obtain ⟨u,ut,du⟩ := yes
        exact ⟨u,ut,fun _ => du⟩
      · exact ⟨t,Q.self vt,fun u => (yes u).elim⟩)
    obtain ⟨r,hr,rq,rv⟩ := H.directed hit hv
    have vr := H.valid hr
    have head := π.active_of_holds h H hr
    exact ⟨r,⟨vr,(agree _ (π.valid vr)).mp
      ((π.project_iff h H (π.valid vr)).mp head.2)⟩,π.extends_of_below A hq rq,
      fun ⟨t,tr,dt⟩ => mono i v r (H.valid hv) rv
        (decision ⟨t,Q.lower (H.valid hv) tr rv,dt⟩)⟩
  obtain ⟨q,hq,all⟩ := π.reading h F k ok dc closed ψ η B eq dense
  refine ⟨q,hq,fun i hi => ?_⟩
  obtain ⟨r,hr,qr,dec⟩ := all i hi
  have rf := π.holds_of_extends h F hq qr hr.1
  obtain ⟨t,ht,dt⟩ := meets i hi
  obtain ⟨v,_,vr,vt⟩ := F.directed rf ht
  exact ⟨r,rf,qr,dec ⟨v,vr,mono i t v (F.valid ht) vt dt⟩⟩

end WA0Beeper.Choice.SetForcing.Projection
