import WA0Beeper.Choice.InternalForcing
import WA0Beeper.Choice.Relativize

/-!
# The generic quotient and the forcing truth lemma

Construct the extension by quotienting the raw names by the equality
forced by some condition in the generic. Atomic forcing must satisfy
the equality laws, monotonicity and closure under density. For compound
formulas all three ingredients used for truth (monotonicity, density
closure and the dense decisions) follow by proof. In particular, the
argument never recurses externally on the membership relation of a
possibly ill-founded ground model.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic CutoffReflection
open SetArithmetic (Holds)
variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}

def Descends (P : Order m) (D : V → Prop) : Prop :=
  ∀ {p q}, P.Valid p → P.Below q p → D p → D q

def Regular (P : Order m) (D : V → Prop) : Prop :=
  ∀ {p}, P.Valid p → (∀ q, P.Below q p → ∃ r, P.Below r q ∧ D r) → D p

namespace Atomic

/-- Precisely the laws at atomic formulas. The density clauses apply
below one fixed condition in the ground preorder. -/
structure Laws (A : Atomic) (P : Order m) : Prop where
  equivalence : ∀ p, P.Valid p → Equivalence (A.Equal P p)
  congr : ∀ p, P.Valid p → ∀ {x x' y y'}, A.Equal P p x x' → A.Equal P p y y' →
    (A.Member P p x y ↔ A.Member P p x' y')
  eq_mono : ∀ x y, Descends P (fun p => A.Equal P p x y)
  mem_mono : ∀ x y, Descends P (fun p => A.Member P p x y)
  eq_regular : ∀ x y, Regular P (fun p => A.Equal P p x y)
  mem_regular : ∀ x y, Regular P (fun p => A.Member P p x y)

namespace Laws
variable {A : Atomic} (L : A.Laws P)
include L

theorem descend {r} (φ : HF.Formula r) (ρ : Fin r → V) : Descends P (A.Forces P φ ρ) := by
  induction φ with
  | bot => exact fun _ _ h => h
  | eq => exact L.eq_mono _ _
  | mem => exact L.mem_mono _ _
  | imp φ ψ _ _ => exact fun hp qp h s sq => h s (P.lower hp sq qp)
  | all φ ih => exact fun hp qp h x => ih (Fin.cases x ρ) hp qp (h x)

theorem regular {r} (φ : HF.Formula r) (ρ : Fin r → V) : Regular P (A.Forces P φ ρ) := by
  induction φ with
  | bot =>
    intro p hp dense
    obtain ⟨_,_,no⟩ := dense p (P.self hp)
    exact no
  | eq => exact L.eq_regular _ _
  | mem => exact L.mem_regular _ _
  | imp φ ψ _ ih =>
    intro p hp dense q qp hq
    apply ih ρ qp.1
    intro r rq
    obtain ⟨s,sr,hs⟩ := dense r (P.lower hp rq qp)
    exact ⟨s,sr,hs s (P.self sr.1) (L.descend φ ρ qp.1 (P.lower qp.1 sr rq) hq)⟩
  | all φ ih =>
    intro p hp dense x
    apply ih (Fin.cases x ρ) hp
    intro q qp
    obtain ⟨r,rq,hr⟩ := dense q qp
    exact ⟨r,rq,hr x⟩

/-- If p does not force φ, some extension forces its negation. -/
theorem stronger_negation {r} (φ : HF.Formula r) (ρ : Fin r → V) {p} (hp : P.Valid p)
    (no : ¬A.Forces P φ ρ p) : ∃ q, P.Below q p ∧ A.Forces P (.imp φ .bot) ρ q := by
  by_contra bad
  apply no
  apply L.regular φ ρ hp
  intro q qp
  by_contra none
  exact bad ⟨q,qp,fun r rq h => none ⟨r,rq,h⟩⟩

variable (h : SatisfiesZFWA0 m j) (G : P.Generic)

include h

/-- Forcing one side of a sentence or its negation is a ground-model
dense requirement, by Separation applied to the translation. -/
theorem decide {r} (φ : HF.Formula r) (ρ : Fin r → V) :
    ∃ q, G.holds q ∧ (A.Forces P φ ρ q ∨ A.Forces P (.imp φ .bot) ρ q) := by
  apply G.meet_formula h
    (orF (A.translate φ 0 1 2 slots) (A.translate (.imp φ .bot) 0 1 2 slots)) (args P ρ)
  · intro p
    rw [eval_or,A.ground_spec,A.ground_spec]
  · intro p hp
    by_cases yes : A.Forces P φ ρ p
    · exact ⟨p,P.self hp,Or.inl yes⟩
    obtain ⟨q,qp,hq⟩ := L.stronger_negation φ ρ hp yes
    exact ⟨q,qp,Or.inr hq⟩

/-- For a universal formula we can demand an actual name witnessing a
negative decision. This is stronger than deciding its truth value. -/
theorem decide_all {r} (φ : HF.Formula (r+1)) (ρ : Fin r → V) :
    ∃ q, G.holds q ∧ (A.Forces P (.all φ) ρ q ∨
      ∃ x, A.Forces P (.imp φ .bot) (Fin.cases x ρ) q) := by
  let vs : Fin (r+1) → Fin (r+4) := Fin.cases 0 (Fin.succ ∘ slots)
  apply G.meet_formula h
    (orF (A.translate (.all φ) 0 1 2 slots) (ex (A.translate (.imp φ .bot) 1 2 3 vs))) (args P ρ)
  · intro p
    rw [eval_or,A.ground_spec,eval_ex]
    apply or_congr Iff.rfl
    apply exists_congr
    intro x
    rw [A.translate_spec P _ _ _ _ _ _ rfl rfl]
    have e : Fin.cases x (Fin.cases p (args P ρ)) ∘ vs = Fin.cases x ρ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl
  · intro p hp
    by_cases yes : ∀ x, A.Forces P φ (Fin.cases x ρ) p
    · exact ⟨p,P.self hp,Or.inl yes⟩
    obtain ⟨x,hx⟩ := not_forall.mp yes
    obtain ⟨q,qp,hq⟩ := L.stronger_negation φ _ hp hx
    exact ⟨q,qp,Or.inr ⟨x,hq⟩⟩

end Laws

namespace Laws
variable {A : Atomic} (L : A.Laws P) (G : P.Generic)

/-- Equality in the generic quotient. -/
def setoid : Setoid V where
  r x y := ∃ p, G.holds p ∧ A.Equal P p x y
  iseqv := by
    constructor
    · intro x
      obtain ⟨p,hp⟩ := G.nonempty
      exact ⟨p,hp,(L.equivalence _ (G.valid hp)).refl x⟩
    · rintro x y ⟨p,hp,e⟩
      exact ⟨p,hp,(L.equivalence _ (G.valid hp)).symm e⟩
    · rintro x y z ⟨p,hp,e⟩ ⟨q,hq,f⟩
      obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
      exact ⟨r,hr,(L.equivalence _ (G.valid hr)).trans
        (L.eq_mono _ _ (G.valid hp) rp e) (L.eq_mono _ _ (G.valid hq) rq f)⟩

abbrev Obj := Quotient (L.setoid G)
def obj (x : V) : L.Obj G := Quotient.mk _ x

theorem obj_eq (x y : V) : L.obj G x = L.obj G y ↔ ∃ p, G.holds p ∧ A.Equal P p x y :=
  ⟨Quotient.exact,Quotient.sound (s := L.setoid G)⟩

private theorem subst_mem {x x' y y' : V} (ex : (L.setoid G).r x x') (ey : (L.setoid G).r y y')
    (h : ∃ p, G.holds p ∧ A.Member P p x y) :
    ∃ p, G.holds p ∧ A.Member P p x' y' := by
  obtain ⟨p,hp,e⟩ := ex
  obtain ⟨q,hq,f⟩ := ey
  obtain ⟨s,hs,u⟩ := h
  obtain ⟨t,ht,tp,tq⟩ := G.directed hp hq
  obtain ⟨r,hr,rt,rs⟩ := G.directed ht hs
  exact ⟨r,hr,(L.congr _ (G.valid hr)
    (L.eq_mono _ _ (G.valid hp) (P.lower (G.valid hp) rt tp) e)
    (L.eq_mono _ _ (G.valid hq) (P.lower (G.valid hq) rt tq) f)).mp
    (L.mem_mono _ _ (G.valid hs) rs u)⟩

def mem : L.Obj G → L.Obj G → Prop :=
  Quotient.lift₂ (fun x y => ∃ p, G.holds p ∧ A.Member P p x y) (by
    intro x y x' y' ex ey
    exact propext ⟨L.subst_mem G ex ey,
      L.subst_mem G ((L.setoid G).iseqv.symm ex) ((L.setoid G).iseqv.symm ey)⟩)

theorem obj_mem (x y : V) : L.mem G (L.obj G x) (L.obj G y) ↔
    ∃ p, G.holds p ∧ A.Member P p x y := Iff.rfl

include L in
private theorem cannot_both {r} {φ : HF.Formula r} {ρ : Fin r → V} {p q}
    (hp : G.holds p) (hq : G.holds q) (yes : A.Forces P φ ρ p)
    (no : A.Forces P (.imp φ .bot) ρ q) : False := by
  obtain ⟨t,_,tp,tq⟩ := G.directed hp hq
  exact no t tq (L.descend _ _ (G.valid hp) tp yes)

private theorem pushed {r} (x : V) (ρ : Fin r → V) :
    L.obj G ∘ Fin.cases x ρ = Fin.cases (L.obj G x) (L.obj G ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

variable (h : SatisfiesZFWA0 m j)
include h

/-- Truth for every standard formula in the generic quotient. -/
theorem truth {r} (φ : HF.Formula r) (ρ : Fin r → V) :
    Holds (L.mem G) φ (L.obj G ∘ ρ) ↔ ∃ p, G.holds p ∧ A.Forces P φ ρ p := by
  induction φ with
  | bot =>
    exact ⟨False.elim, fun ⟨_,_,h⟩ => h⟩
  | eq i k => exact L.obj_eq G (ρ i) (ρ k)
  | mem i k => exact L.obj_mem G (ρ i) (ρ k)
  | imp φ ψ ih jh =>
    rw [eval_imp,ih,jh]
    constructor
    · intro yes
      obtain ⟨p,hp,force|deny⟩ := L.decide h G φ ρ
      · obtain ⟨q,hq,hψ⟩ := yes ⟨p,hp,force⟩
        exact ⟨q,hq,fun _ rq _ => L.descend ψ ρ (G.valid hq) rq hψ⟩
      · exact ⟨p,hp,fun r rp hr => False.elim (deny r rp hr)⟩
    · rintro ⟨p,hp,himp⟩ ⟨q,hq,hφ⟩
      obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
      exact ⟨r,hr,himp r rp (L.descend φ ρ (G.valid hq) rq hφ)⟩
  | all φ ih =>
    rw [eval_all]
    have step (x : V) := ih (Fin.cases x ρ)
    simp only [pushed] at step
    constructor
    · intro all
      obtain ⟨p,hp,force|⟨x,deny⟩⟩ := L.decide_all h G φ ρ
      · exact ⟨p,hp,force⟩
      · obtain ⟨q,hq,yes⟩ := (step x).mp (all (L.obj G x))
        exact False.elim (L.cannot_both G hq hp yes deny)
    · rintro ⟨p,hp,force⟩ x
      induction x using Quotient.inductionOn with
      | _ y => exact (step y).mpr ⟨p,hp,force y⟩

end Laws

/-- Force a formula relative to the set named by t, with the given
parameter names. For a rank name this is the relation needed for
`RankForcing.truth` before identifying the rank in a later extension. -/
def Within (A : Atomic) (P : Order m) (t : V) {r} (φ : HF.Formula r) (ρ : Fin r → V) (p : V) :=
  A.Forces P (Relativize.rel φ 0 Fin.succ) (Fin.cases t ρ) p

theorem Laws.within_truth {A : Atomic} (L : A.Laws P) (G : P.Generic) (h : SatisfiesZFWA0 m j)
    (t : V) {r} (φ : HF.Formula r) (ρ : Fin r → V) :
    Eval Eq (L.mem G) (fun x => L.mem G x (L.obj G t)) φ (L.obj G ∘ ρ) ↔
      ∃ p, G.holds p ∧ A.Within P t φ ρ p := by
  have step := L.truth G h (Relativize.rel φ 0 Fin.succ) (Fin.cases t ρ)
  rw [L.pushed] at step
  apply Iff.trans _ step
  exact (Relativize.rel_spec (D := fun _ => True) (mem := L.mem G)
    φ 0 Fin.succ (Fin.cases (L.obj G t) (L.obj G ∘ ρ)) (fun _ _ => trivial)).symm

theorem within_transfer (A : Atomic) (P Q : Order m) (h : SatisfiesZFWA0 m j)
    (hc : j P.carrier = Q.carrier) (hd : j P.relation = Q.relation)
    (t : V) {r} (φ : HF.Formula r) (ρ : Fin r → V) (p : V) :
    A.Within P t φ ρ p ↔ A.Within Q (j t) φ (j ∘ ρ) (j p) := by
  have e : j ∘ Fin.cases t ρ = Fin.cases (j t) (j ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  unfold Within
  rw [A.transfer P h Q hc hd,e]

end Atomic
end WA0Beeper.Choice.SetForcing
