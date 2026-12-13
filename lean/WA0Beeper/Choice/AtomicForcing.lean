import WA0Beeper.Choice.ForcingTruth
import WA0Beeper.Theory.Induction

/-!
# The atomic forcing equations imply the quotient laws

All ground sets serve as raw names. The pair (x,{c}) in a name contributes
x whenever c is a condition in the generic. The empty set serves as an
unconditional tag, distinct from every singleton. This amounts to adjoining
a formal top to the preorder.

We use the ordinary recursive clauses for equality and membership. Their
well-founded use here is *internal*. Reflexivity uses membership induction
on a name. For transitivity of a = b = c it is enough to induct on b alone.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Theory (epsilonInduction)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace Order

/-- At p the name y directly lists x with an active tag. -/
def Active (P : Order m) (p x y : V) :=
  ∃ c, Entry m y x c ∧ (Empty m c ∨ ∃ d, Doubleton m d d c ∧ P.Valid d ∧ P.Below p d)

end Order

namespace Atomic
variable {P : Order m} {A : Atomic}

def Included (A : Atomic) (P : Order m) (p a b : V) :=
  ∀ q, P.Below q p → ∀ x, P.Active q x a → A.Member P q x b

/-- Two recursion equations, with no assumptions about equality laws,
monotonicity or the existence of a generic extension. -/
structure Equations (A : Atomic) (P : Order m) : Prop where
  equal : ∀ {p}, P.Valid p → ∀ a b,
    A.Equal P p a b ↔ A.Included P p a b ∧ A.Included P p b a
  member : ∀ {p}, P.Valid p → ∀ a b, A.Member P p a b ↔
    ∀ q, P.Below q p → ∃ r, P.Below r q ∧ ∃ z, P.Active r z b ∧ A.Equal P r a z

def eqF (A : Atomic) {r} (p x y c d : Fin r) : HF.Formula r :=
  rename (five p x y c d) A.equal

theorem eqF_spec (A : Atomic) {r} (p x y c d : Fin r) (ρ : Fin r → V) :
    Holds m (A.eqF p x y c d) ρ ↔
      Holds m A.equal (five (ρ p) (ρ x) (ρ y) (ρ c) (ρ d)) := by
  rw [eqF,holds_rename,mapFive]

/-- A child of a name is three membership steps below it, through a
Kuratowski pair and its singleton. Induct on the conjunction of the
statement at x, its members and its members' members. -/
theorem nameInductionWith (h : SatisfiesZFWA0 m j) {r} (φ : HF.Formula (r+1)) (ρ : Fin r → V)
    (R : V → Prop) (spec : ∀ x, Holds m φ (Fin.cases x ρ) ↔ R x)
    (step : ∀ x, (∀ y c, Entry m x y c → R y) → R x) : ∀ x, R x := by
  let one : Fin (r+1) → Fin (r+2) := Fin.cases 0 (fun i => i.succ.succ)
  let both : Fin (r+1) → Fin (r+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let combine : HF.Formula (r+1) := andF φ (.all (.imp (.mem 0 1)
    (andF (rename one φ) (.all (.imp (.mem 0 1) (rename both φ))))))
  let all (x : V) := R x ∧ ∀ y, m y x → R y ∧ ∀ z, m z y → R z
  have eval (x : V) : Holds m combine (Fin.cases x ρ) ↔ all x := by
    simp only [combine,eval_and,eval_all,eval_imp,eval_mem,holds_rename]
    apply and_congr (spec x)
    apply forall_congr'
    intro y
    apply imp_congr Iff.rfl
    apply and_congr
    · have e : Fin.cases y (Fin.cases x ρ) ∘ one = Fin.cases y ρ :=
        funext (Fin.cases rfl fun _ => rfl)
      exact (congrArg (Holds m φ) e).to_iff.trans (spec y)
    · apply forall_congr'
      intro z
      have e : Fin.cases z (Fin.cases y (Fin.cases x ρ)) ∘ both = Fin.cases z ρ :=
        funext (Fin.cases rfl fun _ => rfl)
      exact imp_congr Iff.rfl ((congrArg (Holds m φ) e).to_iff.trans (spec z))
  have inductiveStep (x : V) (ih : ∀ y, m y x → all y) : all x := by
    refine ⟨step x ?_,fun y hy => ⟨(ih y hy).1,fun z hz => ((ih y hy).2 z hz).1⟩⟩
    rintro y c ⟨p,⟨s,t,hs,_,hp⟩,hpx⟩
    exact ((ih p hpx).2 s ((hp _).mpr (Or.inl rfl))).2 y ((hs _).mpr (Or.inl rfl))
  exact fun x => (epsilonInduction h combine ρ all eval inductiveStep x).1

theorem nameInduction (h : SatisfiesZFWA0 m j) (φ : HF.Formula 3) (a b : V)
    (R : V → Prop) (spec : ∀ x, Holds m φ (three x a b) ↔ R x)
    (step : ∀ x, (∀ y c, Entry m x y c → R y) → R x) : ∀ x, R x :=
  nameInductionWith h φ (two a b) R spec step

namespace Equations
variable (E : A.Equations P)
include E

theorem symm {p x y} (hp : P.Valid p) (e : A.Equal P p x y) : A.Equal P p y x :=
  (E.equal hp _ _).mpr ((E.equal hp _ _).mp e).symm

theorem eq_mono (x y : V) : Descends P (fun p => A.Equal P p x y) := by
  intro p q hp qp e
  obtain ⟨l,r⟩ := (E.equal hp _ _).mp e
  exact (E.equal qp.1 _ _).mpr ⟨fun _ k => l _ (P.lower hp k qp),fun _ k => r _ (P.lower hp k qp)⟩

theorem mem_mono (x y : V) : Descends P (fun p => A.Member P p x y) :=
  fun hp qp e => (E.member qp.1 _ _).mpr fun _ k => (E.member hp _ _).mp e _ (P.lower hp k qp)

theorem mem_regular (x y : V) : Regular P (fun p => A.Member P p x y) := by
  intro p hp dense
  apply (E.member hp _ _).mpr
  intro q qp
  obtain ⟨r,rq,hr⟩ := dense q qp
  obtain ⟨s,sr,z,hz,eq⟩ := (E.member rq.1 _ _).mp hr r (P.self rq.1)
  exact ⟨s,P.lower qp.1 sr rq,z,hz,eq⟩

omit E in
private theorem active_down {q r x y} (rq : P.Below r q) (hq : P.Active q x y) : P.Active r x y := by
  obtain ⟨c,he,hc|⟨d,hd,hc,qc⟩⟩ := hq
  · exact ⟨c,he,Or.inl hc⟩
  · exact ⟨c,he,Or.inr ⟨d,hd,hc,P.lower hc rq qc⟩⟩

private theorem included_regular {x y p} (hp : P.Valid p)
    (dense : ∀ q, P.Below q p → ∃ r, P.Below r q ∧ A.Included P r x y) :
    A.Included P p x y := by
  intro q qp z hz
  apply E.mem_regular _ _ qp.1
  intro r rq
  obtain ⟨s,sr,hs⟩ := dense r (P.lower hp rq qp)
  exact ⟨s,sr,hs s (P.self sr.1) z (active_down (P.lower qp.1 sr rq) hz)⟩

theorem eq_regular (x y : V) : Regular P (fun p => A.Equal P p x y) := by
  intro p hp dense
  apply (E.equal hp _ _).mpr
  constructor
  · apply E.included_regular hp
    intro q qp
    obtain ⟨r,rq,hr⟩ := dense q qp
    exact ⟨r,rq,((E.equal rq.1 _ _).mp hr).1⟩
  · apply E.included_regular hp
    intro q qp
    obtain ⟨r,rq,hr⟩ := dense q qp
    exact ⟨r,rq,((E.equal rq.1 _ _).mp hr).2⟩

theorem refl (h : SatisfiesZFWA0 m j) :
    ∀ x p, P.Valid p → A.Equal P p x x := by
  let φ : HF.Formula 3 := .all (.imp (.mem 0 2) (A.eqF 0 1 1 2 3))
  apply nameInduction h φ P.carrier P.relation
  · intro x
    simp only [φ,eval_all,eval_imp,eval_mem,eqF_spec]
    rfl
  intro x ih p hp
  have sub : A.Included P p x x := by
    intro q qp y hy
    apply (E.member qp.1 _ _).mpr
    intro r rq
    exact ⟨r,P.self rq.1,y,active_down rq hy,ih y hy.choose hy.choose_spec.1 r rq.1⟩
  exact (E.equal hp _ _).mpr ⟨sub,sub⟩

private def Middle (A : Atomic) (P : Order m) (b : V) :=
  ∀ p, P.Valid p → ∀ a c, A.Equal P p a b → A.Equal P p b c → A.Equal P p a c

/-- For each direct child x of a, choose a child y of b at a stronger
condition and then a child z of c below that. The induction hypothesis
applies with y in the middle. -/
private theorem compose {a b c p} (hp : P.Valid p)
    (ab : A.Equal P p a b) (bc : A.Equal P p b c)
    (ih : ∀ y d, Entry m b y d → Middle A P y) : A.Included P p a c := by
  intro q qp x hx
  apply (E.member qp.1 _ _).mpr
  intro r rq
  have xb := ((E.equal hp _ _).mp ab).1 q qp x hx
  obtain ⟨s,sr,y,hy,xy⟩ := (E.member qp.1 _ _).mp xb r rq
  have sp := P.lower hp (P.lower qp.1 sr rq) qp
  have yc := ((E.equal hp _ _).mp bc).1 s sp y hy
  obtain ⟨t,ts,z,hz,yz⟩ := (E.member sr.1 _ _).mp yc s (P.self sr.1)
  obtain ⟨d,he,_⟩ := hy
  exact ⟨t,P.lower rq.1 ts sr,z,hz,ih y d he t ts.1 x z (E.eq_mono _ _ sr.1 ts xy) yz⟩

private theorem transitive (h : SatisfiesZFWA0 m j) : ∀ b, Middle A P b := by
  let φ : HF.Formula 3 := .all (.imp (.mem 0 2) (.all (.all
    (.imp (A.eqF 2 1 3 4 5) (.imp (A.eqF 2 3 0 4 5) (A.eqF 2 1 0 4 5))))))
  apply nameInduction h φ P.carrier P.relation
  · intro x
    simp only [φ,eval_all,eval_imp,eval_mem,eqF_spec]
    rfl
  intro b ih p hp a c ab bc
  exact (E.equal hp _ _).mpr ⟨E.compose hp ab bc ih,E.compose hp (E.symm hp bc) (E.symm hp ab) ih⟩

private theorem replace_mem (h : SatisfiesZFWA0 m j) {p x x' y y'} (hp : P.Valid p)
    (xx : A.Equal P p x x') (yy : A.Equal P p y y') (xy : A.Member P p x y) :
    A.Member P p x' y' := by
  apply (E.member hp _ _).mpr
  intro q qp
  obtain ⟨r,rq,z,hz,xz⟩ := (E.member hp _ _).mp xy q qp
  have rp := P.lower hp rq qp
  have zy := ((E.equal hp _ _).mp yy).1 r rp z hz
  obtain ⟨s,sr,t,ht,zt⟩ := (E.member rq.1 _ _).mp zy r (P.self rq.1)
  have sp := P.lower hp sr rp
  have xz' := E.eq_mono _ _ rq.1 sr xz
  have xt := E.transitive h z s sr.1 x t xz' zt
  exact ⟨s,P.lower qp.1 sr rq,t,ht,E.transitive h x s sr.1 x' t
    (E.eq_mono _ _ hp sp (E.symm hp xx)) xt⟩

/-- The recursion equations imply all laws required for the truth lemma. -/
theorem laws (h : SatisfiesZFWA0 m j) : A.Laws P where
  equivalence p hp := ⟨fun x => E.refl h x p hp,fun e => E.symm hp e,
    fun e f => E.transitive h _ p hp _ _ e f⟩
  congr _ hp _ _ _ _ e f := ⟨E.replace_mem h hp e f,
    E.replace_mem h hp (E.symm hp e) (E.symm hp f)⟩
  eq_mono := E.eq_mono
  mem_mono := E.mem_mono
  eq_regular := E.eq_regular
  mem_regular := E.mem_regular

end Equations
end Atomic
end WA0Beeper.Choice.SetForcing
