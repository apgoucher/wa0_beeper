import WA0Beeper.Choice.QuotientOrder

/-!
# Genericity for the quotient

The original Q-generic meets every dense subset of the quotient in
the projected extension. For each such set we use a ground requirement
saying that an old condition already forces a specified quotient
condition to belong to the set. Density is needed only below conditions
in the actual Q-generic.
-/

namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName
open SetArithmetic (Holds two rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} (π : Projection P Q) (h : SatisfiesZFWA0 m j) (F : Q.Generic)

theorem active_of_holds {q : V} (hq : F.holds q) : π.ActiveCond (π.project h F) q :=
  ⟨F.valid hq,π.valid (F.valid hq),q,hq,P.self (π.valid (F.valid hq))⟩

theorem holds_of_extends {q r : V} (hq : F.holds q)
    (qr : π.Extends (π.project h F) q r) (vr : Q.Valid r) : F.holds r := by
  obtain ⟨u,hu,extend⟩ := qr
  have uf := (π.project_iff h F ((π.project h F).valid hu)).mp hu
  obtain ⟨t,ht,tq,tu⟩ := F.directed hq uf
  exact F.upward ht vr (extend t tq tu)

include h in
/-- A generic meets a definable class if each condition in the generic
has an extension in the class. -/
theorem meet_local {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (D : V → Prop)
    (spec : ∀ t, Holds m φ (Fin.cases t ρ) ↔ D t)
    (localDense : ∀ q, F.holds q → ∃ t, Q.Below t q ∧ D t) :
    ∃ t, F.holds t ∧ D t := by
  obtain ⟨b,hb⟩ := h.separation φ ρ Q.carrier
  have cut (t) : m t b ↔ Q.Valid t ∧ D t := (hb t).trans (and_congr Iff.rfl (spec t))
  let ψ : HF.Formula 3 := .imp (ex (andF (.mem 0 2) (entry 3 0 1))) (.mem 0 1)
  let decides (q) := (∃ t, m t b ∧ Entry m Q.relation t q) → m q b
  have eval (q) : Holds m ψ (Fin.cases q (two b Q.relation)) ↔ decides q := by
    simp only [ψ,eval_imp,eval_ex,eval_and,eval_mem,eval_entry]
    rfl
  obtain ⟨q,hq,k⟩ := F.meet_formula h ψ _ decides eval (by
    intro q vq
    by_cases ex : ∃ t, m t b ∧ Entry m Q.relation t q
    · obtain ⟨t,ht,tq⟩ := ex
      exact ⟨t,⟨((cut _).mp ht).1,tq⟩,fun _ => ht⟩
    · exact ⟨q,Q.self vq,fun e => (ex e).elim⟩)
  obtain ⟨t,tq,dt⟩ := localDense q hq
  exact ⟨q,hq,((cut _).mp (k ⟨t,(cut _).mpr ⟨tq.1,dt⟩,tq.2⟩)).2⟩

/-- The Q-generic meets a dense set of quotient conditions even when
that set first appears in the projected extension. -/
theorem quotient_generic (S : Obj h (π.project h F))
    (dense : ∀ q, π.ActiveCond (π.project h F) q →
      ∃ r, π.ActiveCond (π.project h F) r ∧ π.Extends (π.project h F) r q ∧
        mem h (π.project h F) (val h (π.project h F) (check h r)) S) :
    ∃ r, F.holds r ∧ mem h (π.project h F) (val h (π.project h F) (check h r)) S := by
  let G := π.project h F
  obtain ⟨s,rfl⟩ := rep h G S
  -- Innermost slots [check(r), u, r, t, Q.carrier, P.carrier, Q.relation, P.relation, s].
  let η := Atomic.five Q.carrier P.carrier Q.relation P.relation s
  let φ : HF.Formula 6 := ex (ex (ex (andF (.mem 2 4) (andF (.mem 1 5)
    (andF (entry 6 3 2) (andF (entry 6 3 1) (andF (formula h 2 0)
      (rename (Atomic.five 1 0 8 5 7) atomic.member))))))))
  let D (t) := ∃ r u, Q.Valid r ∧ P.Valid u ∧ Entry m Q.relation t r ∧
    Entry m Q.relation t u ∧ atomic.Member P u (check h r) s
  have spec (t) : Holds m φ (Fin.cases t η) ↔ D t := by
    simp only [φ,eval_ex,eval_and,eval_mem,eval_entry,formula_spec,holds_rename,Atomic.mapFive]
    apply exists_congr
    intro r
    apply exists_congr
    intro u
    change (∃ v, Q.Valid r ∧ P.Valid u ∧ Entry m Q.relation t r ∧
      Entry m Q.relation t u ∧ v = check h r ∧ atomic.Member P u v s) ↔ _
    exact ⟨fun ⟨_,a,b,c,d,e,k⟩ => ⟨a,b,c,d,e ▸ k⟩,
      fun ⟨a,b,c,d,k⟩ => ⟨_,a,b,c,d,rfl,k⟩⟩
  have localDense (q) (hq : F.holds q) : ∃ t, Q.Below t q ∧ D t := by
    obtain ⟨r,⟨vr,head⟩,⟨w,hw,extend⟩,inside⟩ := dense q (π.active_of_holds h F hq)
    obtain ⟨u,hu,k⟩ := ((laws h P).obj_mem G _ _).mp inside
    obtain ⟨v,hv,vw,vu⟩ := G.directed hw hu
    obtain ⟨a,_,av,ar⟩ := G.directed hv head
    obtain ⟨t,tr,ta⟩ := π.lift vr ar
    have tv := P.lower (G.valid hv) ta av
    have tw := (π.tag (G.valid hw) tr.1).2.mpr (P.lower (G.valid hw) tv vw)
    have tu := (π.tag (G.valid hu) tr.1).2.mpr (P.lower (G.valid hu) tv vu)
    exact ⟨t,extend t tr tw,r,u,vr,G.valid hu,tr.2,tu.2,k⟩
  obtain ⟨t,ht,r,u,vr,vu,tr,tu,k⟩ := meet_local h F φ η D spec localDense
  have hu := (π.project_iff h F vu).mpr
    (F.upward ht (π.tag vu (F.valid ht)).1 ⟨F.valid ht,tu⟩)
  exact ⟨r,F.upward ht vr ⟨F.valid ht,tr⟩,((laws h P).obj_mem G _ _).mpr ⟨u,hu,k⟩⟩

end WA0Beeper.Choice.SetForcing.Projection
