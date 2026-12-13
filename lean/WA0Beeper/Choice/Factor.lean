import WA0Beeper.Choice.Projection

/-!
# Extending a generic through a projection

Work in the quotient consisting of all later conditions whose projections
belong to the given generic. Each ground dense set stays dense there.
The resulting generic projects to a subfilter of the original one, hence
to the whole filter by genericity.
-/

namespace WA0Beeper.Choice.SetForcing.Projection

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds three)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P Q : Order m}

private def compatible {n} (c r p q : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 c.succ) (andF (entry r.succ 0 p.succ) (entry r.succ 0 q.succ)))

private theorem compatible_spec {n} (c r p q : Fin n) (ρ : Fin n → V) :
    Holds m (compatible c r p q) ρ ↔
      ∃ t, m t (ρ c) ∧ Entry m (ρ r) t (ρ p) ∧ Entry m (ρ r) t (ρ q) := by
  simp only [compatible,eval_ex,eval_and,eval_mem,eval_entry]
  rfl

private theorem maximal (h : SatisfiesZFWA0 m j) (G K : P.Generic)
    (sub : ∀ {p}, K.holds p → G.holds p) {p : V} (hp : G.holds p) : K.holds p := by
  let φ : HF.Formula 4 := .imp (compatible 1 2 0 3) (entry 2 0 3)
  let D (q) := (∃ t, P.Valid t ∧ Entry m P.relation t q ∧ Entry m P.relation t p) →
    Entry m P.relation q p
  have spec (q) : Holds m φ (Fin.cases q (three P.carrier P.relation p)) ↔ D q := by
    rw [eval_imp,compatible_spec,eval_entry]
    rfl
  obtain ⟨q,hq,e⟩ := K.meet_formula h φ _ D spec (by
    intro q hq
    by_cases b : ∃ t, P.Valid t ∧ Entry m P.relation t q ∧ Entry m P.relation t p
    · obtain ⟨t,v,x,y⟩ := b
      exact ⟨t,⟨v,x⟩,fun _ => y⟩
    · exact ⟨q,P.self hq,fun t => (b t).elim⟩)
  obtain ⟨t,_,x,y⟩ := G.directed (sub hq) hp
  exact K.upward hq (G.valid hp) ⟨K.valid hq,e ⟨t,x.1,x.2,y.2⟩⟩

/-- Given r in the quotient, the projections of the dense refinements
of r are dense below its projection. Add the incompatible conditions
to obtain a dense class in the ground model. -/
private theorem refine_over (π : Projection P Q) (h : SatisfiesZFWA0 m j) (G : P.Generic)
    {r : V} (hr : Q.Valid r) (head : G.holds (π.map r))
    (d : V) (hd : Q.Dense (fun q => m q d)) :
    ∃ s, Q.Below s r ∧ G.holds (π.map s) ∧ m s d := by
  let ρ : Fin 8 → V := Fin.cases P.carrier (Fin.cases P.relation (Fin.cases (π.map r)
    (Fin.cases Q.carrier (Fin.cases Q.relation (three r d π.graph)))))
  let φ : HF.Formula 9 := .imp (compatible 1 2 0 3)
    (ex (andF (.mem 0 5) (andF (entry 6 0 7) (andF (.mem 0 8) (entry 9 0 1)))))
  let D (p) := (∃ t, P.Valid t ∧ Entry m P.relation t p ∧ Entry m P.relation t (π.map r)) →
    ∃ s, Q.Valid s ∧ Entry m Q.relation s r ∧ m s d ∧ Entry m π.graph s p
  have spec (p) : Holds m φ (Fin.cases p ρ) ↔ D p := by
    simp only [φ,eval_imp,compatible_spec,eval_ex,eval_and,eval_mem,eval_entry]
    rfl
  obtain ⟨p,hp,e⟩ := G.meet_formula h φ ρ D spec (by
    intro p vp
    by_cases b : ∃ t, P.Valid t ∧ Entry m P.relation t p ∧ Entry m P.relation t (π.map r)
    · obtain ⟨t,v,x,y⟩ := b
      obtain ⟨u,ur,ut⟩ := π.lift hr (p := t) ⟨v,y⟩
      obtain ⟨s,su,sd⟩ := hd _ ur.1
      have le := P.lower vp (π.mono ur.1 su) (P.lower vp ut ⟨v,x⟩)
      exact ⟨_,le,fun _ => ⟨s,su.1,(Q.lower hr su ur).2,sd,(π.image su.1 _).mpr rfl⟩⟩
    · exact ⟨p,P.self vp,fun t => (b t).elim⟩)
  obtain ⟨t,_,x,y⟩ := G.directed hp head
  obtain ⟨s,v,sr,sd,img⟩ := e ⟨t,x.1,x.2,y.2⟩
  exact ⟨s,⟨v,sr⟩,(π.image v _).mp img ▸ hp,sd⟩

/-- A condition with projection in the prescribed generic can be included
in a later generic whose restriction is that very generic. -/
theorem generic_over [Countable V] (π : Projection P Q) (h : SatisfiesZFWA0 m j)
    (G : P.Generic) {q : V} (hq : Q.Valid q) (head : G.holds (π.map q)) :
    ∃ H : Q.Generic, (∀ p, P.Valid p → (H.holds p ↔ G.holds p)) ∧ H.holds q := by
  letI : Nonempty V := ⟨q⟩
  obtain ⟨d,onto⟩ := exists_surjective_nat V
  let R : Forcing := {
    Cond := {r // Q.Valid r ∧ G.holds (π.map r)}
    start := ⟨q,hq,head⟩
    le := fun r s => Q.Below r.val s.val
    refl := fun r => Q.self r.property.1
    trans := fun {_ _ t} rs st => Q.lower t.property.1 rs st
    denseSet := fun n s => Q.Dense (fun x => m x (d n)) → m s.val (d n)
    dense := by
      intro n r
      by_cases hd : Q.Dense (fun x => m x (d n))
      · obtain ⟨s,sr,hs,sd⟩ := π.refine_over h G r.property.1 r.property.2 _ hd
        exact ⟨⟨s,sr.1,hs⟩,sr,fun _ => sd⟩
      · exact ⟨r,Q.self r.property.1,fun e => (hd e).elim⟩ }
  obtain ⟨F,start⟩ := R.generic_below R.start
  let H : Q.Generic := {
    holds := fun x => ∃ v : Q.Valid x ∧ G.holds (π.map x), F.holds ⟨x,v⟩
    valid := fun e => e.choose.1
    upward := by
      rintro x y ⟨v,hx⟩ hy le
      exact ⟨⟨hy,G.upward v.2 (π.valid hy) (π.mono hy le)⟩,F.upward hx le⟩
    directed := by
      rintro x y ⟨_,hx⟩ ⟨_,hy⟩
      obtain ⟨r,hr,rx,ry⟩ := F.directed hx hy
      exact ⟨r.val,⟨r.property,hr⟩,rx,ry⟩
    meets := by
      intro u dense
      obtain ⟨n,rfl⟩ := onto u
      obtain ⟨r,hr,meet⟩ := F.meets n
      exact ⟨r.val,⟨r.property,hr⟩,meet dense⟩ }
  have sub : ∀ {p}, (π.project h H).holds p → G.holds p := by
    rintro p ⟨vp,r,⟨v,_⟩,le⟩
    exact G.upward v.2 vp le
  refine ⟨H,fun p vp => ?_,⟨⟨hq,head⟩,start⟩⟩
  rw [← π.project_iff h H vp]
  exact ⟨sub,maximal h G _ sub⟩

end WA0Beeper.Choice.SetForcing.Projection
