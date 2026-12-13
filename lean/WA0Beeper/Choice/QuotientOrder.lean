import WA0Beeper.Choice.Projection
import WA0Beeper.Choice.QuotientSchemas

/-!
# The quotient order in a generic extension

A condition of Q survives if its projection belongs to the P-generic
filter. The order allows a witness from this filter. All common
strengthenings of the condition and the witness must extend the target.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two rename holds_rename)
open WA0Beeper.Theory Extension CheckName

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} (π : Projection P Q) (G : P.Generic)

def ActiveCond (q : V) : Prop := Q.Valid q ∧ G.holds (π.map q)

def Extends (_π : Projection P Q) (G : P.Generic) (q r : V) : Prop :=
  ∃ u, G.holds u ∧ ∀ t, Q.Below t q → Q.Below t u → Q.Below t r

theorem extends_refl (q : V) : π.Extends G q q := by
  obtain ⟨u,hu⟩ := G.nonempty
  exact ⟨u,hu,fun _ tq _ => tq⟩

theorem extends_of_below {q r : V} (hr : π.ActiveCond G r) (qr : Q.Below q r) :
    π.Extends G q r :=
  ⟨_,hr.2,fun _ tq _ => Q.lower hr.1 tq qr⟩

theorem extends_trans {q r s : V} (qr : π.Extends G q r) (rs : π.Extends G r s) :
    π.Extends G q s := by
  obtain ⟨u,hu,a⟩ := qr
  obtain ⟨v,hv,b⟩ := rs
  obtain ⟨w,hw,wu,wv⟩ := G.directed hu hv
  refine ⟨w,hw,?_⟩
  intro t tq tw
  have le := (π.tag (G.valid hw) tw.1).2.mp tw
  have step := fun {x} (hx : G.holds x) (wx : P.Below w x) =>
    (π.tag (G.valid hx) tw.1).2.mpr (P.lower (G.valid hx) le wx)
  exact b t (a t tq (step hu wu)) (step hv wv)

variable (h : SatisfiesZFWA0 m j)

/-- List checked ground objects, with a tag u exactly when a pure
ground formula holds of u and the object. -/
private theorem checked_subset (a : V) {n} (φ : HF.Formula (n+2)) (ξ : Fin n → V)
    (T : V → V → Prop) (spec : ∀ u w, Holds m φ (Fin.cases u (Fin.cases w ξ)) ↔ T u w) :
    ∃ A, ∀ y, mem h G y A ↔ ∃ u, G.holds u ∧ ∃ w, m w a ∧ T u w ∧ y = val h G (check h w) := by
  obtain ⟨c,hc⟩ := h.collection (n := 0) (formula h 1 0) a Fin.elim0
    (fun w _ => ⟨check h w,(formula_spec h _ _ _).mpr rfl⟩)
  obtain ⟨b,bound⟩ := bounds h P c
  -- Under the existential the slots are [w,u,x,a,parameters].
  let slots : Fin (n+2) → Fin (n+4) :=
    Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ.succ))
  let p : HF.Formula (n+3) := ex (andF (.mem 0 3) (andF (formula h 0 2) (rename slots φ)))
  obtain ⟨name,_,read⟩ := realize h G bound p (Fin.cases a ξ)
    (fun u x => ∃ w, m w a ∧ x = check h w ∧ T u w) (by
      intro u x
      simp only [p,eval_ex,eval_and,eval_mem,formula_spec,holds_rename]
      apply exists_congr
      intro w
      have e : Fin.cases w (Fin.cases u (Fin.cases x (Fin.cases a ξ))) ∘ slots =
          Fin.cases u (Fin.cases w ξ) := funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
      rw [e,spec]
      rfl)
  refine ⟨val h G name,fun y => (read y).trans ?_⟩
  constructor
  · rintro ⟨u,hu,x,_,⟨w,hw,rfl,t⟩,rfl⟩
    exact ⟨u,hu,w,hw,t,rfl⟩
  · rintro ⟨u,hu,w,hw,t,rfl⟩
    obtain ⟨x,hx,e⟩ := hc w hw
    have eq : x = check h w := (formula_spec h _ _ _).mp e
    exact ⟨u,hu,x,hx,⟨w,hw,eq,t⟩,congrArg _ eq⟩

private theorem carrier :
    ∃ U, ∀ y, mem h G y U ↔ ∃ q, π.ActiveCond G q ∧ y = val h G (check h q) := by
  obtain ⟨U,hu⟩ := checked_subset G h Q.carrier (n := 1) (entry 2 1 0) (fun _ => π.graph)
    (fun u q => Entry m π.graph q u) (by intro u q; rw [eval_entry]; rfl)
  refine ⟨U,fun y => (hu y).trans ?_⟩
  constructor
  · rintro ⟨u,gu,q,hq,e,eq⟩
    obtain rfl := (π.image hq u).mp e
    exact ⟨q,⟨hq,gu⟩,eq⟩
  · rintro ⟨q,⟨hq,gq⟩,eq⟩
    exact ⟨_,gq,q,hq,(π.image hq _).mpr rfl,eq⟩

/-- Both endpoints of every pair in the relation belong to the quotient
carrier. Separation performs this restriction inside the extension. -/
theorem quotient_graph :
    ∃ U R : Obj h G,
      (∀ y, mem h G y U ↔ ∃ q, π.ActiveCond G q ∧ y = val h G (check h q)) ∧
      ∀ q r, Entry (mem h G) R (val h G (check h q)) (val h G (check h r)) ↔
        π.ActiveCond G q ∧ π.ActiveCond G r ∧ π.Extends G q r := by
  obtain ⟨U,hu⟩ := π.carrier G h
  obtain ⟨d,tr,low,_,_⟩ := Certificate.hull h Q.carrier Q.carrier Q.carrier
  obtain ⟨b,_,_,pairs⟩ := Certificate.doublePower h d tr
  -- The comparison test has slots [t,r,q,u,w,carrier,relation].
  let test : HF.Formula 7 :=
    .imp (Certificate.belowF 0 2 5 6)
      (.imp (Certificate.belowF 0 3 5 6) (Certificate.belowF 0 1 5 6))
  let φ : HF.Formula 4 := ex (ex (andF (ordered 1 0 3) (.all test)))
  let T (u w) := ∃ q r, Ordered m q r w ∧ ∀ t, Q.Below t q → Q.Below t u → Q.Below t r
  obtain ⟨A,ha⟩ := checked_subset G h b φ (two Q.carrier Q.relation) T (by
    intro u w
    simp only [φ,test,Certificate.belowF,eval_ex,eval_and,eval_ordered,eval_all,eval_imp,
      eval_mem,eval_entry]
    rfl)
  let ψ : HF.Formula 2 := ex (ex (andF (ordered 1 0 2) (andF (.mem 1 3) (.mem 0 3))))
  obtain ⟨R,hr⟩ := separation h G ψ (fun _ => U) A
  have read (z) : mem h G z R ↔ mem h G z A ∧
      ∃ x y, Ordered (mem h G) x y z ∧ mem h G x U ∧ mem h G y U := by
    apply (hr _).trans
    apply and_congr Iff.rfl
    simp only [ψ,eval_ex,eval_and,eval_ordered,eval_mem]
    rfl
  let C := (atomic_equations h P).checkMap h G
  have pair {q r w : V} (o : Ordered m q r w) :
      Ordered (mem h G) (C.send q) (C.send r) (C.send w) := by
    obtain ⟨s,t,hs,ht,hw⟩ := o
    exact ⟨_,_,C.doubleton trivial hs,C.doubleton trivial ht,C.doubleton trivial hw⟩
  have active (q) : mem h G (C.send q) U ↔ π.ActiveCond G q := by
    refine (hu _).trans ?_
    constructor
    · rintro ⟨p,hp,e⟩
      exact (C.inj (x := p) (y := q) trivial trivial e.symm) ▸ hp
    · exact fun hq => ⟨q,hq,rfl⟩
  refine ⟨U,R,hu,?_⟩
  intro q r
  constructor
  · rintro ⟨t,ot,mt⟩
    obtain ⟨at',x,y,o,hx,hy⟩ := (read t).mp mt
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o ot
    obtain ⟨u,gu,w,_,⟨p,s,ow,lt⟩,rfl⟩ := (ha t).mp at'
    obtain ⟨ep,es⟩ := Omega.ordered_injective (pair ow) ot
    obtain rfl := C.inj (x := p) (y := q) trivial trivial ep
    obtain rfl := C.inj (x := s) (y := r) trivial trivial es
    exact ⟨(active _).mp hx,(active _).mp hy,u,gu,lt⟩
  · rintro ⟨hq,hr,u,gu,lt⟩
    obtain ⟨w,o,hw⟩ := pairs q r (tr _ low _ hq.1) (tr _ low _ hr.1)
    exact ⟨C.send w,pair o,(read _).mpr ⟨(ha _).mpr ⟨u,gu,w,hw,⟨q,r,o,lt⟩,rfl⟩,
      _,_,pair o,(active _).mpr hq,(active _).mpr hr⟩⟩

theorem quotient_order :
    ∃ U R : Obj h G,
      (∀ y, mem h G y U ↔ ∃ q, π.ActiveCond G q ∧ y = val h G (check h q)) ∧
      ∀ q r, π.ActiveCond G q → π.ActiveCond G r →
        (Entry (mem h G) R (val h G (check h q)) (val h G (check h r)) ↔ π.Extends G q r) := by
  obtain ⟨U,R,hu,hr⟩ := π.quotient_graph G h
  exact ⟨U,R,hu,fun q r hq hr' => (hr q r).trans
    ⟨fun e => e.2.2,fun e => ⟨hq,hr',e⟩⟩⟩

end WA0Beeper.Choice.SetForcing.Projection
