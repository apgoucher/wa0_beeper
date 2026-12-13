import WA0Beeper.Choice.QuotientSets

/-!
# Interpreting early names after forcing at a later stage

A projection from Q to P takes a Q-generic filter to a P-generic filter.
For P-names closed under taking children, equality and membership of their
values are unchanged if we interpret the very same names in Q. The proof
uses internal induction on names, so does not require well-foundedness of
the ground model. Finally, formula induction gives the truth lemma in the
later extension for formulas restricted to an early name.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic CutoffReflection Extension
open SetArithmetic (Holds three)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- P sits inside Q as an initial stage. Restriction to P has an internal
graph. A strengthening of the restriction lifts to a strengthening in Q. -/
structure Projection (P Q : Order m) where
  map : V → V
  graph : V
  image : ∀ {q}, Q.Valid q → ∀ p, Entry m graph q p ↔ p = map q
  valid : ∀ {q}, Q.Valid q → P.Valid (map q)
  mono : ∀ {q r}, Q.Valid q → Q.Below r q → P.Below (map r) (map q)
  lift : ∀ {q p}, Q.Valid q → P.Below p (map q) → ∃ r, Q.Below r q ∧ P.Below (map r) p
  tag : ∀ {d q}, P.Valid d → Q.Valid q → Q.Valid d ∧ (Q.Below q d ↔ P.Below (map q) d)

/-- A set of early-stage names. A tag ignored in P cannot suddenly
become active in Q. -/
structure Early (P Q : Order m) (S : V) : Prop where
  down : ∀ {x y c}, m x S → Entry m x y c → m y S
  tags : ∀ {x y c d}, m x S → Entry m x y c → Doubleton m d d c → Q.Valid d → P.Valid d

namespace Projection
variable {P Q : Order m} (π : Projection P Q) (h : SatisfiesZFWA0 m j) (H : Q.Generic)

/-- A generic filter restricts to a generic filter. For density we meet
the downward closure of the inverse image of a ground dense set. -/
def project : P.Generic where
  holds p := P.Valid p ∧ ∃ q, H.holds q ∧ P.Below (π.map q) p
  valid := fun hp => hp.1
  upward := by
    rintro p r ⟨_,q,hq,qp⟩ hr pr
    exact ⟨hr,q,hq,P.lower hr qp pr⟩
  directed := by
    rintro p r ⟨hp,q,hq,qp⟩ ⟨hr,s,hs,sr⟩
    obtain ⟨t,ht,tq,ts⟩ := H.directed hq hs
    have v := π.valid (H.valid ht)
    exact ⟨π.map t,⟨v,t,ht,P.self v⟩,P.lower hp (π.mono (H.valid hq) tq) qp,
      P.lower hr (π.mono (H.valid hs) ts) sr⟩
  meets := by
    intro d hd
    let ρ : Fin 4 → V := Fin.cases d (three P.carrier π.graph P.relation)
    let φ : HF.Formula 5 := ex (andF (.mem 0 2) (andF (.mem 0 3)
      (ex (andF (entry 5 2 0) (entry 6 0 1)))))
    let D (q : V) := ∃ p, m p d ∧ P.Valid p ∧ ∃ u, Entry m π.graph q u ∧ Entry m P.relation u p
    have spec (q : V) : Holds m φ (Fin.cases q ρ) ↔ D q := by
      simp only [φ,eval_ex,eval_and,eval_entry,eval_mem]
      rfl
    have dense : Q.Dense D := by
      intro q hq
      obtain ⟨p,pq,pd⟩ := hd _ (π.valid hq)
      obtain ⟨r,rq,rp⟩ := π.lift hq pq
      exact ⟨r,rq,p,pd,pq.1,_,(π.image rq.1 _).mpr rfl,rp.2⟩
    obtain ⟨q,hq,p,pd,hp,u,hu,up⟩ := H.meet_formula h φ ρ D spec dense
    obtain rfl := (π.image (H.valid hq) _).mp hu
    exact ⟨p,⟨hp,q,hq,π.valid (H.valid hq),up⟩,pd⟩

theorem project_iff {p} (hp : P.Valid p) : (π.project h H).holds p ↔ H.holds p := by
  constructor
  · rintro ⟨_,q,hq,qp⟩
    obtain ⟨v,k⟩ := π.tag hp (H.valid hq)
    exact H.upward hq v (k.mpr qp)
  · intro u
    exact ⟨hp,p,u,(π.tag hp (H.valid u)).2.mp (Q.self (H.valid u))⟩

variable {S : V} (N : Early P Q S)
include π N

theorem active_iff {x q u} (hx : m x S) (hq : Q.Valid q) :
    Q.Active q u x ↔ P.Active (π.map q) u x := by
  constructor
  · rintro ⟨c,e,k|⟨d,t,v,b⟩⟩
    · exact ⟨c,e,Or.inl k⟩
    · have hd := N.tags hx e t v
      exact ⟨c,e,Or.inr ⟨d,t,hd,(π.tag hd hq).2.mp b⟩⟩
  · rintro ⟨c,e,k|⟨d,t,v,b⟩⟩
    · exact ⟨c,e,Or.inl k⟩
    · exact ⟨c,e,Or.inr ⟨d,t,(π.tag v hq).1,(π.tag v hq).2.mpr b⟩⟩

include h

private theorem member_step {x y q} (hy : m y S) (hq : Q.Valid q)
    (ih : ∀ v c, Entry m y v c → ∀ t, Q.Valid t →
      (atomic.Equal Q t x v ↔ atomic.Equal P (π.map t) x v)) :
    atomic.Member Q q x y ↔ atomic.Member P (π.map q) x y := by
  have EP := atomic_equations h P
  have EQ := atomic_equations h Q
  rw [EQ.member hq,EP.member (π.valid hq)]
  constructor
  · intro f p pq
    obtain ⟨r,rq,rp⟩ := π.lift hq pq
    obtain ⟨s,sr,v,hv,e⟩ := f r rq
    exact ⟨_,P.lower pq.1 (π.mono rq.1 sr) rp,v,(π.active_iff N hy sr.1).mp hv,
      (ih v hv.choose hv.choose_spec.1 s sr.1).mp e⟩
  · intro f r rq
    obtain ⟨p,pr,v,hv,e⟩ := f _ (π.mono hq rq)
    obtain ⟨s,sr,sp⟩ := π.lift rq.1 pr
    exact ⟨s,sr,v,(π.active_iff N hy sr.1).mpr (act_mono sp hv),
      (ih v hv.choose hv.choose_spec.1 s sr.1).mpr (EP.eq_mono _ _ pr.1 sp e)⟩

private theorem included_iff {x y q} (hx : m x S) (hy : m y S) (hq : Q.Valid q)
    (ih : ∀ u c, Entry m x u c → ∀ v d, Entry m y v d → ∀ t, Q.Valid t →
      (atomic.Equal Q t u v ↔ atomic.Equal P (π.map t) u v)) :
    atomic.Included Q q x y ↔ atomic.Included P (π.map q) x y := by
  constructor
  · intro f p pq u hu
    apply (atomic_equations h P).mem_regular _ _ pq.1
    intro s sp
    obtain ⟨t,tq,ts⟩ := π.lift hq (P.lower (π.valid hq) sp pq)
    have ht := (π.active_iff N hx tq.1).mpr (act_mono (P.lower pq.1 ts sp) hu)
    exact ⟨_,ts,(π.member_step h N hy tq.1 (ih u hu.choose hu.choose_spec.1)).mp (f _ tq u ht)⟩
  · intro f r rq u hu
    exact (π.member_step h N hy rq.1 (ih u hu.choose hu.choose_spec.1)).mpr
      (f _ (π.mono hq rq) u ((π.active_iff N hx rq.1).mp hu))

/-- Forcing equality of early names is completely determined by the
projection of the condition. Only one name needs to be inductive. -/
theorem equal_iff : ∀ x, m x S → ∀ y, m y S → ∀ q, Q.Valid q →
    (atomic.Equal Q q x y ↔ atomic.Equal P (π.map q) x y) := by
  let ρ : Fin 6 → V := Fin.cases S (Atomic.five Q.carrier Q.relation P.carrier P.relation π.graph)
  let L : HF.Formula 10 := atomic.eqF 1 3 2 5 6
  let R : HF.Formula 10 := atomic.eqF 0 3 2 7 8
  let φ : HF.Formula 7 := .imp (.mem 0 1) (.all (.imp (.mem 0 2)
    (.all (.imp (.mem 0 4) (.all (.imp (entry 9 1 0) (andF (.imp L R) (.imp R L))))))))
  apply Atomic.nameInductionWith h φ ρ
  · intro x
    simp only [φ,L,R,eval_imp,eval_all,eval_mem,eval_and,eval_entry,Atomic.eqF_spec]
    change (m x S → ∀ y, m y S → ∀ q, Q.Valid q → ∀ p, Entry m π.graph q p →
      (atomic.Equal Q q x y → atomic.Equal P p x y) ∧
      (atomic.Equal P p x y → atomic.Equal Q q x y)) ↔ _
    constructor
    · intro f hx y hy q hq
      exact Iff.intro (f hx y hy q hq _ ((π.image hq _).mpr rfl)).1
        (f hx y hy q hq _ ((π.image hq _).mpr rfl)).2
    · intro f hx y hy q hq p hp
      rw [(π.image hq p).mp hp]
      exact ⟨(f hx y hy q hq).mp,(f hx y hy q hq).mpr⟩
  intro x ih hx y hy q hq
  have EP := atomic_equations h P
  have EQ := atomic_equations h Q
  rw [EQ.equal hq,EP.equal (π.valid hq)]
  apply and_congr
  · exact π.included_iff h N hx hy hq fun u c e v d f => ih u c e (N.down hx e) v (N.down hy f)
  · apply π.included_iff h N hy hx hq
    intro v d f u c e t ht
    have k := ih u c e (N.down hx e) v (N.down hy f) t ht
    exact ⟨fun eq => EP.symm (π.valid ht) (k.mp (EQ.symm ht eq)),
      fun eq => EQ.symm ht (k.mpr (EP.symm (π.valid ht) eq))⟩

theorem member_iff {x y q} (hx : m x S) (hy : m y S) (hq : Q.Valid q) :
    atomic.Member Q q x y ↔ atomic.Member P (π.map q) x y :=
  π.member_step h N hy hq fun _ _ e => π.equal_iff h N _ hx _ (N.down hy e)

theorem obj_eq_iff {x y} (hx : m x S) (hy : m y S) :
    val h H x = val h H y ↔ val h (π.project h H) x = val h (π.project h H) y := by
  apply Iff.trans ((laws h Q).obj_eq H x y)
  apply Iff.trans _ ((laws h P).obj_eq (π.project h H) x y).symm
  constructor
  · rintro ⟨q,hq,e⟩
    have v := π.valid (H.valid hq)
    exact ⟨_,⟨v,q,hq,P.self v⟩,(π.equal_iff h N _ hx _ hy _ (H.valid hq)).mp e⟩
  · rintro ⟨p,⟨hp,q,hq,qp⟩,e⟩
    exact ⟨q,hq,(π.equal_iff h N _ hx _ hy _ (H.valid hq)).mpr
      ((laws h P).eq_mono _ _ hp qp e)⟩

theorem obj_mem_iff {x y} (hx : m x S) (hy : m y S) :
    mem h H (val h H x) (val h H y) ↔
    mem h (π.project h H) (val h (π.project h H) x) (val h (π.project h H) y) := by
  apply Iff.trans ((laws h Q).obj_mem H x y)
  apply Iff.trans _ ((laws h P).obj_mem (π.project h H) x y).symm
  constructor
  · rintro ⟨q,hq,e⟩
    have v := π.valid (H.valid hq)
    exact ⟨_,⟨v,q,hq,P.self v⟩,(π.member_iff h N hx hy (H.valid hq)).mp e⟩
  · rintro ⟨p,⟨hp,q,hq,qp⟩,e⟩
    exact ⟨q,hq,(π.member_iff h N hx hy (H.valid hq)).mpr
      ((laws h P).mem_mono _ _ hp qp e)⟩

omit π N in
private theorem pushed {r} {T : Order m} (G : T.Generic) (x : V) (ρ : Fin r → V) :
    val h G ∘ Fin.cases x ρ = Fin.cases (val h G x) (val h G ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- The quantifiers may range over an entire early name. Every element
on either side has a child of that name as a representative. -/
theorem within_iff {t} (ht : m t S) {r} (φ : HF.Formula r) (ρ : Fin r → V)
    (hρ : ∀ i, m (ρ i) S) :
    Eval Eq (mem h H) (fun x => mem h H x (val h H t)) φ (val h H ∘ ρ) ↔
    Eval Eq (mem h (π.project h H))
      (fun x => mem h (π.project h H) x (val h (π.project h H) t)) φ
      (val h (π.project h H) ∘ ρ) := by
  induction φ with
  | bot => rfl
  | eq i k => exact π.obj_eq_iff h H N (hρ i) (hρ k)
  | mem i k => exact π.obj_mem_iff h H N (hρ i) (hρ k)
  | imp φ ψ ih jh => exact imp_congr (ih ρ hρ) (jh ρ hρ)
  | all φ ih =>
    have step (x : V) (hx : m x S) := ih (Fin.cases x ρ) (Fin.cases hx hρ)
    simp only [pushed] at step
    constructor
    · intro f y hy
      obtain ⟨_,_,u,hu,rfl⟩ := (mem_iff_active h (π.project h H) y t).mp hy
      have a := N.down ht hu.choose_spec.1
      exact (step u a).mp (f _ ((π.obj_mem_iff h H N a ht).mpr hy))
    · intro f y hy
      obtain ⟨_,_,u,hu,rfl⟩ := (mem_iff_active h H y t).mp hy
      have a := N.down ht hu.choose_spec.1
      exact (step u a).mpr (f _ ((π.obj_mem_iff h H N a ht).mp hy))

theorem within_truth {t} (ht : m t S) {r} (φ : HF.Formula r) (ρ : Fin r → V)
    (hρ : ∀ i, m (ρ i) S) :
    Eval Eq (mem h H) (fun x => mem h H x (val h H t)) φ (val h H ∘ ρ) ↔
      ∃ p, (π.project h H).holds p ∧ atomic.Within P t φ ρ p :=
  (π.within_iff h H N ht φ ρ hρ).trans ((laws h P).within_truth (π.project h H) h t φ ρ)

end Projection
end WA0Beeper.Choice.SetForcing
