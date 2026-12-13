import WA0Beeper.Choice.AtomicConstruction
import WA0Beeper.Choice.CheckNames

/-!
# Elements and sets in the generic quotient

An element of [a] is the value of a name directly listed by a, with a tag
active in the generic. A dense set gives that representative even when the
name originally used to describe the element was different. A second dense
set distinguishes unequal sets by a specific member. These arguments prove
extensionality without assuming external well-foundedness.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic Certificate
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Theory

variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}
  (h : SatisfiesZFWA0 m j) (G : P.Generic)

abbrev laws (h : SatisfiesZFWA0 m j) (P : Order m) := (atomic_equations h P).laws h
abbrev Obj := (laws h P).Obj G
abbrev val := (laws h P).obj G
abbrev mem := (laws h P).mem G

theorem rep (x : Obj h G) : ∃ a, val h G a = x := Quotient.exists_rep x

theorem act_mono {p q x y} (qp : P.Below q p) (hx : P.Active p x y) : P.Active q x y := by
  obtain ⟨c,e,hc|⟨d,hd,hc,pc⟩⟩ := hx
  · exact ⟨c,e,Or.inl hc⟩
  · exact ⟨c,e,Or.inr ⟨d,hd,hc,P.lower hc qp pc⟩⟩

private def denyF {r} (p x y c d : Fin r) : HF.Formula r :=
  atomic.translate (.imp (.mem 0 1) .bot) p c d (two x y)

private theorem deny_spec {r} (p x y c d : Fin r) (ρ : Fin r → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (denyF p x y c d) ρ ↔
      ∀ q, P.Below q (ρ p) → ¬ atomic.Member P q (ρ x) (ρ y) :=
  atomic.translate_spec P _ _ _ _ _ _ hc hd

theorem active_spec {r} (p x y c d : Fin r) (ρ : Fin r → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (activeF p x y c d) ρ ↔ P.Active (ρ p) (ρ x) (ρ y) := by
  simp only [activeF,belowF,eval_ex,eval_and,eval_or,eval_empty,eval_mem,eval_entry,eval_doubleton,
    Fin.cases_zero,Fin.cases_succ,hc,hd]
  rfl

include h in
private theorem decide_mem (x y : V) :
    ∃ p, G.holds p ∧ ((∀ q, P.Below q p → ¬atomic.Member P q x y) ∨
      ∃ u, P.Active p u y ∧ atomic.Equal P p x u) := by
  let ρ : Fin 4 → V := Fin.cases x (three y P.carrier P.relation)
  let φ : HF.Formula 5 := orF (denyF 0 1 2 3 4)
    (ex (andF (activeF 1 0 3 4 5) (atomic.eqF 1 2 0 4 5)))
  apply G.meet_formula h φ ρ
  · intro p
    rw [eval_or,deny_spec (P := P) _ _ _ _ _ _ rfl rfl,eval_ex]
    apply or_congr Iff.rfl
    apply exists_congr
    intro u
    rw [eval_and,active_spec (P := P) _ _ _ _ _ _ rfl rfl,Atomic.eqF_spec]
    rfl
  · intro p hp
    by_cases yes : atomic.Member P p x y
    · obtain ⟨q,qp,k⟩ := ((atomic_equations h P).member hp x y).mp yes p (P.self hp)
      exact ⟨q,qp,Or.inr k⟩
    obtain ⟨q,qp,neg⟩ := (laws h P).stronger_negation (r := 2) (.mem 0 1) (two x y) hp
      (by exact yes)
    exact ⟨q,qp,Or.inl neg⟩

theorem direct {p x y} (hp : G.holds p) (active : P.Active p x y) :
    mem h G (val h G x) (val h G y) := by
  refine ((laws h P).obj_mem G _ _).mpr ⟨p,hp,?_⟩
  apply ((atomic_equations h P).member (G.valid hp) _ _).mpr
  intro q qp
  exact ⟨q,P.self qp.1,x,act_mono qp active,(laws h P).equivalence q qp.1 |>.refl x⟩

theorem mem_iff_active (a : Obj h G) (b : V) :
    mem h G a (val h G b) ↔ ∃ p, G.holds p ∧ ∃ u, P.Active p u b ∧ val h G u = a := by
  obtain ⟨x,rfl⟩ := rep h G a
  constructor
  · intro hx
    obtain ⟨p,hp,k⟩ := ((laws h P).obj_mem G _ _).mp hx
    obtain ⟨q,hq,no|⟨u,hu,e⟩⟩ := decide_mem h G x b
    · obtain ⟨s,_,sp,sq⟩ := G.directed hp hq
      exact (no s sq ((laws h P).mem_mono _ _ (G.valid hp) sp k)).elim
    · exact ⟨q,hq,u,hu,((laws h P).obj_eq G _ _).mpr
        ⟨q,hq,(atomic_equations h P).symm (G.valid hq) e⟩⟩
  · rintro ⟨p,hp,u,hu,e⟩
    rw [← e]
    exact direct h G hp hu

private def Separates (P : Order m) (p a b : V) :=
  ∃ u, P.Active p u a ∧ ∀ q, P.Below q p → ¬atomic.Member P q u b

private def separatesF (a b : Fin 5) : HF.Formula 5 :=
  ex (andF (activeF 1 0 a.succ 4 5) (denyF 1 0 b.succ 4 5))

private theorem separates_spec (a b : Fin 5) (ρ : Fin 5 → V)
    (hc : ρ 3 = P.carrier) (hd : ρ 4 = P.relation) :
    Holds m (separatesF a b) ρ ↔ Separates P (ρ 0) (ρ a) (ρ b) := by
  rw [separatesF,eval_ex]
  apply exists_congr
  intro u
  rw [eval_and,active_spec (P := P) _ _ _ _ _ _ (by exact hc) (by exact hd),
    deny_spec (P := P) _ _ _ _ _ _ (by exact hc) (by exact hd)]
  rfl

include h in
private theorem split_side {p a b} (hp : P.Valid p) (no : ¬atomic.Included P p a b) :
    ∃ q, P.Below q p ∧ Separates P q a b := by
  unfold Atomic.Included at no
  simp only [not_forall,exists_prop] at no
  obtain ⟨r,rp,x,hx,bad⟩ := no
  obtain ⟨q,qr,k⟩ := (laws h P).stronger_negation (r := 2) (.mem 0 1) (two x b) rp.1
    (by exact bad)
  exact ⟨q,P.lower hp qr rp,x,act_mono qr hx,k⟩

include h in
private theorem decide_equal (x y : V) :
    ∃ p, G.holds p ∧ (atomic.Equal P p x y ∨ Separates P p x y ∨ Separates P p y x) := by
  let ρ : Fin 4 → V := Fin.cases x (three y P.carrier P.relation)
  let φ := orF (atomic.eqF 0 1 2 3 4) (orF (separatesF 1 2) (separatesF 2 1))
  apply G.meet_formula h φ ρ
  · intro p
    rw [eval_or,Atomic.eqF_spec,eval_or,separates_spec (P := P) _ _ _ rfl rfl,
      separates_spec (P := P) _ _ _ rfl rfl]
    rfl
  · intro p hp
    by_cases one : atomic.Included P p x y
    · by_cases two : atomic.Included P p y x
      · exact ⟨p,P.self hp,Or.inl (((atomic_equations h P).equal hp _ _).mpr ⟨one,two⟩)⟩
      obtain ⟨q,qp,k⟩ := split_side h hp two
      exact ⟨q,qp,Or.inr (Or.inr k)⟩
    obtain ⟨q,qp,k⟩ := split_side h hp one
    exact ⟨q,qp,Or.inr (Or.inl k)⟩

theorem extensional {a b : Obj h G} (e : ∀ z, mem h G z a ↔ mem h G z b) : a = b := by
  obtain ⟨x,rfl⟩ := rep h G a
  obtain ⟨y,rfl⟩ := rep h G b
  obtain ⟨p,hp,decision⟩ := decide_equal h G x y
  have impossible {u v} (ne : Separates P p u v)
      (sub : ∀ z, mem h G z (val h G u) → mem h G z (val h G v)) : False := by
    obtain ⟨z,hz,no⟩ := ne
    obtain ⟨q,hq,k⟩ := ((laws h P).obj_mem G _ _).mp (sub _ (direct h G hp hz))
    obtain ⟨s,_,sp,sq⟩ := G.directed hp hq
    exact no s sp ((laws h P).mem_mono _ _ (G.valid hq) sq k)
  rcases decision with eq|ne|ne
  · exact ((laws h P).obj_eq G _ _).mpr ⟨p,hp,eq⟩
  · exact (impossible ne (fun z => (e z).mp)).elim
  · exact (impossible ne (fun z => (e z).mpr)).elim

end WA0Beeper.Choice.SetForcing.Extension
