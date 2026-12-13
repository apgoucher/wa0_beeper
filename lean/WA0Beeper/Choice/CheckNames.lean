import WA0Beeper.Choice.AtomicForcing
import WA0Beeper.Choice.Check
import WA0Beeper.Theory.StructuralRecursion

/-!
# Check names without external recursion on the ground model

Apply the internal recursion theorem to x ↦ {(check(y), ∅) | y ∈ x}.
Membership induction proves that no condition identifies checks of two
different sets. A ground-model dense set supplies a check representative
for each member of a checked set. Both results apply to externally
ill-founded models.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Theory
variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace CheckName

variable (h : SatisfiesZFWA0 m j)
include h

private theorem ext {x y : V} (e : ∀ z, m z x ↔ m z y) : x = y :=
  (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
    x trivial y trivial (fun z _ => e z)

private theorem ordered_unique {x y t t' : V} (e : Ordered m x y t) (f : Ordered m x y t') : t = t' := by
  obtain ⟨s,r,hs,hr,ht⟩ := e
  obtain ⟨s',r',hs',hr',ht'⟩ := f
  have se := ext h (fun z => (hs z).trans (hs' z).symm)
  have re := ext h (fun z => (hr z).trans (hr' z).symm)
  subst s' r'
  exact ext h (fun z => (ht z).trans (ht' z).symm)

private def operation (h : SatisfiesZFWA0 m j) : RangeOperation m where
  rel t x := ∃ c, Empty m c ∧ Ordered m x c t
  formula := ex (andF (empty 0) (ordered 2 0 1))
  spec := by intro t x; simp only [eval_ex,eval_and,eval_empty,eval_ordered]; rfl
  total x := by
    let O := omegaOfZF h
    obtain ⟨p,hp⟩ := Theory.Sets.orderedPair h x O.zero
    obtain ⟨s,hs⟩ := Omega.doubleton h p p
    refine ⟨s,fun t => (hs t).trans ?_⟩
    constructor
    · intro e
      rw [e.elim id id]
      exact ⟨_,O.empty,hp⟩
    · rintro ⟨c,hc,ot⟩
      have e := ext h (fun z => iff_of_false (hc z) (O.empty z))
      rw [e] at ot
      exact Or.inl (ordered_unique h ot hp)

def value (h : SatisfiesZFWA0 m j) := structuralRecursion h (operation h)
def check (h : SatisfiesZFWA0 m j) := (value h).fn

/-- The check operation is definable in the pure language. -/
def formula (h : SatisfiesZFWA0 m j) {n : ℕ} (x y : Fin n) : HF.Formula n :=
  rename (two x y) (value h).formula

theorem formula_spec {n} (x y : Fin n) (ρ : Fin n → V) :
    Holds m (formula h x y) ρ ↔ ρ y = check h (ρ x) := by
  rw [formula,holds_rename]
  have e : ρ ∘ two x y = two (ρ x) (ρ y) := funext (Fin.cases rfl fun _ => rfl)
  rw [e]
  exact (value h).spec _ _

theorem shift (x : V) : j (check h x) = check h (j x) :=
  (formula_spec h 0 1 (j ∘ two x (check h x))).mp
    ((h.elementary _ _).mp ((formula_spec h 0 1 (two x (check h x))).mpr rfl))

theorem active (P : Order m) (p u x : V) :
    P.Active p u (check h x) ↔ ∃ y, m y x ∧ u = check h y := by
  constructor
  · rintro ⟨c,⟨t,ht,hm⟩,_⟩
    obtain ⟨y,hy,d,_,he⟩ := ((value h).mem x t).mp hm
    exact ⟨y,hy,(Omega.ordered_injective ht he).1⟩
  · rintro ⟨y,hy,rfl⟩
    let O := omegaOfZF h
    obtain ⟨p,hp⟩ := Theory.Sets.orderedPair h (check h y) O.zero
    exact ⟨O.zero,⟨p,hp,((value h).mem _ _).mpr ⟨y,hy,O.zero,O.empty,hp⟩⟩,Or.inl O.empty⟩

end CheckName

namespace Atomic.Equations
open CheckName
variable {P : Order m} {A : Atomic} (E : A.Equations P) (h : SatisfiesZFWA0 m j)

include E h

/-- A condition forcing membership in a checked set can be strengthened
to force equality to a particular checked member. -/
theorem witness {p τ x} (hp : P.Valid p) (hx : A.Member P p τ (check h x)) :
    ∃ q, P.Below q p ∧ ∃ y, m y x ∧ A.Equal P q τ (check h y) := by
  obtain ⟨q,qp,u,hu,e⟩ := (E.member hp _ _).mp hx p (P.self hp)
  obtain ⟨y,hy,rfl⟩ := (active h P q u x).mp hu
  exact ⟨q,qp,y,hy,e⟩

/-- The denotations of distinct ground sets never coincide. -/
theorem distinct : ∀ x y p, P.Valid p → A.Equal P p (check h x) (check h y) → x = y := by
  let φ : HF.Formula 3 := .all (.all (.imp (.mem 0 3)
    (.all (.imp (formula h 3 0) (.all (.imp (formula h 3 0)
      (.imp (A.eqF 2 1 0 5 6) (.eq 4 3))))))))
  apply epsilonInduction h φ (two P.carrier P.relation)
  · intro x
    simp only [φ,eval_all,eval_imp,eval_mem,formula_spec,eqF_spec,eval_eq]
    change (∀ y p, P.Valid p → ∀ u, u = check h x → ∀ v, v = check h y →
      A.Equal P p u v → x = y) ↔ _
    simp
  intro x ih y p hp he
  obtain ⟨xy,yx⟩ := (E.equal hp _ _).mp he
  apply CheckName.ext h
  intro z
  constructor
  · intro hz
    have hy := xy p (P.self hp) (check h z) ((active h _ _ _ _).mpr ⟨z,hz,rfl⟩)
    obtain ⟨q,qp,u,hu,eq⟩ := E.witness h hp hy
    exact (ih z hz u q qp.1 eq).symm ▸ hu
  · intro hz
    have hx := yx p (P.self hp) (check h z) ((active h _ _ _ _).mpr ⟨z,hz,rfl⟩)
    obtain ⟨q,qp,u,hu,eq⟩ := E.witness h hp hx
    exact ih u hu z q qp.1 (E.symm qp.1 eq) ▸ hu

variable (G : P.Generic)

/-- Decide membership by supplying a particular witness when the
decision is positive. The decision set belongs to the ground model. -/
private theorem decideMember (τ x : V) :
    ∃ p, G.holds p ∧ ((∀ q, P.Below q p → ¬ A.Member P q τ (check h x)) ∨
      ∃ y, m y x ∧ A.Equal P p τ (check h y)) := by
  -- The slots are [p, carrier, relation, τ, x, check(x)].
  let φ : HF.Formula 6 := orF (A.translate (.imp (.mem 0 1) .bot) 0 1 2 (two 3 5))
    (ex (andF (.mem 0 5) (ex (andF (formula h 1 0) (A.eqF 2 5 0 3 4)))))
  let η : Fin 5 → V := five P.carrier P.relation τ x (check h x)
  apply G.meet_formula h φ η
  · intro p
    rw [eval_or,A.translate_spec P _ _ _ _ _ _ rfl rfl]
    apply or_congr
    · rfl
    · simp only [eval_ex,eval_and,eval_mem,formula_spec,eqF_spec]
      change (∃ y, m y x ∧ ∃ v, v = check h y ∧ A.Equal P p τ v) ↔ _
      simp
  · intro p hp
    by_cases yes : A.Member P p τ (check h x)
    · obtain ⟨q,qp,hy⟩ := E.witness h hp yes
      exact ⟨q,qp,Or.inr hy⟩
    obtain ⟨q,qp,neg⟩ := (E.laws h).stronger_negation (r := 2) (.mem 0 1)
      (two τ (check h x)) hp (by exact yes)
    exact ⟨q,qp,Or.inl neg⟩

/-- A checked set acquires no new elements in the extension. -/
theorem members (x : V) (z : (E.laws h).Obj G) :
    (E.laws h).mem G z ((E.laws h).obj G (check h x)) ↔
      ∃ y, m y x ∧ (E.laws h).obj G (check h y) = z := by
  induction z using Quotient.inductionOn with
  | _ τ =>
    change (∃ p, G.holds p ∧ A.Member P p τ (check h x)) ↔ _
    constructor
    · rintro ⟨p,hp,hx⟩
      obtain ⟨q,hq,no|⟨y,hy,eq⟩⟩ := E.decideMember h G τ x
      · obtain ⟨r,_,rp,rq⟩ := G.directed hp hq
        exact (no r rq (E.mem_mono _ _ (G.valid hp) rp hx)).elim
      · exact ⟨y,hy,((E.laws h).obj_eq G _ _).mpr ⟨q,hq,E.symm (G.valid hq) eq⟩⟩
    · rintro ⟨y,hy,e⟩
      obtain ⟨p,hp,eq⟩ := ((E.laws h).obj_eq G (check h y) τ).mp e
      refine ⟨p,hp,(E.member (G.valid hp) _ _).mpr ?_⟩
      intro q qp
      exact ⟨q,P.self qp.1,check h y,(active h P _ _ _).mpr ⟨y,hy,rfl⟩,
        E.eq_mono _ _ (G.valid hp) qp (E.symm (G.valid hp) eq)⟩

/-- An actual check embedding for the arithmetic preservation argument.
The whole ground universe can be used as the small part here. -/
def checkMap (E : A.Equations P) (h : SatisfiesZFWA0 m j) (G : P.Generic) :
    Check m ((E.laws h).mem G) where
  small _ := True
  down := fun _ _ => trivial
  send x := (E.laws h).obj G (check h x)
  inj := by
    intro x y _ _ eq
    obtain ⟨p,hp,e⟩ := ((E.laws h).obj_eq G _ _).mp eq
    exact E.distinct h x y p (G.valid hp) e
  members := fun {x} _ => E.members h G x

end Atomic.Equations
end WA0Beeper.Choice.SetForcing
