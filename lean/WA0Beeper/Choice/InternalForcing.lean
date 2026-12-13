import WA0Beeper.Choice.Lift
import WA0Beeper.Theory.VonNeumannArithmetic
import Mathlib.Data.Countable.Basic

/-!
# Set forcing over a countable model

A forcing order consists of two elements of the ground model, the set of
conditions and a relation coded by Kuratowski pairs. Enumerating the
ground model enumerates every dense subset. This gives a concrete instance
of the orders used by the overlapping lifts in `Choice.Lift`.

Every ground object can serve as a name. In the usual recursion giving its
interpretation, entries other than pairs with a condition are ignored.
We take the two defining formulas for atomic forcing as inputs. The
translation of every other formula, including transfer under j, is proved
here. All quantification over names takes place inside the model.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds three rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- A set-coded preorder. Stronger conditions are smaller. -/
structure Order (m : V → V → Prop) where
  carrier : V
  relation : V
  nonempty : ∃ p, m p carrier
  refl : ∀ p, m p carrier → Entry m relation p p
  trans : ∀ {p q r}, m p carrier → m q carrier → m r carrier →
    Entry m relation p q → Entry m relation q r → Entry m relation p r

namespace Order
variable (P : Order m)

def Valid (p : V) := m p P.carrier
def Below (q p : V) := P.Valid q ∧ Entry m P.relation q p

theorem self {p : V} (hp : P.Valid p) : P.Below p p := ⟨hp,P.refl _ hp⟩

theorem lower {p q r : V} (hp : P.Valid p) (rq : P.Below r q) (qp : P.Below q p) :
    P.Below r p := ⟨rq.1,P.trans rq.1 qp.1 hp rq.2 qp.2⟩

def Dense (D : V → Prop) := ∀ p, P.Valid p → ∃ q, P.Below q p ∧ D q

/-- Only the sets represented by ground-model elements have to be met. -/
structure Generic where
  holds : V → Prop
  valid : ∀ {p}, holds p → P.Valid p
  upward : ∀ {p q}, holds p → P.Valid q → P.Below p q → holds q
  directed : ∀ {p q}, holds p → holds q → ∃ r, holds r ∧ P.Below r p ∧ P.Below r q
  meets : ∀ d, P.Dense (fun q => m q d) → ∃ q, holds q ∧ m q d

theorem Generic.nonempty {P : Order m} (G : P.Generic) : ∃ p, G.holds p :=
  (G.meets P.carrier (fun p hp => ⟨p,P.self hp,hp⟩)).imp fun _ h => h.1

/-- Separation lets a generic meet every dense class defined by a
standard pure formula with parameters. -/
theorem Generic.meet_formula {P : Order m} (G : P.Generic) (h : SatisfiesZFWA0 m j)
    {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (D : V → Prop)
    (spec : ∀ p, Holds m φ (Fin.cases p ρ) ↔ D p) (dense : P.Dense D) :
    ∃ q, G.holds q ∧ D q := by
  obtain ⟨d,hd⟩ := h.separation φ ρ P.carrier
  have H (p : V) : m p d ↔ P.Valid p ∧ D p := (hd p).trans (and_congr Iff.rfl (spec p))
  obtain ⟨q,hq,hqd⟩ := G.meets d (by
    intro p hp
    obtain ⟨q,hqp,hq⟩ := dense p hp
    exact ⟨q,hqp,(H _).mpr ⟨hqp.1,hq⟩⟩)
  exact ⟨q,hq,((H _).mp hqd).2⟩

section Countable
variable [Countable V]

private noncomputable def enumeration : ℕ → V :=
  letI : Nonempty V := ⟨P.carrier⟩
  (exists_surjective_nat V).choose

private theorem onto : Function.Surjective P.enumeration :=
  letI : Nonempty V := ⟨P.carrier⟩
  (exists_surjective_nat V).choose_spec

/-- Non-dense sets in the enumeration impose no requirement. -/
noncomputable def forcing : Forcing where
  Cond := {p // P.Valid p}
  start := ⟨_,P.nonempty.choose_spec⟩
  le q p := P.Below q.val p.val
  refl p := P.self p.property
  trans := fun {r q p} rq qp => P.lower p.property rq qp
  denseSet n p := P.Dense (fun q => m q (P.enumeration n)) → m p.val (P.enumeration n)
  dense := by
    intro n p
    by_cases h : P.Dense (fun q => m q (P.enumeration n))
    · obtain ⟨q,hqp,hq⟩ := h p.val p.property
      exact ⟨⟨q,hqp.1⟩,hqp,fun _ => hq⟩
    · exact ⟨p,P.self p.property,fun a => False.elim (h a)⟩

def generic (G : P.forcing.Generic) : P.Generic where
  holds p := ∃ hp : P.Valid p, G.holds ⟨p,hp⟩
  valid := fun h => h.choose
  upward := fun ⟨_,h⟩ hq le => ⟨hq,G.upward h le⟩
  directed := by
    rintro p q ⟨hp,a⟩ ⟨hq,b⟩
    obtain ⟨r,hr,rp,rq⟩ := G.directed a b
    exact ⟨r.val,⟨r.property,hr⟩,rp,rq⟩
  meets := by
    intro d hd
    obtain ⟨n,rfl⟩ := P.onto d
    obtain ⟨q,hq,hit⟩ := G.meets n
    exact ⟨q.val,⟨q.property,hq⟩,hit hd⟩

theorem generic_iff (G : P.forcing.Generic) (p : {p // P.Valid p}) :
    (P.generic G).holds p.val ↔ G.holds p :=
  ⟨fun ⟨_,hp⟩ => hp, fun hp => ⟨p.property,hp⟩⟩

def asFilter (G : P.Generic) : P.forcing.Generic where
  holds p := G.holds p.val
  upward := fun {_ q} hp => G.upward hp q.property
  directed := by
    intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    exact ⟨⟨r,G.valid hr⟩,hr,rp,rq⟩
  meets := by
    intro n
    by_cases hd : P.Dense (fun x => m x (P.enumeration n))
    · obtain ⟨p,hp,hit⟩ := G.meets _ hd
      exact ⟨⟨p,G.valid hp⟩,hp,fun _ => hit⟩
    · obtain ⟨p,hp⟩ := G.nonempty
      exact ⟨⟨p,G.valid hp⟩,hp,fun e => (hd e).elim⟩

theorem generic_below {p : V} (hp : P.Valid p) : ∃ G : P.Generic, G.holds p := by
  obtain ⟨G,hG⟩ := P.forcing.generic_below ⟨p,hp⟩
  exact ⟨P.generic G,hp,hG⟩

end Countable
end Order

/-- Pure formulas in the slots [condition, left name, right name,
carrier, order relation]. -/
structure Atomic where
  equal : HF.Formula 5
  member : HF.Formula 5

namespace Atomic
variable (A : Atomic)

def five {X : Type} (a b c d e : X) : Fin 5 → X :=
  Fin.cases a (Fin.cases b (three c d e))

theorem mapFive {X Y : Type} (f : X → Y) (a b c d e : X) :
    f ∘ five a b c d e = five (f a) (f b) (f c) (f d) (f e) :=
  funext (Fin.cases rfl fun i => Fin.cases rfl (fun k =>
    Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) k) i)

variable (P : Order m)

def Equal (p x y : V) := Holds m A.equal (five p x y P.carrier P.relation)
def Member (p x y : V) := Holds m A.member (five p x y P.carrier P.relation)

/-- Standard forcing clauses. In particular, implication tests every
stronger condition, not just the current condition. -/
def Forces : {r : ℕ} → HF.Formula r → (Fin r → V) → V → Prop
  | _, .bot, _, _ => False
  | _, .eq i k, ρ, p => A.Equal P p (ρ i) (ρ k)
  | _, .mem i k, ρ, p => A.Member P p (ρ i) (ρ k)
  | _, .imp φ ψ, ρ, p => ∀ q, P.Below q p → Forces φ ρ q → Forces ψ ρ q
  | _, .all φ, ρ, p => ∀ x, Forces φ (Fin.cases x ρ) p

/-- Translate forcing into the pure language of the ground model. -/
def translate {r} : HF.Formula r → {n : ℕ} → Fin n → Fin n → Fin n →
    (Fin r → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _ => .bot
  | .eq i k, _, p, c, d, σ => rename (five p (σ i) (σ k) c d) A.equal
  | .mem i k, _, p, c, d, σ => rename (five p (σ i) (σ k) c d) A.member
  | .imp φ ψ, _, p, c, d, σ => .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (translate φ 0 c.succ d.succ (Fin.succ ∘ σ))
        (translate ψ 0 c.succ d.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, σ => .all (translate φ p.succ c.succ d.succ (Fin.cases 0 (Fin.succ ∘ σ)))

theorem translate_spec {r n} (φ : HF.Formula r) (p c d : Fin n) (σ : Fin r → Fin n) (η : Fin n → V)
    (hc : η c = P.carrier) (hd : η d = P.relation) :
    Holds m (A.translate φ p c d σ) η ↔ A.Forces P φ (η ∘ σ) (η p) := by
  induction φ generalizing n with
  | bot => rfl
  | eq | mem =>
    rw [translate,holds_rename,mapFive,hc,hd]
    rfl
  | imp φ ψ ih jh =>
    rw [translate,eval_all,Forces]
    apply forall_congr'
    intro q
    rw [eval_imp,eval_imp,eval_imp,eval_mem,eval_entry,
      ih 0 c.succ d.succ _ (Fin.cases q η) (by exact hc) (by exact hd),
      jh 0 c.succ d.succ _ (Fin.cases q η) (by exact hc) (by exact hd)]
    simp only [Fin.cases_zero,Fin.cases_succ,hc,hd,Order.Below,Order.Valid]
    exact and_imp.symm
  | all φ ih =>
    rw [translate,eval_all,Forces]
    apply forall_congr'
    intro x
    rw [ih p.succ c.succ d.succ _ (Fin.cases x η) (by exact hc) (by exact hd)]
    have e : Fin.cases x η ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases x (η ∘ σ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl

def slots {r} (i : Fin r) := i.succ.succ.succ
def args {r} (P : Order m) (ρ : Fin r → V) : Fin (r+2) → V :=
  Fin.cases P.carrier (Fin.cases P.relation ρ)

theorem ground_spec {r} (φ : HF.Formula r) (ρ : Fin r → V) (p : V) :
    Holds m (A.translate φ 0 1 2 slots) (Fin.cases p (args P ρ)) ↔ A.Forces P φ ρ p :=
  A.translate_spec P φ _ _ _ _ _ rfl rfl

/-- Transfer of the entire forcing relation follows from elementarity
for the single translated formula. -/
theorem transfer (h : SatisfiesZFWA0 m j) (Q : Order m)
    (hc : j P.carrier = Q.carrier) (hd : j P.relation = Q.relation)
    {r} (φ : HF.Formula r) (ρ : Fin r → V) (p : V) :
    A.Forces P φ ρ p ↔ A.Forces Q φ (j ∘ ρ) (j p) := by
  have e : j ∘ Fin.cases p (args P ρ) = Fin.cases (j p) (args Q (j ∘ ρ)) := by
    funext k
    exact Fin.cases rfl (fun i => Fin.cases hc (fun l => Fin.cases hd (fun _ => rfl) l) i) k
  rw [← A.ground_spec P, ← A.ground_spec Q]
  have step := h.elementary (A.translate φ 0 1 2 slots) (Fin.cases p (args P ρ))
  rw [e] at step
  exact step

end Atomic
end WA0Beeper.Choice.SetForcing
