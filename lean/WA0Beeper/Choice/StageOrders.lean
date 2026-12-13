import WA0Beeper.Choice.LimitStage
import WA0Beeper.Choice.Factor
import WA0Beeper.Choice.RankConditions

/-!
# From ground orders to overlapping lifts

The stage indices are actual ordinals passing the ground test. Generics
restrict by intersection. The projection theorem gives an extension
through any condition whose head is in the prescribed generic.

The tail bound here is expressed in the order before factoring. To see
that q lies below f(p) in the quotient it suffices that, for some u in
the head generic, every common extension of q and u strengthens f(p).
Only families given by ground graphs on an earlier order are needed.
-/

noncomputable section
namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic
open DoughertyJech.Embeddings
open SetArithmetic (three)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {G : Ground m j} {ρ κ : V}

namespace Ground.StageSystem

variable (D : G.StageSystem ρ κ)

abbrev Index (G : Ground m j) (ρ : V) :=
  {s : Ordinal G.theory (Cumulative.ofModel G.theory) //
    m ρ s.val ∧ LimitStage (Cumulative.ofModel G.theory) s.val}

def first : Index G ρ :=
  ⟨⟨κ,(Cumulative.ordinal_rank G.theory
    (Theory.structuralRecursion G.theory (Cumulative.successorOp G.theory)) κ D.initial.1).symm⟩,
    D.initial.2.1,D.limitStage⟩

def next (s : Index G ρ) : Index G ρ :=
  ⟨(Map.original G.theory (Cumulative.ofModel G.theory)).act s.val,
    by
      have e := ((Map.original G.theory (Cumulative.ofModel G.theory)).member ..).mp s.property.1
      have fixed := (G.fixed ρ).mpr ((D.base ρ (D.initial.1.descend D.initial.2.1)).mpr
        D.initial.2.1)
      change m (j ρ) (j s.val.val) at e
      rwa [fixed] at e,
    s.property.2.image G.theory⟩

theorem strict : StrictMono D.next :=
  fun _ _ lt => ((Map.original G.theory (Cumulative.ofModel G.theory)).member ..).mp lt

theorem limit (s : Index G ρ) (δ : Ordinal G.theory (Cumulative.ofModel G.theory))
    (lt : δ < s.val) : ∃ ε, δ < ε ∧ ε < s.val := by
  obtain ⟨x,hx,hs⟩ := s.property.2.limit δ.val lt
  have eq := (Cumulative.ofModel G.theory).ordinal (x := s.val.val)
    (show m x _ from by rwa [s.val.fixed])
  exact ⟨⟨x,eq⟩,hx,hs⟩

theorem between (s : Index G ρ) (_ : D.first ≤ s) (lt : s < D.next D.first) :
    ∃ t, s < t ∧ t < D.next D.first := by
  obtain ⟨t,hi,lo,reg⟩ := D.cofinal_limit_stages 1 s.val.val lt
  have fixed := Cumulative.ordinal_rank G.theory
    (Theory.structuralRecursion G.theory (Cumulative.successorOp G.theory)) t reg.ord
  exact ⟨⟨⟨t,fixed.symm⟩,reg.ord.1 _ lo _ s.property.1,reg⟩,lo,hi⟩

end Ground.StageSystem

namespace SetForcing
open Ground.StageSystem (Index)

abbrev Order.Condition (P : Order m) := {p // P.Valid p}

/-- The only closure property of a quotient used below. The domain
of the ground map f is the entire earlier order R. Its restriction to
the earlier generic is the directed family that needs a bound. -/
def FilterClosure (R : Order m) {P Q : Order m} (π : Projection P Q) : Prop :=
  ∀ (F : P.Generic) (f : R.Condition → Q.Condition) (g : V),
    (∀ p : R.Condition, ∀ y, Entry m g p.val y ↔ y = (f p).val) →
    (∀ p, F.holds p.val → F.holds (π.map (f p).val)) →
    (∀ p r, F.holds p.val → F.holds r.val →
      ∃ t, F.holds t.val ∧ Q.Below (f t).val (f p).val ∧ Q.Below (f t).val (f r).val) →
    ∃ q, Q.Valid q ∧ F.holds (π.map q) ∧ ∀ p, F.holds p.val →
      ∃ u, F.holds u ∧ ∀ r, Q.Below r q → Q.Below r u → Q.Below r (f p).val

/-- The orders, their projections and the directed closure of the quotients. -/
structure GroundOrders (D : G.StageSystem ρ κ) where
  P : Index G ρ → Order m
  proj : ∀ {a b}, a < b → Projection (P a) (P b)
  retract : ∀ {a b} (l : a < b) p, (P a).Valid p → (proj l).map p = p
  natural : ∀ {a b} (l : a < b) p, (P b).Valid p →
    (proj (D.strict l)).map (j p) = j ((proj l).map p)
  small : ∀ p, (P D.first).Valid p → m p G.base
  carrier : ∀ a, j (P a).carrier = (P (D.next a)).carrier
  relation : ∀ a, j (P a).relation = (P (D.next a)).relation
  closed : ∀ {b c d}, b < c → ∀ l : c < d, FilterClosure (P b) (proj l)

/-- A system of orders equipped with names for the rank levels. -/
structure StageOrders (D : G.StageSystem ρ κ) extends GroundOrders D where
  names : Index G ρ → V
  early : ∀ {a b}, a < b → Early (P a) (P b) (names a)
  increasing : ∀ {a b}, a < b → ∀ {x}, m x (names a) → m x (names b)
  level : ∀ {a b}, a < b → m (Listing.name G.theory (names a)) (names b)
  shift : ∀ a, j (names a) = names (D.next a)
  low : ∀ x, m x (names D.first) → m x G.base

namespace StageOrders
variable {D : G.StageSystem ρ κ} (B : StageOrders D)
  {a b : Index G ρ}

def incl (l : a < b) (p : (B.P a).Condition) : (B.P b).Condition :=
  ⟨p.val,((B.proj l).tag p.property (B.P b).nonempty.choose_spec).1⟩

def image (p : (B.P a).Condition) : (B.P (D.next a)).Condition := by
  refine ⟨j p.val,?_⟩
  rw [Order.Valid,← B.carrier]
  exact ((Map.original G.theory (Cumulative.ofModel G.theory)).member ..).mp p.property

private theorem image_le {p q : (B.P a).Condition} (le : (B.P a).Below p.val q.val) :
    (B.P (D.next a)).Below (B.image p).val (B.image q).val := by
  refine ⟨(B.image p).property,?_⟩
  rw [← B.relation]
  have step := G.theory.elementary (VonNeumannArithmetic.entry 0 1 2)
    (three (B.P a).relation p.val q.val)
  exact (eval_entry ..).mp (step.mp ((eval_entry ..).mpr le.2))

variable [Countable V]

def restrict (l : a < b) (F : (B.P b).forcing.Generic) : (B.P a).forcing.Generic :=
  (B.P a).asFilter ((B.proj l).project G.theory ((B.P b).generic F))

theorem restriction (l : a < b) (F : (B.P b).forcing.Generic) (p : (B.P a).Condition) :
    (B.restrict l F).holds p ↔ ((B.P b).generic F).holds p.val :=
  (B.proj l).project_iff G.theory _ p.property

private theorem ext {P : Forcing} {F K : P.Generic} (same : ∀ p, F.holds p ↔ K.holds p) :
    F = K := by
  have e : F.holds = K.holds := funext fun p => propext (same p)
  cases F; cases K; congr


def iteration : Iteration (Index G ρ) where
  κ := D.first
  j := D.next
  strict := D.strict
  moves := D.moves
  between := D.between
  Q a := (B.P a).forcing
  restrict := B.restrict
  restrict_comp := by
    intro a b c ab bc F
    apply ext
    intro p
    exact (B.restriction ab _ p).trans (((B.P b).generic_iff _ (B.incl ab p)).trans
      ((B.restriction bc F (B.incl ab p)).trans (B.restriction (lt_trans ab bc) F p).symm))
  incl := B.incl
  incl_mem := fun l F p hp => ((B.P _).generic_iff F (B.incl l p)).mp
    ((B.restriction l F p).mp hp)
  act := B.image
  fixed := fun p => Subtype.ext ((G.fixed _).mpr (B.small _ p.property))
  act_le := B.image_le
  head l p := ⟨(B.proj l).map p.val,(B.proj l).valid p.property⟩
  head_mem := by
    intro a b l F p hp
    have v := (B.proj l).valid p.property
    exact ⟨v,p.val,((B.P _).generic_iff F p).mpr hp,(B.P a).self v⟩
  head_act := fun l p => Subtype.ext (B.natural l _ p.property)
  head_incl := fun l p => Subtype.ext (B.retract l _ p.property)
  factor := by
    intro a b l F q hq
    obtain ⟨H,same,hit⟩ := (B.proj l).generic_over G.theory ((B.P a).generic F)
      q.property (((B.P a).generic_iff F _).mpr hq)
    refine ⟨(B.P b).asFilter H,ext fun p => ?_,hit⟩
    exact (B.restriction l _ p).trans (((B.P b).generic_iff _ (B.incl l p)).trans
      ((same _ p.property).trans ((B.P a).generic_iff F p)))
  coded := fun {b _} f => ∃ g, ∀ p : (B.P b).Condition, ∀ y, Entry m g p.val y ↔ y = (f p).val
  amenable := by
    intro b
    obtain ⟨g,hg,_⟩ := G.theory.amenable (B.P b).carrier 1
    exact ⟨g,fun p y => (hg p.val y).trans (and_iff_right p.property)⟩
  closed := by
    rintro b c d bc cd F f ⟨g,code⟩ head directed
    obtain ⟨q,v,hq,bound⟩ := B.closed bc cd ((B.P c).generic F) f g code
      (fun p hp => ((B.P c).generic_iff F _).mpr (head p ((B.restriction bc F p).mpr hp)))
      (by
        intro p r hp hr
        obtain ⟨t,ht,tp,tr⟩ := directed p r ((B.restriction bc F p).mpr hp)
          ((B.restriction bc F r).mpr hr)
        exact ⟨t,(B.restriction bc F t).mp ht,tp,tr⟩)
    refine ⟨⟨q,v⟩,((B.P c).generic_iff F _).mp hq,?_⟩
    intro p hp
    obtain ⟨u,hu,e⟩ := bound p ((B.restriction bc F p).mp hp)
    exact ⟨⟨u,((B.P c).generic F).valid hu⟩,((B.P c).generic_iff F _).mp hu,
      fun r => e r.val⟩

def represented : Represented G.theory B.iteration where
  P := B.P
  projection := B.proj
  code := Equiv.refl _
  filter := (B.P _).generic
  realizes := fun F p => ((B.P _).generic_iff F p).symm
  restriction := B.restriction
  act := fun _ => rfl
  carrier := B.carrier
  relation := B.relation
  names := B.names
  early := B.early
  increasing := B.increasing
  level := B.level
  shift := B.shift
  fixed := fun x hx => (G.fixed x).mpr (B.low x hx)

end StageOrders
end SetForcing
end WA0Beeper.Choice

