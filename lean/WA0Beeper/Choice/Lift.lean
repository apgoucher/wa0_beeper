import Mathlib.Order.Monotone.Defs

/-!
# Finite overlapping lifts

An overlap a < b < j(a) lets us treat G_b as a small set inside
the extension by G_{j(a)}. The closure condition below is exactly the
part of directed closure needed for a family indexed by this filter.
The map on the *whole* order Q_b has a graph in the ground model.
-/

namespace WA0Beeper.Choice

/-- A forcing order and an external enumeration of the ground model's
dense sets. A nonempty forcing always has at least one dense set. -/
structure Forcing where
  Cond : Type
  start : Cond
  le : Cond → Cond → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r
  denseSet : ℕ → Cond → Prop
  dense : ∀ n p, ∃ q, le q p ∧ denseSet n q

namespace Forcing

/-- Filters are upward closed and directed towards stronger conditions. -/
structure Generic (P : Forcing) where
  holds : P.Cond → Prop
  upward : ∀ {p q}, holds p → P.le p q → holds q
  directed : ∀ {p q}, holds p → holds q →
    ∃ r, holds r ∧ P.le r p ∧ P.le r q
  meets : ∀ n, ∃ p, holds p ∧ P.denseSet n p

/-- Rasiowa–Sikorski with a prescribed starting condition. -/
theorem generic_below (P : Forcing) (p : P.Cond) : ∃ G : P.Generic, G.holds p := by
  let refine (n : ℕ) (q : P.Cond) := Classical.choose (P.dense n q)
  let chain : ℕ → P.Cond := Nat.rec p refine
  have step (n : ℕ) : P.le (chain (n+1)) (chain n) ∧ P.denseSet n (chain (n+1)) :=
    Classical.choose_spec (P.dense n (chain n))
  have down {i k : ℕ} (h : i ≤ k) : P.le (chain k) (chain i) := by
    induction h with
    | refl => exact P.refl _
    | @step n _ ih => exact P.trans (step n).1 ih
  refine ⟨⟨fun q => ∃ i, P.le (chain i) q, ?_, ?_, ?_⟩, ⟨0, P.refl p⟩⟩
  · rintro _ _ ⟨i, hi⟩ h
    exact ⟨i, P.trans hi h⟩
  · rintro _ _ ⟨i, hi⟩ ⟨k, hk⟩
    exact ⟨chain (max i k), ⟨_, P.refl _⟩, P.trans (down (Nat.le_max_left _ _)) hi,
      P.trans (down (Nat.le_max_right _ _)) hk⟩
  · exact fun n => ⟨chain (n+1), ⟨n+1, P.refl _⟩, (step n).2⟩

end Forcing

/-- A tower of preorders with projections. To express a lower bound
in a quotient over G we allow the comparison with each member of the
family to be witnessed by a different condition of G. -/
structure Iteration (S : Type) [Preorder S] where
  κ : S
  j : S → S
  strict : StrictMono j
  moves : κ < j κ
  between : ∀ s, κ ≤ s → s < j κ → ∃ t, s < t ∧ t < j κ
  Q : S → Forcing
  restrict : ∀ {a b}, a < b → (Q b).Generic → (Q a).Generic
  restrict_comp : ∀ {a b c} (h : a < b) (k : b < c) (G : (Q c).Generic),
    restrict h (restrict k G) = restrict (lt_trans h k) G
  incl : ∀ {a b}, a < b → (Q a).Cond → (Q b).Cond
  incl_mem : ∀ {a b} (h : a < b) G p, (restrict h G).holds p → G.holds (incl h p)
  act : ∀ {a}, (Q a).Cond → (Q (j a)).Cond
  fixed : ∀ p : (Q κ).Cond, act p = incl moves p
  act_le : ∀ {a} {p q : (Q a).Cond}, (Q a).le p q → (Q (j a)).le (act p) (act q)
  head : ∀ {a b}, a < b → (Q b).Cond → (Q a).Cond
  head_mem : ∀ {a b} (h : a < b) (G : (Q b).Generic) p, G.holds p →
    (restrict h G).holds (head h p)
  head_act : ∀ {a b} (h : a < b) p, head (strict h) (act p) = act (head h p)
  head_incl : ∀ {a b} (h : a < b) p, head h (incl h p) = p
  factor : ∀ {a b} (h : a < b) (G : (Q a).Generic) q, G.holds (head h q) →
    ∃ K : (Q b).Generic, restrict h K = G ∧ K.holds q
  coded : ∀ {b d}, ((Q b).Cond → (Q d).Cond) → Prop
  amenable : ∀ {b}, coded (act (a := b))
  /-- A directed family in the quotient of Q_d by G, obtained from
  a ground map on Q_b restricted to G_b, has a lower bound. -/
  closed : ∀ {b c d} (bc : b < c) (cd : c < d) (G : (Q c).Generic)
    (f : (Q b).Cond → (Q d).Cond), coded f →
    (∀ p, (restrict bc G).holds p → G.holds (head cd (f p))) →
    (∀ p r, (restrict bc G).holds p → (restrict bc G).holds r →
      ∃ t, (restrict bc G).holds t ∧ (Q d).le (f t) (f p) ∧ (Q d).le (f t) (f r)) →
    ∃ q, G.holds (head cd q) ∧ ∀ p, (restrict bc G).holds p →
      ∃ u, G.holds u ∧ ∀ r, (Q d).le r q → (Q d).le r (incl cd u) → (Q d).le r (f p)

namespace Iteration

variable {S : Type} [Preorder S] (I : Iteration S)

/-- The lifting criterion j[G_a] ⊆ G_{j(a)}. -/
def Carries {a : S} (h : a < I.j a) (G : (I.Q (I.j a)).Generic) : Prop :=
  ∀ p, (I.restrict h G).holds p → G.holds (I.act p)

theorem initial (G : (I.Q (I.j I.κ)).Generic) : I.Carries I.moves G := by
  intro p hp
  rw [I.fixed]
  exact I.incl_mem I.moves G p hp

/-- Extend G_c to G_d for a < b < c = j(a) < d = j(b). The overlap
makes the source filter available, with its internal size bound, before
we choose the new tail generic. -/
theorem overlap {a b : S} (ab : a < b) (bc : b < I.j a)
    (G : (I.Q (I.j a)).Generic) (carry : I.Carries (lt_trans ab bc) G) :
    ∃ K : (I.Q (I.j b)).Generic, I.restrict (I.strict ab) K = G ∧
      I.Carries (lt_trans bc (I.strict ab)) K := by
  let cd := I.strict ab
  let B := I.restrict bc G
  have headIn (p) (hp : B.holds p) : G.holds (I.head cd (I.act p)) := by
    rw [I.head_act]
    apply carry
    rw [← I.restrict_comp ab bc G]
    exact I.head_mem ab B p hp
  obtain ⟨q,hq,below⟩ := I.closed bc cd G I.act I.amenable headIn (by
    intro p r hp hr
    obtain ⟨t,ht,tp,tr⟩ := B.directed hp hr
    exact ⟨t,ht,I.act_le tp,I.act_le tr⟩)
  obtain ⟨K,hK,mem⟩ := I.factor cd G q hq
  refine ⟨K,hK,?_⟩
  intro p hp
  rw [← I.restrict_comp bc cd K,hK] at hp
  obtain ⟨u,hu,comparison⟩ := below p hp
  obtain ⟨r,hr,rq,ru⟩ := K.directed mem (I.incl_mem cd K u (by rwa [hK]))
  exact K.upward hr (comparison r rq ru)

/-- Fix the *last* seed s first. At the inductive step choose a larger
seed t for the preceding lift, so that j^[n+1] s lies below j^[n+1] t.
This constructs the descending finite list of seeds without postulating
an infinite decreasing sequence of ordinals. -/
theorem liftAt (n : ℕ) (s : S) (lo : I.κ < s) (hi : s < I.j I.κ) :
    ∃ h : I.j^[n] s < I.j (I.j^[n] s), ∃ G, I.Carries h G := by
  induction n generalizing s with
  | zero =>
    obtain ⟨G, _⟩ := (I.Q (I.j I.κ)).generic_below (I.Q (I.j I.κ)).start
    obtain ⟨K, _, hK⟩ := I.overlap lo hi G (I.initial G)
    exact ⟨lt_trans hi (I.strict lo), K, hK⟩
  | succ n ih =>
    obtain ⟨t, st, ht⟩ := I.between s lo.le hi
    obtain ⟨_, G, hG⟩ := ih t (lt_trans lo st) ht
    have ab : I.j^[n] t < I.j^[n+1] s := by
      rw [Function.iterate_succ_apply]
      exact I.strict.iterate n (lt_trans ht (I.strict lo))
    have bc : I.j^[n+1] s < I.j (I.j^[n] t) := by
      rw [Function.iterate_succ_apply']
      exact I.strict (I.strict.iterate n st)
    obtain ⟨K, _, hK⟩ := I.overlap ab bc G hG
    exact ⟨lt_trans bc (I.strict ab), K, hK⟩

/-- The data at the end of the finite iteration, including a further
stage δ to contain the graph of the partial embedding. -/
structure LiftedStage (n : ℕ) where
  a : S
  high : I.j^[n] I.κ < a
  moves : a < I.j a
  δ : S
  later : I.j a < δ
  generic : (I.Q δ).Generic
  carries : I.Carries moves (I.restrict later generic)

/-- Arbitrarily long finite lifts over the same ground iteration. -/
theorem arbitrarilyHigh (n : ℕ) : Nonempty (I.LiftedStage n) := by
  obtain ⟨s, lo, hi⟩ := I.between I.κ le_rfl I.moves
  obtain ⟨h, G, carry⟩ := I.liftAt n s lo hi
  let later := I.strict h
  obtain ⟨p,hp,_⟩ := G.meets 0
  obtain ⟨K,hK,_⟩ := I.factor later G (I.incl later p) (by rwa [I.head_incl])
  exact ⟨⟨_, I.strict.iterate n lo, h, _, later, K, by rw [hK]; exact carry⟩⟩

end Iteration
end WA0Beeper.Choice
