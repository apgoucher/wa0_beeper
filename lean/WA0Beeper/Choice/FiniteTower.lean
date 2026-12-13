import WA0Beeper.Choice.Embedding
import WA0Beeper.Choice.Relativize
import WA0Beeper.Choice.Tower
import WA0Beeper.Theory.Choice

/-!
# From one partial elementary embedding to a finite tower

For every requested height we obtain a partial embedding with source
above the last critical point. Restriction gives elementarity between
successive levels. Fixing the first level makes the first inclusion
elementary. Relativization then transfers this assertion up the tower.
-/

namespace WA0Beeper.Choice
open LaverWA0 CutoffReflection
open WholenessProof (choiceFormula)

variable {S : Type} [Preorder S] {I : Iteration S} {R : Ranks S}
  {a δ : S}

/-- The next level in a lifted chain contains this one as an element
and agrees on every pure formula with parameters in this level. -/
def Ranks.Reflects (R : Ranks S) (I : Iteration S) (s δ : S) : Prop :=
  ∃ t, s < t ∧ t < δ ∧ (∃ i : ℕ, I.j^[i] I.κ = s ∧ I.j^[i+1] I.κ = t) ∧ ∀ {n} (p : HF.Formula n),
    Relativize.Agree R.mem (R.level s) (R.level t) p

/-- The core axioms and Collection are required only at levels that
have such a larger elementary extension. -/
structure RankLaws (R : Ranks S) (I : Iteration S) (δ : S) : Prop where
  level_mem : ∀ {s t}, s < t → t < δ → R.rank t (R.level s)
  irreflexive : ∀ {s}, s < δ → ¬R.rank s (R.level s)
  transitive : ∀ {s}, s < δ → ∀ {x y}, R.rank s x → R.mem y x → R.rank s y
  subsets : ∀ {s}, R.Reflects I s δ → ∀ {x y}, R.rank s x →
    (∀ z, R.mem z y → R.mem z x) → R.rank s y
  core : ∀ {s}, R.Reflects I s δ → ∀ p : PureZFCore.Axiom,
    Eval Eq R.mem (R.rank s) (PureZFCore.sentence p) Fin.elim0
  separation : ∀ {s}, R.Reflects I s δ → ∀ {r} (p : HF.Formula (r+1)) (ρ : Fin r → R.V),
    (∀ i, R.rank s (ρ i)) → ∀ x, R.rank s x → ∃ b, R.rank s b ∧ ∀ y,
    R.mem y b ↔ R.mem y x ∧ Eval Eq R.mem (R.rank s) p (Fin.cases y ρ)
  collection : ∀ {s}, R.Reflects I s δ → ∀ {r} (p : HF.Formula (r+2)) (ρ : Fin r → R.V),
    (∀ i, R.rank s (ρ i)) → ∀ x, R.rank s x →
    (∀ y, R.mem y x → ∃ z, R.rank s z ∧
      Eval Eq R.mem (R.rank s) p (Fin.cases z (Fin.cases y ρ))) →
    ∃ b, R.rank s b ∧ ∀ y, R.mem y x → ∃ z, R.mem z b ∧
      Eval Eq R.mem (R.rank s) p (Fin.cases z (Fin.cases y ρ))

theorem RankLaws.inhabited (laws : RankLaws R I δ) {s} (ext : R.Reflects I s δ) :
    ∃ x, R.rank s x := by
  obtain ⟨x,hx,_⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (laws.core ext .infinity)
  exact ⟨x,hx⟩

namespace RankEmbedding

variable (e : RankEmbedding I R a) (laws : RankLaws R I δ)
  (ha : a < δ) (hb : I.j a < δ)

include e laws ha hb

/-- Restriction to a smaller rank preserves each pure formula. -/
theorem restrict {s : S} (hs : s < a) {r} (p : HF.Formula r) (ρ : Fin r → R.V)
    (inside : ∀ i, R.rank s (ρ i)) :
    Eval Eq R.mem (R.rank s) p ρ ↔ Eval Eq R.mem (R.rank (I.j s)) p (e.map ∘ ρ) := by
  have step := Relativize.restrict e.elementary (laws.transitive ha) (laws.transitive hb)
    e.into (laws.level_mem hs ha) p ρ inside
  rw [e.level hs] at step
  exact step

/-- Every adjacent inclusion is elementary. After the first step, the
new parameters may lie outside the pointwise image of the preceding stage. -/
theorem inclusion (i : ℕ) (hi : I.j^[i] I.κ < a) {r} (p : HF.Formula r) :
    Relativize.Agree R.mem (R.level (I.j^[i] I.κ)) (R.level (I.j^[i+1] I.κ)) p := by
  induction i with
  | zero =>
    intro ρ fits
    have step := e.restrict laws ha hb hi p ρ fits
    have eq : e.map ∘ ρ = ρ := funext fun k => e.fixed (ρ k) (fits k)
    rw [eq] at step
    exact step
  | succ i ih =>
    have prev : I.j^[i] I.κ < a := lt_trans (I.critical_mono (Nat.lt_succ_self i)) hi
    have step := Relativize.shift (A := R.level (I.j^[i] I.κ)) (B := R.level (I.j^[i+1] I.κ))
      e.elementary (laws.transitive ha) (laws.transitive hb)
      e.into (laws.level_mem prev ha) (laws.level_mem hi ha) (ih prev)
    rw [e.level prev, e.level hi, ← Function.iterate_succ_apply' I.j i I.κ,
      ← Function.iterate_succ_apply' I.j (i+1) I.κ] at step
    exact step

theorem reflects (i : ℕ) (hi : I.j^[i] I.κ < a) : R.Reflects I (I.j^[i] I.κ) δ := by
  refine ⟨_,I.critical_mono (Nat.lt_succ_self i),?_,⟨i,rfl,rfl⟩,fun p => e.inclusion laws ha hb i hi p⟩
  change I.j^[i+1] I.κ < δ
  rw [Function.iterate_succ_apply']
  exact lt_trans (I.strict hi) hb

/-- Use the critical ranks through κₙ as the cuts of the tower. -/
def tower {n : ℕ} (high : I.j^[n] I.κ < a) : RankTower n := by
  have below {i} (h : i ≤ n) : I.j^[i] I.κ < a :=
    lt_of_le_of_lt (I.critical_mono.monotone h) high
  have limit {i} (h : i ≤ n) : I.j^[i] I.κ < δ := lt_trans (below h) ha
  have base : R.Reflects I I.κ δ := e.reflects laws ha hb 0 (below (Nat.zero_le n))
  refine {
    V := R.V
    mem := R.mem
    j := e.map
    cut := fun i => R.rank (I.j^[i] I.κ)
    base := laws.inhabited base
    nested := ?_
    transitive := fun h => laws.transitive (limit h)
    subsets := fun {i} h => laws.subsets (e.reflects laws ha hb i (below h))
    moves := ?_
    into := ?_
    inclusion := fun i hi _ p => e.inclusion laws ha hb i (below hi.le) p
    elementary := ?_
    core := laws.core base
    separation := fun i h => laws.separation (e.reflects laws ha hb i (below h))
    collection := fun i h => laws.collection (e.reflects laws ha hb i (below h))
    bounded := e.bounded
  }
  · intro i k h hk x hx
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact hx
    · exact laws.transitive (limit hk) (laws.level_mem (I.critical_mono lt) (limit hk)) hx
  · intro hn
    have moved : R.rank (I.j I.κ) (R.level I.κ) := laws.level_mem I.moves (limit hn.le)
    refine ⟨R.level I.κ, moved, ?_⟩
    rw [e.level (show I.κ < a from below (Nat.zero_le n))]
    intro eq
    exact laws.irreflexive (limit hn.le) (eq.symm ▸ moved)
  · intro i hi x hx
    let pair (k : Fin 2) := if k = 0 then x else R.level (I.j^[i] I.κ)
    have fits (k : Fin 2) : R.rank a (pair k) := by
      unfold pair
      split
      · exact laws.transitive ha (laws.level_mem (below hi.le) ha) hx
      · exact laws.level_mem (below hi.le) ha
    have step := e.elementary (.mem 0 1) pair fits
    simp [Eval, pair, e.level (below hi.le)] at step
    rw [Function.iterate_succ_apply']
    exact step.mp hx
  · intro i hi r p ρ fits
    rw [Function.iterate_succ_apply']
    exact e.restrict laws ha hb (below hi.le) p ρ fits

end RankEmbedding

def RankAxioms (F : RankForcing I) : Prop :=
  ∀ {δ} (G : (I.Q δ).Generic), RankLaws (F.world G) I δ

/-- A tower of every external finite height retaining Choice and a
counterexample to a specified pure sentence at its first rank. In the
arithmetic application φ is the translation of a numerical sentence. -/
theorem RankForcing.finiteTower (F : RankForcing I) (laws : RankAxioms F)
    (φ : HF.Formula 0)
    (choice : ∀ {δ}, I.κ < δ → ∀ G : (I.Q δ).Generic,
      (F.world G).Reflects I I.κ δ → Eval Eq (F.world G).mem ((F.world G).rank I.κ) choiceFormula Fin.elim0)
    (neg : ∀ {δ}, I.κ < δ → ∀ G : (I.Q δ).Generic,
      (F.world G).Reflects I I.κ δ → ¬ Eval Eq (F.world G).mem ((F.world G).rank I.κ) φ Fin.elim0)
    (n : ℕ) : ∃ T : RankTower n, Eval Eq T.mem (T.cut 0) choiceFormula Fin.elim0 ∧
      ¬ Eval Eq T.mem (T.cut 0) φ Fin.elim0 := by
  obtain ⟨L, ⟨e⟩⟩ := I.partialEmbedding F n
  have ha := lt_trans L.moves L.later
  have lo : I.κ < L.δ :=
    lt_of_le_of_lt (I.critical_mono.monotone (Nat.zero_le n)) (lt_trans L.high ha)
  have ref := e.reflects (laws L.generic) ha L.later 0
    (lt_of_le_of_lt (I.critical_mono.monotone (Nat.zero_le n)) L.high)
  exact ⟨e.tower (laws L.generic) ha L.later L.high,choice lo L.generic ref,neg lo L.generic ref⟩

end WA0Beeper.Choice
