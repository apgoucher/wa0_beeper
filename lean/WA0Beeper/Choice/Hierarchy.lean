import WA0Beeper.Choice.Ground
import WA0Beeper.Theory.Omega

/-!
# Locating the critical rank

The input describes the pure cumulative hierarchy, independently of j.
A definable rank function and Collection let us minimize rank on any
nonempty set. Bounded Separation in the expanded language is precisely
what makes the set of moved points available to that argument.
-/

namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two)
open WA0Beeper.Theory (Omega)

variable {V : Type} {m : V → V → Prop} {j : V → V}

def Definable (m : V → V → Prop) (f : V → V) : Prop :=
  ∃ p : HF.Formula 2, ∀ x y, Holds m p (two y x) ↔ y = f x

/-- The level function sends x to the rank segment V_{rank(x)}.
The comparisons here are internal ordinal comparisons. -/
structure Hierarchy (m : V → V → Prop) where
  rank : V → V
  level : V → V
  rank_def : Definable m rank
  level_def : Definable m level
  lower : ∀ {x y}, m x y → m (rank x) (rank y)
  subset : ∀ {x y z}, (∀ a, m a y → m a x) → m (rank x) (rank z) → m (rank y) (rank z)
  trans : ∀ {x y z}, m (rank x) (rank y) → m (rank y) (rank z) → m (rank x) (rank z)
  compare : ∀ x y, m (rank x) (rank y) ∨ rank x = rank y ∨ m (rank y) (rank x)
  ordinal : ∀ {a x}, m a (rank x) → rank a = a
  rank_omega : ∀ O : Omega m, rank O.omegaSet = O.omegaSet
  rank_level : ∀ x, rank (level x) = rank x
  level_spec : ∀ x y, m x (level y) ↔ m (rank x) (rank y)

namespace Hierarchy

variable (R : Hierarchy m) (H : SatisfiesZFWA0 m j)
include H

theorem commute {f : V → V} (d : Definable m f) (x : V) : f (j x) = j (f x) := by
  obtain ⟨p,h⟩ := d
  have q := (H.elementary p (two (f x) x)).mp ((h _ _).mpr rfl)
  have eq : j ∘ two (f x) x = two (j (f x)) (j x) :=
    funext fun k => Fin.cases rfl (fun _ => rfl) k
  rw [eq] at q
  exact ((h _ _).mp q).symm

private theorem ext {a b : V} (e : ∀ z, m z a ↔ m z b) : a = b :=
  ((PureZFCore.sentence_spec _ _ _ _ _).mp (H.core .extensionality))
    a trivial b trivial (fun z _ => e z)

theorem omega_fixed (O : Omega m) : j O.omegaSet = O.omegaSet := by
  let p : HF.Formula 1 := .all (andF (.imp (.mem 0 1) (number 0))
    (.imp (number 0) (.mem 0 1)))
  have spec (a : V) : Holds m p (fun _ => a) ↔ ∀ x, m x a ↔ Number m x := by
    simp only [Holds,p, CutoffReflection.Eval]
    apply forall_congr'
    intro x
    let ρ : Fin 2 → V := two x a
    exact (show (True → Holds m (andF (.imp (.mem 0 1) (number 0))
        (.imp (number 0) (.mem 0 1))) ρ) ↔ _ from by
      rw [true_implies,eval_and]
      change ((m x a → Holds m (number 0) ρ) ∧ (Holds m (number 0) ρ → m x a)) ↔ _
      rw [eval_number]
      exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)
  have h := (H.elementary p (fun _ => O.omegaSet)).mp ((spec _).mpr O.omegaMembers)
  exact ext H fun z => ((spec _).mp h z).trans (O.omegaMembers z).symm

private theorem zero_fixed (O : Omega m) : j O.zero = O.zero := by
  have e := (H.elementary symbols.zero (fun _ => O.zero)).mp
    (((symbols_spec m).2.1 _).mpr O.empty)
  have hz : Empty m (j O.zero) := ((symbols_spec m).2.1 _).mp e
  exact ext H fun z => iff_of_false (hz z) (O.empty z)

private theorem succ_fixed (O : Omega m) {a} (h : j a = a) : j (O.succ a) = O.succ a := by
  have e := (H.elementary symbols.succ (two a (O.succ a))).mp
    (((symbols_spec m).2.2.1 _ _).mpr (O.successor a))
  have eq : j ∘ two a (O.succ a) = two a (j (O.succ a)) :=
    funext fun k => Fin.cases h (fun _ => rfl) k
  rw [eq] at e
  have hs := ((symbols_spec m).2.2.1 a _).mp e
  exact ext H fun z => (hs z).trans (O.successor a z).symm

include R

/-- Collection gives a set covering the ranks. Separation removes any
extraneous elements before applying Foundation. -/
theorem least (a : V) (ne : ∃ x, m x a) :
    ∃ x, m x a ∧ ∀ y, m y a → ¬m (R.rank y) (R.rank x) := by
  obtain ⟨p,hp⟩ := R.rank_def
  obtain ⟨b,hb⟩ := H.collection (n := 0) p a Fin.elim0 (fun x _ => ⟨_,by
    have e : (Fin.cases x Fin.elim0 : Fin 1 → V) = fun _ => x :=
      funext fun i => Fin.cases rfl (fun z => z.elim0) i
    rw [e]
    exact (hp x _).mpr rfl⟩)
  have cover (x : V) (hx : m x a) : m (R.rank x) b := by
    obtain ⟨y,hy,h⟩ := hb x hx
    have e : (Fin.cases x Fin.elim0 : Fin 1 → V) = fun _ => x :=
      funext fun i => Fin.cases rfl (fun z => z.elim0) i
    rw [e] at h
    exact (hp x y).mp h ▸ hy
  let slots := two (1 : Fin 3) 0
  let q : HF.Formula 2 := ex (andF (.mem 0 2) (SetArithmetic.rename slots p))
  obtain ⟨c,hc⟩ := H.separation q (fun _ => a) b
  have spec (y : V) : m y c ↔ m y b ∧ ∃ x, m x a ∧ y = R.rank x := by
    apply (hc _).trans
    apply and_congr Iff.rfl
    change Holds m q (two y a) ↔ _
    unfold q
    rw [eval_ex]
    apply exists_congr
    intro x
    rw [eval_and,SetArithmetic.holds_rename]
    apply and_congr Iff.rfl
    rw [show (Fin.cases x (two y a) : Fin 3 → V) ∘
        slots = two y x from funext fun k => Fin.cases rfl (fun _ => rfl) k]
    exact hp x y
  have image (x) (hx : m x a) : m (R.rank x) c :=
    (spec _).mpr ⟨cover x hx,x,hx,rfl⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,_,hu,hmin⟩ := ((PureZFCore.sentence_spec _ _ _ _ _).mp (H.core .foundation))
    c trivial ⟨_,trivial,image x hx⟩
  obtain ⟨_,v,hv,rfl⟩ := (spec u).mp hu
  exact ⟨v,hv,fun y hy => hmin _ trivial (image y hy)⟩

/-- First minimize over the moved sets in one sufficiently large level.
The minimal rank obtained is itself a moved ordinal. -/
theorem minimal_move : ∃ x, j (R.rank x) ≠ R.rank x ∧
    ∀ a, m a (R.rank x) → j a = a := by
  obtain ⟨u,hu⟩ := H.moves
  obtain ⟨b,_,hb⟩ := ((PureZFCore.sentence_spec _ _ _ _ _).mp (H.core .pairing))
    u trivial u trivial
  have ub : m u b := (hb u trivial).mpr (.inl rfl)
  let p : Restriction.Bounded := .neg (.eq (.appJ (.var 0)) (.var 0))
  obtain ⟨d,hd⟩ := H.boundedSeparation p (fun _ => u) (R.level b)
  have spec (x) : m x d ↔ m (R.rank x) (R.rank b) ∧ j x ≠ x :=
    (hd x).trans (and_congr (R.level_spec x b) Iff.rfl)
  obtain ⟨x,hx,minimal⟩ := R.least H d ⟨u,(spec u).mpr ⟨R.lower ub,hu⟩⟩
  obtain ⟨lt,ne⟩ := (spec x).mp hx
  have fixed (y) (hy : m (R.rank y) (R.rank x)) : j y = y :=
    Classical.byContradiction fun bad => minimal y ((spec y).mpr ⟨R.trans hy lt,bad⟩) hy
  refine ⟨x,?_,fun a ha => fixed a (by rwa [R.ordinal ha])⟩
  intro hr
  have e := (commute H R.rank_def x).trans hr
  apply ne
  apply ext H
  intro y
  have mem : m y x ↔ m (j y) (j x) := by
    simpa [CutoffReflection.Eval] using H.elementary (.mem 0 1) ((fun k : Fin 2 => if k = 0 then y else x))
  constructor
  · intro h
    have l := R.lower h
    rw [e] at l
    exact mem.mpr (by rwa [fixed y l])
  · intro h
    have h' := mem.mp h
    rwa [fixed y (R.lower h)] at h'

/-- The least moved ordinal is above ω, even if ω is nonstandard. -/
theorem critical (O : Omega m) : Nonempty (CriticalRank m j) := by
  obtain ⟨x,moved,below⟩ := R.minimal_move H
  have rank_j := commute H R.rank_def
  have high : m (R.rank x) (j (R.rank x)) := by
    have t := R.compare x (j x)
    rw [rank_j] at t
    rcases t with h | h | h
    · exact h
    · exact (moved h.symm).elim
    · have eq : j (j (R.rank x)) = j (R.rank x) := below _ h
      have inj : Function.Injective j := by
        intro u v
        have a := H.elementary (.eq 0 1) ((fun k : Fin 2 => if k = 0 then u else v))
        simpa [CutoffReflection.Eval] using a.mpr
      exact (moved (inj eq)).elim
  have big : m O.omegaSet (R.rank x) := by
    have t := R.compare O.omegaSet x
    rw [R.rank_omega O] at t
    rcases t with h | h | h
    · exact h
    · exact (moved (by rw [← h,omega_fixed H O])).elim
    · apply (moved _).elim
      rcases O.predecessor _ h with eq | ⟨a,_,eq⟩
      · rw [eq,zero_fixed H O]
      · have l : m a (R.rank x) := by rw [eq]; exact (O.successor a a).mpr (.inr rfl)
        rw [eq,succ_fixed H O (below _ l)]
  refine ⟨{
    ambient := H
    κ := R.rank x
    level := R.level x
    rank := R.rank
    rank_level := R.rank_level x
    initial := fun hy h => (R.level_spec _ _).mpr (R.trans h ((R.level_spec _ _).mp hy))
    rank_mem := R.lower
    rank_image := rank_j
    least := R.least H
    below := below
    higher := ?_
    transitive := fun hy h => (R.level_spec _ _).mpr
      (R.trans (R.lower h) ((R.level_spec _ _).mp hy))
    subsets := fun hx h => (R.level_spec _ _).mpr (R.subset h ((R.level_spec _ _).mp hx))
    infinity := ⟨O.omegaSet,(R.level_spec _ _).mpr (by rwa [R.rank_omega]),
      ⟨_,O.zero_mem,O.empty⟩,fun a ha => ⟨_,O.succ_mem _ ha,O.successor a⟩⟩
  }⟩
  rw [← commute H R.level_def, R.level_spec,R.rank_level,rank_j]
  exact high

end Hierarchy
end WA0Beeper.Choice
