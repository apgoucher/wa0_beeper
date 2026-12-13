import WA0Beeper.Theory.VonNeumannArithmetic
import Mathlib.Logic.Function.Iterate

/-!
# Set restrictions of finite iterates of j

Adapted from `laver_wa0/RestrictionFormula.lean`. For each external n we
use the bounded formula with term jⁿ(x). This does not use Replacement
for formulas involving j, or collect the sequence of all iterates.
-/

namespace LaverWA0.Restriction
universe u
variable {V : Type u}

/-- Slot 0 holds the candidate ordered pair, 1 the domain, 2 its proposed
first coordinate, 3 an element of the pair and 4 an element of that element. -/
def iterateGraphFormula (n : Nat) : Bounded :=
  let w := Term.var 0
  let a := Term.var 1
  let x := Term.var 2
  let y := Term.appJ^[n] x
  let c := Term.var 3
  let v := Term.var 4
  let single := Bounded.conj (.mem x c) (.allMem 4 c (.eq v x))
  let double := Bounded.conj (.mem x c) (.conj (.mem y c) (.allMem 4 c (.disj (.eq v x) (.eq v y))))
  .exMem 2 a (.conj (.exMem 3 w single)
    (.conj (.exMem 3 w double) (.allMem 3 w (.disj single double))))

/-- Ordinary extensionality and unordered pairing. -/
structure Sets (V : Type u) where
  mem : V → V → Prop
  ext : ∀ a b, (∀ t, mem t a ↔ mem t b) → a = b
  upair : V → V → V
  mem_upair : ∀ t a b, mem t (upair a b) ↔ t = a ∨ t = b

variable (s : Sets V)

def Sets.pair (x y : V) : V := s.upair (s.upair x x) (s.upair x y)

private theorem single_iff (c x : V) :
    (s.mem x c ∧ ∀ v, s.mem v c → v = x) ↔ c = s.upair x x := by
  constructor
  · rintro ⟨hx, hall⟩
    apply s.ext
    intro v
    rw [s.mem_upair]
    constructor
    · exact fun hv => Or.inl (hall v hv)
    · rintro (rfl | rfl) <;> exact hx
  · rintro rfl
    simp only [s.mem_upair, or_self, true_and]
    exact fun _ => id

private theorem double_iff (c x y : V) :
    (s.mem x c ∧ s.mem y c ∧ ∀ v, s.mem v c → v = x ∨ v = y) ↔ c = s.upair x y := by
  constructor
  · rintro ⟨hx, hy, hall⟩
    apply s.ext
    intro v
    rw [s.mem_upair]
    constructor
    · exact hall v
    · rintro (rfl | rfl) <;> assumption
  · rintro rfl
    exact ⟨(s.mem_upair ..).2 (Or.inl rfl), (s.mem_upair ..).2 (Or.inr rfl),
      fun v => (s.mem_upair v x y).1⟩

/-- This equivalence specifies the entire extension of the bounded formula,
including when `w` is an arbitrary set and the two coordinates are equal. -/
theorem iterateGraphFormula_spec (j : V → V) (n : Nat) (env : Nat → V) :
    (iterateGraphFormula n).Holds s.mem j env ↔ ∃ x, s.mem x (env 1) ∧ env 0 = s.pair x (j^[n] x) := by
  let Single := fun (c x : V) => s.mem x c ∧ ∀ v, s.mem v c → v = x
  let Double := fun (c x y : V) => s.mem x c ∧ s.mem y c ∧ ∀ v, s.mem v c → v = x ∨ v = y
  have iter (t : Term) (ρ : Nat → V) (k : Nat) :
      Term.eval j ρ (Term.appJ^[k] t) = j^[k] (Term.eval j ρ t) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Term.eval,ih,Function.iterate_succ_apply']
  simp only [iterateGraphFormula,Bounded.Holds,iter]
  change (∃ x, s.mem x (env 1) ∧ (∃ c, s.mem c (env 0) ∧ Single c x) ∧
    (∃ c, s.mem c (env 0) ∧ Double c x (j^[n] x)) ∧
    (∀ c, s.mem c (env 0) → Single c x ∨ Double c x (j^[n] x))) ↔ _
  simp only [Single, Double, single_iff, double_iff, exists_eq_right]
  exact Iff.rfl

private theorem pair_intersection (x y v : V) :
    (∀ c, s.mem c (s.pair x y) → s.mem v c) ↔ v = x := by
  constructor
  · intro h
    have h' := h (s.upair x x) ((s.mem_upair ..).2 (Or.inl rfl))
    simpa only [s.mem_upair, or_self] using h'
  · rintro rfl c hc
    rcases (s.mem_upair ..).1 hc with rfl | rfl <;> exact (s.mem_upair ..).2 (Or.inl rfl)

private theorem pair_union (x y v : V) :
    (∃ c, s.mem c (s.pair x y) ∧ s.mem v c) ↔ v = x ∨ v = y := by
  constructor
  · rintro ⟨c, hc, hv⟩
    rcases (s.mem_upair ..).1 hc with rfl | rfl
    · exact Or.inl (by simpa only [s.mem_upair, or_self] using hv)
    · exact (s.mem_upair ..).1 hv
  · exact fun h => ⟨s.upair x y, (s.mem_upair ..).2 (Or.inr rfl), (s.mem_upair ..).2 h⟩

theorem pair_eq (x y x' y' : V) (h : s.pair x y = s.pair x' y') : x = x' ∧ y = y' := by
  have hx := (pair_intersection s x y x).2 rfl
  rw [h] at hx
  obtain rfl := (pair_intersection s x' y' x).1 hx
  have hu := (pair_union s x y y).2 (Or.inr rfl)
  rw [h] at hu
  rcases (pair_union s x y' y).1 hu with hy | he
  · subst y
    have hv := (pair_union s x y' y').2 (Or.inr rfl)
    rw [← h] at hv
    have h' : y' = x := by simpa only [or_self] using (pair_union s x x y').1 hv
    exact ⟨rfl, h'.symm⟩
  · exact ⟨rfl, he⟩

/-- A carrier for separation from the ordinary union and power set axioms.
Set `u = ⋃{a,j(a)}`. Both coordinates lie in `u`, so their Kuratowski pair
lies in `𝒫(𝒫(u))`. -/
theorem graphCarrier (j : V → V) (map_mem : ∀ x a, s.mem x a → s.mem (j x) (j a))
    (unionAx : ∀ t, ∃ u, ∀ v, s.mem v u ↔ ∃ c, s.mem c t ∧ s.mem v c)
    (powerAx : ∀ u, ∃ p, ∀ b, s.mem b p ↔ ∀ v, s.mem v b → s.mem v u) (a : V) :
    ∃ carrier, ∀ x, s.mem x a → s.mem (s.pair x (j x)) carrier := by
  obtain ⟨u, hu⟩ := unionAx (s.upair a (j a))
  obtain ⟨p, hp⟩ := powerAx u
  obtain ⟨carrier, hc⟩ := powerAx p
  refine ⟨carrier, fun x hx => (hc _).2 (fun c hc' => (hp c).2 (fun v hv => ?_))⟩
  have hx' : s.mem x u := (hu _).2 ⟨a, (s.mem_upair ..).2 (Or.inl rfl), hx⟩
  have hjx : s.mem (j x) u := (hu _).2 ⟨j a, (s.mem_upair ..).2 (Or.inr rfl), map_mem x a hx⟩
  rcases (pair_union s x (j x) v).1 ⟨c, hc', hv⟩ with rfl | rfl <;> assumption

theorem iterateGraph (j : V → V) (n : Nat)
    (map_mem : ∀ x a, s.mem x a → s.mem (j x) (j a))
    (unionAx : ∀ t, ∃ u, ∀ v, s.mem v u ↔ ∃ c, s.mem c t ∧ s.mem v c)
    (powerAx : ∀ u, ∃ p, ∀ b, s.mem b p ↔ ∀ v, s.mem v b → s.mem v u)
    (sep : BoundedSeparation s.mem j) (a : V) :
    ∃ g, ∀ w, s.mem w g ↔ ∃ x, s.mem x a ∧ w = s.pair x (j^[n] x) := by
  have acts (k) (x y) (h : s.mem x y) : s.mem (j^[k] x) (j^[k] y) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact map_mem _ _ ih
  obtain ⟨carrier,cover⟩ := graphCarrier s _ (acts n) unionAx powerAx a
  obtain ⟨g,hg⟩ := sep (iterateGraphFormula n) (fun _ => a) carrier
  refine ⟨g,fun w => ?_⟩
  rw [hg,iterateGraphFormula_spec]
  change (s.mem w carrier ∧ ∃ x, s.mem x a ∧ w = s.pair x (j^[n] x)) ↔ _
  exact ⟨And.right,fun ⟨x,hx,e⟩ => ⟨e.symm ▸ cover x hx,x,hx,e⟩⟩

theorem pair_iff (x y p : V) :
    VonNeumannArithmetic.Ordered s.mem x y p ↔ p = s.pair x y := by
  constructor
  · rintro ⟨t,u,ht,hu,hp⟩
    have a := s.ext t (s.upair x x) (fun v => (ht v).trans (s.mem_upair ..).symm)
    have b := s.ext u (s.upair x y) (fun v => (hu v).trans (s.mem_upair ..).symm)
    exact s.ext _ _ fun v => (hp v).trans (by rw [a,b]; exact (s.mem_upair ..).symm)
  · rintro rfl
    exact ⟨_,_,fun v => s.mem_upair v x x,fun v => s.mem_upair v x y,fun v => s.mem_upair v _ _⟩

end LaverWA0.Restriction

namespace LaverWA0.HereditaryModel.SatisfiesZFWA0
open Restriction VonNeumannArithmetic
variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
include h

/-- Every standard iterate is amenable. The same graph g works for all
arguments, and every member of g is an ordered pair on the graph. -/
theorem amenable (a : V) (n : Nat) :
    ∃ g, (∀ x y, Entry m g x y ↔ m x a ∧ y = j^[n] x) ∧
      (∀ p, m p g → ∃ x, m x a ∧ Ordered m x (j^[n] x) p) := by
  have core (ax) := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core ax)
  let pairs := fun x y => core .pairing x trivial y trivial
  let s : Sets V := {
    mem := m
    ext := fun a b e => core .extensionality a trivial b trivial fun z _ => e z
    upair := fun x y => (pairs x y).choose
    mem_upair := fun z x y => (pairs x y).choose_spec.2 z trivial }
  have act (x y) : m x y → m (j x) (j y) := by
    simpa [CutoffReflection.Eval] using
      (h.elementary (.mem 0 1) (fun k : Fin 2 => if k = 0 then x else y)).mp
  obtain ⟨g,hg⟩ := iterateGraph s j n act (by
    intro t
    obtain ⟨u,_,hu⟩ := core .union t trivial
    exact ⟨u,fun v => (hu v trivial).trans ⟨fun ⟨c,_,a,b⟩ => ⟨c,a,b⟩,
      fun ⟨c,a,b⟩ => ⟨c,trivial,a,b⟩⟩⟩) (by
    intro u
    obtain ⟨p,_,hp⟩ := core .powerSet u trivial
    exact ⟨p,fun b => (hp b trivial).trans ⟨fun f v => f v trivial,fun f v _ => f v⟩⟩)
    h.boundedSeparation a
  refine ⟨g,fun x y => ?_,fun p hp => ?_⟩
  · constructor
    · rintro ⟨p,ht,hm⟩
      obtain ⟨z,hz,e⟩ := (hg p).mp hm
      obtain ⟨rfl,rfl⟩ := pair_eq s _ _ _ _ (((pair_iff s x y p).mp ht).symm.trans e)
      exact ⟨hz,rfl⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨_,(pair_iff s _ _ _).mpr rfl,(hg _).mpr ⟨x,hx,rfl⟩⟩
  · obtain ⟨x,hx,e⟩ := (hg p).mp hp
    exact ⟨x,hx,(pair_iff s _ _ _).mpr e⟩

/-- Application is an ordinary pure formula, so its graph transports
under j. The tuple components are the graph, argument and value. -/
theorem map_entry (g x y : V) : Entry m g x y ↔ Entry m (j g) (j x) (j y) := by
  let ρ := SetArithmetic.three g x y
  have e := h.elementary (entry 0 1 2) ρ
  exact (eval_entry m 0 1 2 ρ).symm.trans (e.trans (eval_entry m 0 1 2 (j ∘ ρ)))

end LaverWA0.HereditaryModel.SatisfiesZFWA0
