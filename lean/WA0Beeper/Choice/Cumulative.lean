import WA0Beeper.Choice.Hierarchy
import WA0Beeper.Theory.Ordinals
import WA0Beeper.Theory.StructuralRecursion

/-!
# The rank function and the hierarchy inside a model

Run membership recursion twice. The first recursion unions successors,
giving the rank. The second unions power sets, giving the level of the
hierarchy at that rank. In particular the second recursion works on
arbitrary sets and needs no separately formalized ordinal recursion.
-/

namespace WA0Beeper.Choice.Cumulative
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds rename holds_rename two)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace Syntax

variable {G : RangeOperation m} {n : Nat}

def graph (R : RecursiveValue G) (x y : Fin n) := rename (two x y) R.formula

theorem graph_spec (R : RecursiveValue G) (x y : Fin n) (ρ : Fin n → V) :
    Holds m (graph R x y) ρ ↔ ρ y = R.fn (ρ x) := by
  rw [graph,holds_rename]
  have e : ρ ∘ two x y = two (ρ x) (ρ y) := funext fun k => Fin.cases rfl (fun _ => rfl) k
  rw [e,R.spec]

theorem definable (R : RecursiveValue G) : Definable m R.fn := by
  refine ⟨graph R 1 0,fun x y => ?_⟩
  rw [graph_spec]
  rfl

private def same (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

private theorem eval_same (p q : HF.Formula n) (ρ : Fin n → V) :
    Holds m (same p q) ρ ↔ (Holds m p ρ ↔ Holds m q ρ) := by
  rw [same,eval_and,eval_imp,eval_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

/-- The precise induction formulas for the two recursions. -/
def ordinal (R : RecursiveValue G) : HF.Formula 1 :=
  .all (.imp (graph R 1 0) (ordinalFormula 0))

def fixed (R : RecursiveValue G) : HF.Formula 1 :=
  .imp (ordinalFormula 0) (graph R 0 0)

def level {F : RangeOperation m} (R : RecursiveValue G) (L : RecursiveValue F) : HF.Formula 1 :=
  .all (.imp (graph L 1 0) (.all (.imp (graph R 2 0) (.all (.all
    (.imp (graph R 1 0) (same (.mem 1 3) (.mem 0 2))))))))

theorem ordinal_spec (R : RecursiveValue G) (x : V) :
    Holds m (ordinal R) (Fin.cases x Fin.elim0) ↔ IsOrdinal m (R.fn x) := by
  simp only [ordinal,eval_all,eval_imp,graph_spec,eval_ordinal]
  change (∀ y, y = R.fn x → IsOrdinal m y) ↔ _
  simp

theorem fixed_spec (R : RecursiveValue G) (x : V) :
    Holds m (fixed R) (Fin.cases x Fin.elim0) ↔ (IsOrdinal m x → x = R.fn x) := by
  rw [fixed,eval_imp,graph_spec,eval_ordinal]
  rfl

theorem level_spec {F : RangeOperation m} (R : RecursiveValue G) (L : RecursiveValue F) (x : V) :
    Holds m (level R L) (Fin.cases x Fin.elim0) ↔
      ∀ u, m u (L.fn x) ↔ m (R.fn u) (R.fn x) := by
  simp only [level,eval_all,eval_imp,graph_spec,eval_same,eval_mem]
  change (∀ l, l = L.fn x → ∀ r, r = R.fn x → ∀ u v, v = R.fn u →
    (m u l ↔ m v r)) ↔ _
  simp

end Syntax

variable (h : SatisfiesZFWA0 m j)

/-- The successor step in rank recursion. -/
def successorOp (h : SatisfiesZFWA0 m j) : RangeOperation m where
  rel u v := m u v ∨ u = v
  formula := orF (.mem 0 1) (.eq 0 1)
  spec := by
    intro u v
    rw [eval_or,eval_mem,eval_eq]
    rfl
  total v := ⟨_,(omegaOfZF h).successor v⟩

/-- Taking a power set at each predecessor. -/
def powerOp (h : SatisfiesZFWA0 m j) : RangeOperation m where
  rel u v := ∀ w, m w u → m w v
  formula := .all (.imp (.mem 0 1) (.mem 0 2))
  spec := by
    intro u v
    rw [eval_all]
    rfl
  total v := by
    obtain ⟨p,_,hp⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .powerSet) v trivial
    exact ⟨p,fun u => (hp u trivial).trans ⟨fun e w => e w trivial, fun e w _ => e w⟩⟩

variable (R : RecursiveValue (successorOp h)) (L : RecursiveValue (powerOp h))

theorem rank_mem (x u : V) :
    m u (R.fn x) ↔ ∃ y, m y x ∧ (m u (R.fn y) ∨ u = R.fn y) := R.mem x u

theorem level_mem (x u : V) :
    m u (L.fn x) ↔ ∃ y, m y x ∧ ∀ z, m z u → m z (L.fn y) := L.mem x u

theorem rank_lower {x y} (xy : m x y) : m (R.fn x) (R.fn y) :=
  (rank_mem h R y _).mpr ⟨x,xy,.inr rfl⟩

private theorem ext {a b : V} (same : ∀ u, m u a ↔ m u b) (h : SatisfiesZFWA0 m j) : a = b :=
  (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
    a trivial b trivial fun u _ => same u


/-- A union of successors of ordinals is an ordinal. -/
theorem ordinal (x : V) : IsOrdinal m (R.fn x) := by
  refine epsilonInduction h (Syntax.ordinal R) Fin.elim0 _ (Syntax.ordinal_spec R) ?_ x
  intro a ih
  constructor
  · intro t ht u hu
    obtain ⟨b,hb,e⟩ := (rank_mem h R _ _).mp ht
    refine (rank_mem h R _ _).mpr ⟨b,hb,.inl ?_⟩
    rcases e with e|rfl
    · exact (ih _ hb).1 t e u hu
    · exact hu
  · intro t ht
    obtain ⟨b,hb,e⟩ := (rank_mem h R _ _).mp ht
    rcases e with e|rfl
    · exact (ih _ hb).2 _ e
    · exact (ih _ hb).1

theorem ordinal_rank (a : V) (ha : IsOrdinal m a) : a = R.fn a := by
  refine epsilonInduction h (Syntax.fixed R) Fin.elim0 _ (Syntax.fixed_spec R) ?_ a ha
  intro x ih hx
  refine ext (fun z => ?_) h
  rw [rank_mem h R x z]
  constructor
  · intro hz
    exact ⟨z,hz,.inr (ih _ hz (hx.descend hz))⟩
  · rintro ⟨y,hy,hz⟩
    rw [← ih y hy (hx.descend hy)] at hz
    exact hz.elim (hx.1 y hy z) (fun e => e.symm ▸ hy)

/-- A bound on all the member ranks is a weak bound on the rank. -/
theorem bound (x y : V) :
    (∀ z, m z x → m (R.fn z) (R.fn y)) ↔ m (R.fn x) (R.fn y) ∨ R.fn x = R.fn y := by
  rw [← IsOrdinal.subset_iff h (ordinal h R x) (ordinal h R y)]
  constructor
  · intro hy u hu
    obtain ⟨z,hz,huz⟩ := (rank_mem h R _ _).mp hu
    exact huz.elim ((ordinal h R y).1 _ (hy z hz) u) (fun e => e.symm ▸ hy z hz)
  · exact fun sub z hz => sub _ (rank_lower h R hz)

theorem level_iff (x u : V) : m u (L.fn x) ↔ m (R.fn u) (R.fn x) := by
  refine epsilonInduction h (Syntax.level R L) Fin.elim0 _ (Syntax.level_spec R L) ?_ x u
  intro a ih b
  rw [level_mem h L a b,rank_mem h R a (R.fn b)]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  exact (forall_congr' fun z => imp_congr_right fun _ => ih t ht z).trans (bound h R b t)

/-- Each smaller ordinal is its own rank and belongs to the level.
Thus all smaller ordinals occur in the rank of the level. -/
theorem rank_level (x : V) : R.fn (L.fn x) = R.fn x := by
  refine ext (fun a => ?_) h
  rw [rank_mem h R (L.fn x)]
  constructor
  · rintro ⟨y,hy,ha⟩
    have lt := (level_iff h R L _ _).mp hy
    exact ha.elim ((ordinal h R x).1 _ lt a) (fun e => e.symm ▸ lt)
  · intro ha
    have e := ordinal_rank h R _ ((ordinal h R x).descend ha)
    exact ⟨a,(level_iff h R L _ _).mpr (by rwa [← e]),.inr e⟩

def hierarchy : Hierarchy m where
  rank := R.fn
  level := L.fn
  rank_def := Syntax.definable R
  level_def := Syntax.definable L
  lower := rank_lower h R
  subset := by
    intro x y z sub lt
    have e := (bound h R y x).mp fun u hu => rank_lower h R (sub u hu)
    exact e.elim ((ordinal h R z).1 _ lt _) (fun eq => eq.symm ▸ lt)
  trans := fun ht hu => (ordinal h R _).1 _ hu _ ht
  compare x y := IsOrdinal.compare h (ordinal h R x) (ordinal h R y)
  ordinal := fun ha => (ordinal_rank h R _ ((ordinal h R _).descend ha)).symm
  rank_omega O := (ordinal_rank h R _ O.ordinal).symm
  rank_level := rank_level h R L
  level_spec x y := level_iff h R L y x

/-- A definable hierarchy for every model, including nonstandard ones. -/
noncomputable def ofModel (h : SatisfiesZFWA0 m j) : Hierarchy m :=
  hierarchy h (structuralRecursion h (successorOp h)) (structuralRecursion h (powerOp h))

end WA0Beeper.Choice.Cumulative
