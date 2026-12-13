import WA0Beeper.DoughertyJechTrace
import WA0Beeper.DoughertyJechMinima
import WA0Beeper.Choice.Hierarchy
import WA0Beeper.Theory.Amenability
import WA0Beeper.Tables.LDTerms

/-!
# Interpreting the abstract embeddings in an internal rank hierarchy

Ordinal names enumerate the fixed points of rank. All references to a
level, an ordinal, an ordered pair or function application can therefore
be translated to the pure language. At a critical point the hierarchy is
closed under pairing because the critical point cannot be a successor.
-/

namespace WA0Beeper.DoughertyJech.RankEmbeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)

variable {E O : Type*} {V : Type} [LinearOrder O]

/-- The connection between the two sorts of the abstract embedding
argument and the sets of the model. -/
structure Realization (F : RankEmbeddings E O V) (m : V → V → Prop)
    (H : Choice.Hierarchy m) : Prop where
  names : ∀ x, H.rank x = x ↔ ∃ α, x = F.name α
  level : ∀ α x, F.inLevel α x ↔ m x (H.level (F.name α))
  application : ∀ g x y, F.applies g x y ↔ Functional m g ∧ Entry m g x y
  functional : ∀ a δ, Functional m (F.graph a δ)
  elementary : ∀ a {n} (φ : HF.Formula n) ρ, Holds m φ ρ → Holds m φ (F.map a ∘ ρ)

namespace Realization

variable {F : RankEmbeddings E O V} {m : V → V → Prop} {H : Choice.Hierarchy m}
  {j : V → V} (D : F.Realization m H) (h : SatisfiesZFWA0 m j)

private noncomputable def sets (h : SatisfiesZFWA0 m j) : Restriction.Sets V := by
  have core (ax) := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core ax)
  let pairs := fun x y => core .pairing x trivial y trivial
  exact {
    mem := m
    ext := fun a b e => core .extensionality a trivial b trivial fun z _ => e z
    upair := fun x y => (pairs x y).choose
    mem_upair := fun z x y => (pairs x y).choose_spec.2 z trivial }

noncomputable def pair (_D : F.Realization m H) (h : SatisfiesZFWA0 m j) : V → V → V :=
  (sets h).pair

theorem pair_spec (x y z : V) : Ordered m x y z ↔ D.pair h x y = z :=
  (Restriction.pair_iff (sets h) x y z).trans eq_comm

include D

theorem name_rank (α : O) : H.rank (F.name α) = F.name α := (D.names _).mpr ⟨α,rfl⟩

theorem ordinal (α β : O) : m (F.name α) (F.name β) ↔ α < β := by
  rw [← F.name_mem, D.level, H.level_spec, D.name_rank, D.name_rank]

theorem named_below {x : V} {γ : O} (hx : m x (F.name γ)) : ∃ α, x = F.name α :=
  (D.names x).mp (H.ordinal (x := F.name γ) (by rwa [D.name_rank]))

theorem graph (a : E) (δ : O) (x y : V) :
    Entry m (F.graph a δ) x y ↔ F.inLevel δ x ∧ F.map a x = y := by
  rw [← F.restriction, D.application, and_iff_right (D.functional a δ)]

omit D in
private theorem map_two {X Y : Type*} (f : X → Y) (x y : X) :
    f ∘ two x y = two (f x) (f y) := funext (Fin.cases rfl fun _ => rfl)

/-- These are the exact four atomic predicates used in rank formulas. -/
noncomputable def atoms (D : F.Realization m H) (h : SatisfiesZFWA0 m j) :
    F.DefinableAtoms m (D.pair h) where
  ordinal := rename (two 0 0) H.rank_def.choose
  ordinal_spec := by
    intro x
    rw [holds_rename,map_two]
    exact (H.rank_def.choose_spec x x).trans (eq_comm.trans (D.names x))
  less_spec := D.ordinal
  low := ex (andF (rename (two 0 2) H.level_def.choose) (.mem 1 0))
  low_spec := by
    intro x δ
    simp only [eval_ex,eval_and,holds_rename,map_two,eval_mem]
    change (∃ y, Holds m H.level_def.choose (two y (F.name δ)) ∧ m x y) ↔ _
    simp only [H.level_def.choose_spec, exists_eq_left, D.level]
  application := andF (VonNeumannArithmetic.functional 0) (VonNeumannArithmetic.entry 0 1 2)
  application_spec := by
    intro g x y
    rw [eval_and,eval_functional,eval_entry]
    exact (D.application g x y).symm
  pairing := ordered 0 1 2
  pairing_spec := by
    intro x y z
    rw [eval_ordered]
    exact D.pair_spec h x y z

/-- A level is carried to the level at the image ordinal because its
defining formula contains no mention of embeddings. -/
theorem map_level (a : E) (α : O) :
    F.map a (H.level (F.name α)) = H.level (F.name (F.act a α)) := by
  obtain ⟨p, hp⟩ := H.level_def
  have moved := D.elementary a p (two (H.level (F.name α)) (F.name α)) ((hp _ _).mpr rfl)
  rw [map_two,F.ordinal] at moved
  exact (hp _ _).mp moved

theorem levels {α β : O} {x : V} (le : α ≤ β) (hx : F.inLevel α x) : F.inLevel β x := by
  rcases le.eq_or_lt with rfl|lt
  · exact hx
  rw [D.level,H.level_spec] at hx ⊢
  exact H.trans hx (by rw [D.name_rank,D.name_rank]; exact (D.ordinal α β).mpr lt)

include h in
/-- If a critical point had an immediate predecessor, that predecessor
would be fixed. Its successor would then be fixed too. -/
theorem critical_limit (a : E) (α : O) (lt : α < F.cr a) :
    ∃ β, α < β ∧ β < F.cr a := by
  by_contra missing
  have succ : Succ m (F.name α) (F.name (F.cr a)) := by
    intro x
    constructor
    · intro hx
      obtain ⟨β,rfl⟩ := D.named_below hx
      rcases lt_trichotomy β α with l|e|g
      · exact Or.inl ((D.ordinal β α).mpr l)
      · exact Or.inr (congrArg F.name e)
      · exact False.elim (missing ⟨β,g,(D.ordinal ..).mp hx⟩)
    · rintro (hx|rfl)
      · obtain ⟨β,rfl⟩ := D.named_below hx
        exact (D.ordinal ..).mpr (lt_trans ((D.ordinal ..).mp hx) lt)
      · exact (D.ordinal ..).mpr lt
  have moved := D.elementary a symbols.succ (two (F.name α) (F.name (F.cr a)))
    (((symbols_spec m).2.2.1 _ _).mpr succ)
  rw [map_two,F.ordinal,F.fixed a α lt,F.ordinal] at moved
  have succ' := ((symbols_spec m).2.2.1 _ _).mp moved
  apply F.moves a
  apply F.injective
  exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial (fun z _ => (succ' z).trans (succ z).symm)

variable {γ : O}

private theorem smaller {x : V} (lim : ∀ α, α < γ → ∃ β, α < β ∧ β < γ)
    (hx : m x (H.level (F.name γ))) : ∃ β, β < γ ∧ F.inLevel β x := by
  rw [H.level_spec,D.name_rank] at hx
  obtain ⟨α,e⟩ := D.named_below hx
  rw [e,D.ordinal] at hx
  obtain ⟨β,lt,l⟩ := lim α hx
  refine ⟨β,l,?_⟩
  rw [D.level,H.level_spec,D.name_rank,e,D.ordinal]
  exact lt

theorem level_mem (α β : O) : m (H.level (F.name α)) (H.level (F.name β)) ↔ α < β := by
  rw [H.level_spec,H.rank_level,D.name_rank,D.name_rank,D.ordinal]

omit D in
private theorem subsets {z x y : V} (hy : m y (H.level z)) (sub : ∀ u, m u x → m u y) :
    m x (H.level z) :=
  (H.level_spec ..).mpr (H.subset sub ((H.level_spec ..).mp hy))

private theorem doubleton_closed (lim : ∀ α, α < γ → ∃ β, α < β ∧ β < γ) {x y z : V}
    (hx : m x (H.level (F.name γ))) (hy : m y (H.level (F.name γ))) (hz : Doubleton m x y z) :
    m z (H.level (F.name γ)) := by
  obtain ⟨α,lt,hα⟩ := D.smaller lim hx
  obtain ⟨β,lt',hβ⟩ := D.smaller lim hy
  apply subsets ((D.level_mem (max α β) γ).mpr (max_lt lt lt'))
  intro u hu
  rcases (hz u).mp hu with rfl|rfl
  · exact (D.level ..).mp (D.levels (le_max_left _ _) hα)
  · exact (D.level ..).mp (D.levels (le_max_right _ _) hβ)

/-- The two closure facts specific to limit ordinals are pairing and
image coverage. A common smaller level bounds a pair. For image coverage
choose a smaller level containing the given set, then use inflationarity. -/
def cutOfLimit (D : F.Realization m H) (lim : ∀ α, α < γ → ∃ β, α < β ∧ β < γ) :
    RankCut m F γ where
  t := H.level (F.name γ)
  low := fun x => (D.level γ x).symm
  ordinal := D.ordinal
  graph := D.graph
  elementary := D.elementary
  levels := D.levels
  paired := by
    rintro x y z hx hy ⟨s,t,hs,ht,hz⟩
    exact D.doubleton_closed lim (D.doubleton_closed lim hx hx hs)
      (D.doubleton_closed lim hx hy ht) hz
  transitive := fun hy hx =>
    (H.level_spec ..).mpr (H.trans (H.lower hx) ((H.level_spec ..).mp hy))
  subsets := fun hy sub => subsets hy sub
  cover := by
    intro a w hw
    obtain ⟨β,lt,hβ⟩ := D.smaller lim hw
    refine ⟨H.level (F.name β),(D.level_mem β γ).mpr lt,?_⟩
    rw [D.map_level, ← D.level]
    exact D.levels (F.inflationary a β) hβ

omit D in
private theorem comb_cr (F : RankEmbeddings E O V) (a : E) (k : Nat) :
    F.cr ((LDTerm.comb k).eval F.op a) = (F.act a)^[k] (F.cr a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change F.cr (F.op a ((LDTerm.comb k).eval F.op a)) = _
    rw [F.cr_op, ih, Function.iterate_succ_apply']

include h in
theorem iterate_limit (a : E) (k : Nat) :
    ∀ α, α < (F.act a)^[k] (F.cr a) → ∃ β, α < β ∧ β < (F.act a)^[k] (F.cr a) := by
  rw [← comb_cr F a k]
  exact D.critical_limit h _

/-- Every standard iterate of a critical point is the critical point of
a right comb, so it too is a limit ordinal. -/
def cut (D : F.Realization m H) (h : SatisfiesZFWA0 m j) (a : E) (k : Nat) :
    RankCut m F ((F.act a)^[k] (F.cr a)) :=
  D.cutOfLimit (D.iterate_limit h a k)

open Theory (omegaOfZF Omega)

include h in
private theorem empty_fixed (b : E) {z : V} (hz : Empty m z) : F.map b z = z := by
  have e := D.elementary b symbols.zero (fun _ => z) (((symbols_spec m).2.1 _).mpr hz)
  have empty' := ((symbols_spec m).2.1 (F.map b z)).mp e
  exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial fun x _ => iff_of_false (empty' x) (hz x)

private theorem empty_low (a : E) (k : Nat) :
    F.inLevel ((F.act a)^[k] (F.cr a)) (omegaOfZF h).zero := by
  rw [← comb_cr F a k]
  let b := (LDTerm.comb k).eval F.op a
  have ne : ∃ x, m x (F.name (F.cr b)) := by
    by_contra e
    have fixed := D.empty_fixed h b (z := F.name (F.cr b)) (fun x hx => e ⟨x,hx⟩)
    rw [F.ordinal] at fixed
    exact F.moves b (F.injective fixed)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨α,rfl⟩ := D.named_below hx
  apply (D.level ..).mpr
  exact subsets ((D.level ..).mp ((F.name_mem α _).mpr ((D.ordinal ..).mp hx)))
    (fun u hu => ((omegaOfZF h).empty u hu).elim)

include h in
theorem single_application (x y : V) (lim : ∀ α, α < γ → ∃ β, α < β ∧ β < γ)
    (hx : F.inLevel γ x) (hy : F.inLevel γ y) : ∃ f, F.inLevel γ f ∧ F.applies f x y := by
  let p := D.pair h x y
  have pair : Ordered m x y p := (D.pair_spec h ..).mpr rfl
  have lp := (D.cutOfLimit lim).paired ((D.level ..).mp hx) ((D.level ..).mp hy) pair
  obtain ⟨f,hf⟩ := Omega.doubleton h p p
  have unique (u v) : Entry m f u v → v = y := by
    rintro ⟨q,ord,mem⟩
    have eq := ((hf q).mp mem).elim id id
    exact (Omega.ordered_injective (eq ▸ ord) pair).2
  exact ⟨f,(D.level ..).mpr (D.doubleton_closed lim lp lp hf),(D.application ..).mpr
    ⟨fun u v w a b => (unique u v a).trans (unique u w b).symm,
      p,pair,(hf p).mpr (Or.inl rfl)⟩⟩

/-- The empty set gives a common fixed argument. Its singleton maps to
ordinals below the cutoff are themselves below the cutoff. -/
noncomputable def structureAt (D : F.Realization m H) (h : SatisfiesZFWA0 m j)
    (a : E) (k : Nat) : F.LevelStructure ((F.act a)^[k] (F.cr a)) where
  pair := D.pair h
  elementary := (D.atoms h).elementary D.elementary
  functional := by
    intro f x y z hy hz
    obtain ⟨unique,entry⟩ := (D.application ..).mp hy
    exact unique x y z entry ((D.application ..).mp hz).2
  levels := D.levels
  paired := by
    intro f x hf hx
    let C := D.cut h a k
    exact (C.low _).mp (C.paired ((C.low _).mpr hf) ((C.low _).mpr hx)
      ((D.pair_spec h ..).mpr rfl))
  point := (omegaOfZF h).zero
  low := D.empty_low h a k
  fixed := fun b => D.empty_fixed h b (omegaOfZF h).empty
  singleton := fun β lt => D.single_application h _ _ (D.iterate_limit h a k)
    (D.empty_low h a k) ((F.name_mem β _).mpr lt)

end Realization
end WA0Beeper.DoughertyJech.RankEmbeddings
