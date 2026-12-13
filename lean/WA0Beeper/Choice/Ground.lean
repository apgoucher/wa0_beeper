import WA0Beeper.Choice.Relativize
import Mathlib.Logic.Function.Iterate

/-!
# The ground cut

Take the external union of the ranks at the standard finite iterates of
the critical point. The order of ranks in the original model need not be
well-founded externally. The only minimum we use is for a nonempty *set*
in the model, obtained by bounded Separation.

We prove the ZF schemas directly in the union. In particular, to collect
witnesses it suffices to reflect existence to a common rank and use that
rank itself as the collecting set, one stage further up.
-/

namespace WA0Beeper.Choice
open LaverWA0 CutoffReflection HereditaryModel Restriction

/-- Rank facts still needed from an arbitrary WA₀ model. `level` is V_κ.
Only the initial rank needs closure assumptions. No satisfaction or
elementarity assertion about any of the ranks is required. -/
structure CriticalRank {V : Type} (m : V → V → Prop) (j : V → V) where
  ambient : SatisfiesZFWA0 m j
  κ : V
  level : V
  rank : V → V
  rank_level : rank level = κ
  initial : ∀ {x y}, m y level → m (rank x) (rank y) → m x level
  rank_mem : ∀ {x y}, m x y → m (rank x) (rank y)
  rank_image : ∀ x, rank (j x) = j (rank x)
  least : ∀ a, (∃ x, m x a) → ∃ x, m x a ∧ ∀ y, m y a → ¬m (rank y) (rank x)
  below : ∀ α, m α κ → j α = α
  higher : m level (j level)
  transitive : ∀ {x y}, m x level → m y x → m y level
  subsets : ∀ {x y}, m x level → (∀ z, m z y → m z x) → m y level
  infinity : ∃ i, m i level ∧ (∃ z, m z i ∧ ∀ y, ¬m y z) ∧
    ∀ x, m x i → ∃ y, m y i ∧ ∀ z, m z y ↔ m z x ∨ z = x

namespace CriticalRank
variable {V : Type} {m : V → V → Prop} {j : V → V} (C : CriticalRank m j)
include C

/-- Membership is preserved in both directions on the range of j. -/
theorem member (x y : V) : m x y ↔ m (j x) (j y) := by
  let pair (k : Fin 2) := if k = 0 then x else y
  have h := C.ambient.elementary (.mem 0 1) pair
  simpa [pair, Eval] using h

/-- Bounded Separation supplies a set of moved points. A point in it of
least rank would have exactly the same members as its image. -/
theorem fixed (x : V) (hx : m x C.level) : j x = x := by
  by_contra bad
  let p : Bounded := .neg (.eq (.appJ (.var 0)) (.var 0))
  obtain ⟨b, hb⟩ := C.ambient.boundedSeparation p (fun _ => x) C.level
  have spec (y : V) : m y b ↔ m y C.level ∧ j y ≠ y := hb y
  obtain ⟨u, hu, minimal⟩ := C.least b ⟨x, (spec x).mpr ⟨hx,bad⟩⟩
  obtain ⟨inside, moved⟩ := (spec u).mp hu
  have ru : m (C.rank u) C.κ := C.rank_level ▸ C.rank_mem inside
  have image : C.rank (j u) = C.rank u := (C.rank_image u).trans (C.below _ ru)
  have lower (y : V) (hy : m (C.rank y) (C.rank u)) : j y = y := by
    by_contra notfixed
    exact minimal y ((spec y).mpr ⟨C.initial inside hy, notfixed⟩) hy
  have ext := (PureZFCore.sentence_spec _ _ _ _ _).mp (C.ambient.core .extensionality)
  apply moved
  apply ext (j u) trivial u trivial
  intro y _
  constructor
  · intro hy
    have h := C.rank_mem hy
    rw [image] at h
    apply (C.member y u).mpr
    rwa [lower y h]
  · intro hy
    have h := (C.member y u).mp hy
    rwa [lower y (C.rank_mem hy)] at h

def stage (i : ℕ) := j^[i] C.level
def cut (i : ℕ) (x : V) := m x (C.stage i)
def live (x : V) := ∃ i, C.cut i x

theorem stage_succ (i : ℕ) : C.stage (i+1) = j (C.stage i) :=
  Function.iterate_succ_apply' _ _ _

theorem into (i : ℕ) {x : V} (hx : C.cut i x) : C.cut (i+1) (j x) := by
  unfold cut
  rw [stage_succ]
  exact (C.member _ _).mp hx

theorem higher_stage (i : ℕ) : C.cut (i+1) (C.stage i) := by
  induction i with
  | zero => exact C.higher
  | succ i ih =>
    rw [C.stage_succ i]
    exact C.into _ ih

private theorem stage_formula (p : HF.Formula 1)
    (h : Eval Eq m (fun _ => True) p (fun _ => C.level)) (i : ℕ) :
    Eval Eq m (fun _ => True) p (fun _ => C.stage i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [stage_succ]
    exact (C.ambient.elementary p _).mp ih

theorem transitive_cut (i : ℕ) {x y : V} (hx : C.cut i x) (hy : m y x) : C.cut i y := by
  let p : HF.Formula 1 := .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))
  have step := C.stage_formula p
  simp only [p, Eval, true_implies] at step
  exact step (fun _ h _ k => C.transitive h k) i x hx y hy

theorem subsets_cut (i : ℕ) {x y : V} (hx : C.cut i x) (hy : ∀ z, m z y → m z x) : C.cut i y := by
  let p : HF.Formula 1 :=
    .all (.imp (.mem 0 1) (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.mem 0 2))))
  have step := C.stage_formula p
  simp only [p, Eval, true_implies] at step
  exact step (fun _ h _ k => C.subsets h k) i x hx y hy

theorem nested {i k : ℕ} (le : i ≤ k) {x : V} (hx : C.cut i x) : C.cut k x := by
  induction le with
  | refl => exact hx
  | @step l _ ih => exact C.transitive_cut _ (C.higher_stage l) ih

theorem stage_elementary (i : ℕ) {r} (p : HF.Formula r) (ρ : Fin r → V) (fits : ∀ k, C.cut i (ρ k)) :
    Eval Eq m (C.cut i) p ρ ↔ Eval Eq m (C.cut (i+1)) p (j ∘ ρ) := by
  unfold cut
  rw [stage_succ]
  exact Relativize.restrict (D := fun _ => True) (E := fun _ => True)
    (fun q η _ => C.ambient.elementary q η) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) trivial p ρ fits

theorem adjacent (i : ℕ) {r} (p : HF.Formula r) :
    Relativize.Agree m (C.stage i) (C.stage (i+1)) p := by
  induction i with
  | zero =>
    intro ρ fits
    have step := C.stage_elementary 0 p ρ fits
    rwa [show j ∘ ρ = ρ from funext fun k => C.fixed _ (fits k)] at step
  | succ i ih =>
    have h := Relativize.shift (D := fun _ => True) (E := fun _ => True) (j := j)
      (fun q η _ => C.ambient.elementary q η) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ => trivial) trivial trivial ih
    rwa [← C.stage_succ i, ← C.stage_succ (i+1)] at h

theorem agree {i k : ℕ} (le : i ≤ k) {r} (p : HF.Formula r) (ρ : Fin r → V)
    (fits : ∀ a, C.cut i (ρ a)) :
    Eval Eq m (C.cut i) p ρ ↔ Eval Eq m (C.cut k) p ρ := by
  induction le with
  | refl => rfl
  | @step l h ih => exact ih.trans (C.adjacent l p ρ (fun a => C.nested h (fits a)))

/-- Elementary chain theorem for the external union. -/
theorem union_agrees {r} (p : HF.Formula r) (i : ℕ) (ρ : Fin r → V) (fits : ∀ a, C.cut i (ρ a)) :
    Eval Eq m (C.cut i) p ρ ↔ Eval Eq m C.live p ρ := by
  induction p generalizing i with
  | bot | eq | mem => rfl
  | imp p q ih jh => exact imp_congr (ih i ρ fits) (jh i ρ fits)
  | all p ih =>
    constructor
    · rintro h x ⟨k,hx⟩
      have hx' := C.nested (Nat.le_max_right i k) hx
      have fits' := fun a => C.nested (Nat.le_max_left i k) (fits a)
      exact (ih (max i k) (Fin.cases x ρ) (Fin.cases hx' fits')).mp
        (((C.agree (Nat.le_max_left i k) (.all p) ρ fits).mp h) x hx')
    · intro h x hx
      exact (ih i (Fin.cases x ρ) (Fin.cases hx fits)).mpr (h x ⟨i,hx⟩)

abbrev W := {x : V // C.live x}
def mem (x y : C.W) := m x.val y.val
def shift (x : C.W) : C.W :=
  ⟨j x.val, by obtain ⟨i,h⟩ := x.property; exact ⟨i+1,C.into i h⟩⟩

theorem below_live {x y : V} (hx : C.live x) (hy : m y x) : C.live y := by
  obtain ⟨i,h⟩ := hx
  exact ⟨i,C.transitive_cut i h hy⟩

theorem subset_live {x y : V} (hx : C.live x) (hy : ∀ z, m z y → m z x) : C.live y := by
  obtain ⟨i,h⟩ := hx
  exact ⟨i,C.subsets_cut i h hy⟩

theorem common {r} (ρ : Fin r → C.W) : ∃ i, ∀ k, C.cut i (ρ k).val := by
  induction r with
  | zero => exact ⟨0, fun k => k.elim0⟩
  | succ r ih =>
    obtain ⟨i,h⟩ := (ρ 0).property
    obtain ⟨l,hl⟩ := ih (ρ ∘ Fin.succ)
    exact ⟨max i l, Fin.cases (C.nested (Nat.le_max_left ..) h)
      (fun k => C.nested (Nat.le_max_right ..) (hl k))⟩

private theorem push {r} (x : C.W) (ρ : Fin r → C.W) :
    Subtype.val ∘ Fin.cases x ρ = Fin.cases x.val (Subtype.val ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem truth {r} (p : HF.Formula r) (ρ : Fin r → C.W) :
    Eval Eq C.mem (fun _ => True) p ρ ↔ Eval Eq m C.live p (Subtype.val ∘ ρ) := by
  induction p with
  | bot | mem => rfl
  | eq i k => exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  | imp p q ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all p ih =>
    have step (x : C.W) := ih (Fin.cases x ρ)
    simp only [push] at step
    exact ⟨fun h x hx => (step ⟨x,hx⟩).mp (h _ trivial),
      fun h x _ => (step x).mpr (h _ x.property)⟩

theorem reflect {r} (p : HF.Formula r) (i : ℕ) (ρ : Fin r → C.W)
    (fits : ∀ k, C.cut i (ρ k).val) :
    Eval Eq C.mem (fun _ => True) p ρ ↔ Eval Eq m (C.cut i) p (Subtype.val ∘ ρ) :=
  (C.truth p ρ).trans (C.union_agrees p i _ fits).symm

theorem elementary {r} (p : HF.Formula r) (ρ : Fin r → C.W) :
    Eval Eq C.mem (fun _ => True) p ρ ↔ Eval Eq C.mem (fun _ => True) p (C.shift ∘ ρ) := by
  obtain ⟨i,hi⟩ := C.common ρ
  rw [C.reflect p i ρ hi, C.reflect p (i+1) (C.shift ∘ ρ) (fun k => C.into _ (hi k))]
  exact C.stage_elementary i p _ hi

private theorem law (a : PureZFCore.Axiom) : PureZFCore.Law Eq m (fun _ => True) a :=
  (PureZFCore.sentence_spec _ _ _ a _).mp (C.ambient.core a)

theorem nontrivial : ∃ x, C.shift x ≠ x := by
  refine ⟨⟨C.level,1,C.higher⟩, fun h => ?_⟩
  have e : j C.level = C.level := congrArg Subtype.val h
  have self : m C.level C.level := by simpa [e] using C.higher
  obtain ⟨b,_,hb⟩ := C.law .pairing C.level trivial C.level trivial
  obtain ⟨x,hx,hmin⟩ := C.least b ⟨C.level, (hb _ trivial).mpr (Or.inl rfl)⟩
  have xx : x = C.level := ((hb x trivial).mp hx).elim id id
  exact hmin x hx (C.rank_mem (xx.symm ▸ self))

theorem core (a : PureZFCore.Axiom) :
    Eval Eq C.mem (fun _ => True) (PureZFCore.sentence a) Fin.elim0 := by
  apply (C.truth _ _).mpr
  apply (PureZFCore.sentence_spec _ _ _ a _).mpr
  cases a with
  | extensionality =>
    intro x hx y hy e
    apply C.law .extensionality x trivial y trivial
    intro z _
    exact ⟨fun h => (e z (C.below_live hx h)).mp h, fun h => (e z (C.below_live hy h)).mpr h⟩
  | pairing =>
    rintro x ⟨i,hi⟩ y ⟨k,hk⟩
    obtain ⟨p,_,hp⟩ := C.law .pairing x trivial y trivial
    refine ⟨p, ⟨max i k + 1, C.subsets_cut _ (C.higher_stage (max i k)) ?_⟩, fun z _ => hp z trivial⟩
    intro z hz
    rcases (hp z trivial).mp hz with rfl | rfl
    · exact C.nested (Nat.le_max_left i k) hi
    · exact C.nested (Nat.le_max_right i k) hk
  | union =>
    rintro x ⟨i,hi⟩
    obtain ⟨u,_,hu⟩ := C.law .union x trivial
    refine ⟨u, ⟨i+1,C.subsets_cut _ (C.higher_stage i) ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨v,_,hv,hzv⟩ := (hu z trivial).mp hz
      exact C.transitive_cut i (C.transitive_cut i hi hv) hzv
    · intro z _
      apply (hu z trivial).trans
      exact ⟨fun ⟨v,_,hv,hz⟩ => ⟨v,⟨i,C.transitive_cut i hi hv⟩,hv,hz⟩,
        fun ⟨v,_,hv,hz⟩ => ⟨v,trivial,hv,hz⟩⟩
  | powerSet =>
    rintro x ⟨i,hi⟩
    obtain ⟨p,_,hp⟩ := C.law .powerSet x trivial
    refine ⟨p, ⟨i+1,C.subsets_cut _ (C.higher_stage i) ?_⟩, ?_⟩
    · intro z hz
      exact C.subsets_cut i hi (fun t => (hp z trivial).mp hz t trivial)
    · intro z hz
      apply (hp z trivial).trans
      exact ⟨fun h v _ => h v trivial, fun h v _ hv => h v (C.below_live hz hv) hv⟩
  | infinity =>
    obtain ⟨i,hi,⟨z,hz,empty⟩,succ⟩ := C.infinity
    have liveI : C.live i := ⟨0,hi⟩
    refine ⟨i,liveI,⟨z,C.below_live liveI hz,hz,fun y _ => empty y⟩,?_⟩
    intro x _ hx
    obtain ⟨y,hy,hs⟩ := succ x hx
    exact ⟨y,C.below_live liveI hy,hy,fun z _ => hs z⟩
  | foundation =>
    rintro x hx ⟨z,_,hz⟩
    obtain ⟨y,_,hy,h⟩ := C.law .foundation x trivial ⟨z,trivial,hz⟩
    exact ⟨y,C.below_live hx hy,hy,fun t _ => h t trivial⟩

private theorem fitWith {r} (ρ : Fin r → C.W) (x : C.W) :
    ∃ i, (∀ k, C.cut i (ρ k).val) ∧ C.cut i x.val := by
  obtain ⟨k,hk⟩ := C.common ρ
  obtain ⟨l,hl⟩ := x.property
  exact ⟨max k l,fun a => C.nested (Nat.le_max_left ..) (hk a),C.nested (Nat.le_max_right ..) hl⟩

theorem separation {r} (p : HF.Formula (r+1)) (ρ : Fin r → C.W) (x : C.W) :
    ∃ b, ∀ y, C.mem y b ↔ C.mem y x ∧ Eval Eq C.mem (fun _ => True) p (Fin.cases y ρ) := by
  obtain ⟨i, hi, hx⟩ := C.fitWith ρ x
  let vs : Fin (r+1) → Fin (r+2) := Fin.cases 0 (fun k => k.succ.succ)
  let η : Fin (r+1) → V := Fin.cases (C.stage i) (Subtype.val ∘ ρ)
  obtain ⟨b,hb⟩ := C.ambient.separation (Relativize.rel p 1 vs) η x.val
  refine ⟨⟨b,C.subset_live x.property (fun z h => ((hb z).mp h).1)⟩,fun y => ?_⟩
  apply (hb y.val).trans
  apply and_congr_right
  intro hy
  rw [Relativize.rel_spec _ _ _ _ (fun _ _ => trivial),
    C.reflect p i (Fin.cases y ρ) (Fin.cases (C.transitive_cut _ hx hy) hi)]
  have e : Fin.cases y.val η ∘ vs = Subtype.val ∘ Fin.cases y ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e]
  rfl

theorem collection {r} (p : HF.Formula (r+2)) (x : C.W) (ρ : Fin r → C.W)
    (tot : ∀ y, C.mem y x → ∃ z, Eval Eq C.mem (fun _ => True) p (Fin.cases z (Fin.cases y ρ))) :
    ∃ b, ∀ y, C.mem y x → ∃ z, C.mem z b ∧
      Eval Eq C.mem (fun _ => True) p (Fin.cases z (Fin.cases y ρ)) := by
  obtain ⟨i, hi, hx⟩ := C.fitWith ρ x
  refine ⟨⟨C.stage i,i+1,C.higher_stage i⟩,?_⟩
  intro y hy
  have fits : ∀ k, C.cut i ((Fin.cases y ρ : Fin (r+1) → C.W) k).val :=
    Fin.cases (C.transitive_cut _ hx hy) hi
  obtain ⟨z,hz⟩ := tot y hy
  have no : ¬Eval Eq C.mem (fun _ => True) (.all (.imp p .bot)) (Fin.cases y ρ) :=
    fun h => h z trivial hz
  have low := mt (C.reflect _ i _ fits).mpr no
  simp only [Eval, not_forall, not_false_eq_true, exists_prop, and_true] at low
  obtain ⟨u,hu,hp⟩ := low
  refine ⟨⟨u,i,hu⟩,hu,(C.reflect p i _ (Fin.cases hu fits)).mpr ?_⟩
  rw [push]
  exact hp

private theorem term (t : Term) (ρ : ℕ → C.W) :
    (t.eval C.shift ρ).val = t.eval j (Subtype.val ∘ ρ) := by
  induction t with
  | var => rfl
  | appJ t ih => exact congrArg j ih

private theorem assigned (ρ : ℕ → C.W) (a : ℕ) (x : C.W) :
    Subtype.val ∘ assign ρ a x = assign (Subtype.val ∘ ρ) a x.val := by
  funext k
  simp only [assign, Function.comp_apply]
  split <;> rfl

/-- Bounded formulas with j are absolute since W is transitive and closed
under j. No common stage for the entire environment is necessary. -/
theorem bounded_truth (p : Bounded) (ρ : ℕ → C.W) :
    p.Holds C.mem C.shift ρ ↔ p.Holds m j (Subtype.val ∘ ρ) := by
  induction p generalizing ρ with
  | eq t u =>
    simp only [Bounded.Holds, ← term, Subtype.val_inj]
  | mem t u =>
    simp only [Bounded.Holds, ← term]
    rfl
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => exact or_congr (ih ρ) (jh ρ)
  | exMem a t p ih =>
    have step (x : C.W) := ih (assign ρ a x)
    simp only [assigned] at step
    simp only [Bounded.Holds, ← term]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x.val,hx,(step x).mp h⟩
    · rintro ⟨x,hx,h⟩
      let y : C.W := ⟨x,C.below_live (t.eval C.shift ρ).property hx⟩
      exact ⟨y,hx,(step y).mpr h⟩
  | allMem a t p ih =>
    have step (x : C.W) := ih (assign ρ a x)
    simp only [assigned] at step
    simp only [Bounded.Holds, ← term]
    constructor
    · intro h x hx
      let y : C.W := ⟨x,C.below_live (t.eval C.shift ρ).property hx⟩
      exact (step y).mp (h y hx)
    · intro h x hx
      exact (step x).mpr (h x.val hx)

theorem boundedSeparation : BoundedSeparation C.mem C.shift := by
  intro p ρ x
  obtain ⟨b,hb⟩ := C.ambient.boundedSeparation p (Subtype.val ∘ ρ) x.val
  refine ⟨⟨b,C.subset_live x.property (fun z h => ((hb z).mp h).1)⟩,fun y => ?_⟩
  rw [bounded_truth, assigned]
  exact hb y.val

/-- The cofinal cut still satisfies every schema of ZF + WA₀. -/
theorem wholeness : SatisfiesZFWA0 C.mem C.shift where
  core := C.core
  separation := C.separation
  collection := C.collection
  moves := C.nontrivial
  elementary := C.elementary
  boundedSeparation := C.boundedSeparation

end CriticalRank
end WA0Beeper.Choice
