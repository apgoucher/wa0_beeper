import WA0Beeper.Theory.VonNeumannArithmetic

/-!
# Natural numbers in a model of set theory

Separate the intersection of all inductive sets from one instance of
Infinity. Induction holds for every pure formula with parameters. No
external well-foundedness of the model's membership relation is used.
-/

namespace WA0Beeper.Theory

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The least inductive set, with its internally valid induction scheme. -/
structure Omega (m : V → V → Prop) where
  omegaSet : V
  zero : V
  succ : V → V
  omegaMembers : ∀ x, m x omegaSet ↔ Number m x
  empty : Empty m zero
  successor : ∀ x, Succ m x (succ x)
  zero_mem : m zero omegaSet
  succ_mem : ∀ x, m x omegaSet → m (succ x) omegaSet
  predecessor : ∀ x, m x omegaSet → x = zero ∨ ∃ y, m y omegaSet ∧ x = succ y
  covered : ∀ i, m i omegaSet → ∀ x, m x i → m x omegaSet
  transitive : ∀ i, m i omegaSet → ∀ x y, m x y → m y i → m x i
  induct : ∀ {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (P : V → Prop),
    (∀ x, Holds m φ (Fin.cases x ρ) ↔ P x) →
    P zero → (∀ x, m x omegaSet → P x → P (succ x)) → ∀ i, m i omegaSet → P i
  asymmetric : ∀ x y, m x y → ¬ m y x

namespace Omega

variable (O : Omega m)

/-- The external type of elements in the model's ω. -/
abbrev Elem := {x : V // m x O.omegaSet}

def z : O.Elem := ⟨O.zero, O.zero_mem⟩

def next (x : O.Elem) : O.Elem := ⟨O.succ x.val, O.succ_mem _ x.property⟩

theorem cases (x : O.Elem) : x = O.z ∨ ∃ y : O.Elem, x = O.next y := by
  rcases O.predecessor x.val x.property with h | ⟨y,hy,h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨⟨y,hy⟩, Subtype.ext h⟩

theorem next_ne_zero (x : O.Elem) : O.next x ≠ O.z := by
  intro h
  have hx : m x.val (O.next x).val := (O.successor _ _).mpr (Or.inr rfl)
  rw [h] at hx
  exact O.empty _ hx

theorem next_injective : Function.Injective O.next := by
  intro x y h
  have hx : m x.val (O.next x).val := (O.successor _ _).mpr (Or.inr rfl)
  have hy : m y.val (O.next y).val := (O.successor _ _).mpr (Or.inr rfl)
  rw [h] at hx
  rw [← h] at hy
  rcases (O.successor _ _).mp hx with xy | eq
  · rcases (O.successor _ _).mp hy with yx | eq
    · exact (O.asymmetric _ _ xy yx).elim
    · exact Subtype.ext eq.symm
  · exact Subtype.ext eq

end Omega

namespace Omega

variable (h : SatisfiesZFWA0 m j)

include h

private theorem core (a : PureZFCore.Axiom) :
    PureZFCore.Law Eq m (fun _ => True) a :=
  (PureZFCore.sentence_spec Eq m (fun _ => True) a Fin.elim0).mp (h.core a)

private theorem extensional {x y : V} (same : ∀ t, m t x ↔ m t y) : x = y :=
  core h .extensionality x trivial y trivial (fun t _ => same t)

private theorem pair (x y : V) : ∃ p, Doubleton m x y p := by
  obtain ⟨p,_,hp⟩ := core h .pairing x trivial y trivial
  exact ⟨p,fun t => hp t trivial⟩

/-- Pairing gives {x,{x}}, whose union is the ordinal successor of x. -/
private theorem successor_exists (x : V) : ∃ y, Succ m x y := by
  obtain ⟨s,hs⟩ := pair h x x
  obtain ⟨p,hp⟩ := pair h x s
  obtain ⟨y,_,hy⟩ := core h .union p trivial
  refine ⟨y,fun u => ?_⟩
  refine Iff.trans (hy u trivial) ?_
  constructor
  · rintro ⟨v,_,hv,hu⟩
    rcases (hp v).mp hv with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr (((hs u).mp hu).elim id id)
  · rintro (hu|rfl)
    · exact ⟨x,trivial,(hp x).mpr (Or.inl rfl),hu⟩
    · exact ⟨s,trivial,(hp s).mpr (Or.inr rfl),(hs _).mpr (Or.inl rfl)⟩

private theorem no_cycles (x y : V) (xy : m x y) : ¬ m y x := by
  intro yx
  obtain ⟨p,hp⟩ := pair h x y
  have xp := (hp x).mpr (Or.inl rfl)
  have yp := (hp y).mpr (Or.inr rfl)
  obtain ⟨z,_,hz,least⟩ := core h .foundation p trivial ⟨x,trivial,xp⟩
  rcases (hp z).mp hz with rfl | rfl
  · exact least _ trivial yp yx
  · exact least _ trivial xp xy

private theorem exists_omega : ∃ w, ∀ x, m x w ↔ Number m x := by
  obtain ⟨i,_,⟨z,_,hz,he⟩,hs⟩ := core h .infinity
  have hi : InductiveSet m i := by
    refine ⟨⟨z,fun x => he x trivial,hz⟩,fun x hx => ?_⟩
    obtain ⟨y,_,hy,hy'⟩ := hs x trivial hx
    exact ⟨y,fun t => hy' t trivial,hy⟩
  obtain ⟨w,hw⟩ := h.separation (n := 0) (number 0) Fin.elim0 i
  refine ⟨w,fun x => ?_⟩
  have e : Holds m (number (0 : Fin 1)) (Fin.cases x Fin.elim0) ↔ Number m x :=
    eval_number m _ _
  exact (hw x).trans ((and_congr Iff.rfl e).trans ⟨And.right, fun a => ⟨a i hi,a⟩⟩)

/-- Separation gives the subset of ω satisfying the induction formula.
If it is inductive it must already contain all of ω. -/
private theorem induction_of_separation {w z : V} {s : V → V}
    (hw : ∀ x, m x w ↔ Number m x)
    (he : Empty m z) (hs : ∀ x, Succ m x (s x))
    (hz : m z w) (hnext : ∀ x, m x w → m (s x) w)
    {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (P : V → Prop)
    (spec : ∀ x, Holds m φ (Fin.cases x ρ) ↔ P x)
    (base : P z) (step : ∀ x, m x w → P x → P (s x)) :
    ∀ i, m i w → P i := by
  obtain ⟨a,ha⟩ := h.separation φ ρ w
  have mem (x : V) : m x a ↔ m x w ∧ P x := (ha x).trans (and_congr Iff.rfl (spec x))
  have ind : InductiveSet m a := by
    refine ⟨⟨z,he,(mem _).mpr ⟨hz,base⟩⟩,fun x hx => ?_⟩
    obtain ⟨hx,hp⟩ := (mem x).mp hx
    exact ⟨s x,hs x,(mem _).mpr ⟨hnext x hx,step x hx hp⟩⟩
  exact fun i hi => ((mem i).mp ((hw i).mp hi a ind)).2

private theorem exists_data : Nonempty (Omega m) := by
  obtain ⟨w,hw⟩ := exists_omega h
  obtain ⟨_,_,⟨z,_,_,he'⟩,_⟩ := core h .infinity
  have he : Empty m z := fun u => he' u trivial
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (successor_exists h)
  have hz : m z w := by
    apply (hw z).mpr
    intro a ha
    obtain ⟨t,ht,hmem⟩ := ha.1
    have eq : t = z := extensional h (fun u => iff_of_false (ht u) (he u))
    exact eq ▸ hmem
  have hnext (x : V) (hx : m x w) : m (s x) w := by
    apply (hw _).mpr
    intro a ha
    obtain ⟨t,ht,hmem⟩ := ha.2 x ((hw _).mp hx a ha)
    have eq : t = s x := extensional h (fun u => (ht u).trans (hs x u).symm)
    exact eq ▸ hmem
  refine ⟨⟨w,z,s,hw,he,hs,hz,hnext,?_,?_,?_,
    induction_of_separation h hw he hs hz hnext,no_cycles h⟩⟩
  · -- Every nonzero member of ω has a predecessor in ω.
    let φ : HF.Formula 3 :=
      orF (.eq 0 1) (ex (andF (.mem 0 3) (VonNeumannArithmetic.successor 0 1)))
    refine induction_of_separation h hw he hs hz hnext φ (SetArithmetic.two z w)
      (fun x => x = z ∨ ∃ y, m y w ∧ x = s y) ?_ (Or.inl rfl)
      (fun x hx _ => Or.inr ⟨x,hx,rfl⟩)
    intro x
    simp only [φ, eval_or, eval_eq, eval_ex, eval_and, eval_mem, eval_succ]
    change (x = z ∨ ∃ y, m y w ∧ Succ m y x) ↔ _
    apply or_congr Iff.rfl
    apply exists_congr
    intro y
    apply and_congr Iff.rfl
    exact ⟨fun hy => extensional h (fun t => (hy t).trans (hs y t).symm),fun e => e ▸ hs y⟩
  · -- Every member of an internal natural number also belongs to ω.
    let φ : HF.Formula 2 := .all (.imp (.mem 0 1) (.mem 0 2))
    refine induction_of_separation h hw he hs hz hnext φ (fun _ => w)
      (fun i => ∀ x, m x i → m x w) ?_ (fun x hx => (he x hx).elim) ?_
    · intro i
      exact eval_all m _ _
    · intro i hi ih x hx
      rcases (hs i x).mp hx with hxi|rfl
      · exact ih _ hxi
      · exact hi
  · -- Each internal natural is transitive.
    let φ : HF.Formula 1 := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 2) (.mem 1 2))))
    refine induction_of_separation h hw he hs hz hnext φ Fin.elim0
      (fun i => ∀ x y, m x y → m y i → m x i) ?_ (fun _ y _ hy => (he y hy).elim) ?_
    · intro i
      simp only [φ, eval_all, eval_imp, eval_mem]
      rfl
    · intro i _ ih x y hxy hy
      apply (hs i x).mpr
      apply Or.inl
      rcases (hs i y).mp hy with hyi|rfl
      · exact ih x y hxy hyi
      · exact hxy

end Omega

/-- Extract ω and its induction principle in any model of ZF + WA₀.
Only the pure core and pure Separation were used. -/
noncomputable def omegaOfZF (h : SatisfiesZFWA0 m j) : Omega m :=
  Classical.choice (Omega.exists_data h)

end WA0Beeper.Theory
