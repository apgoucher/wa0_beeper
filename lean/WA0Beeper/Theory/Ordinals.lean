import WA0Beeper.Theory.Omega

/-!
# Ordinals inside a model

An ordinal is a transitive set of transitive sets. The comparison proof
uses Foundation on sets obtained by pure Separation. There is no assumption
that the membership relation is well-founded in Lean.
-/

namespace WA0Beeper.Theory
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds)

variable {V : Type} (m : V → V → Prop)

def TransitiveSet (a : V) := ∀ x, m x a → ∀ y, m y x → m y a
def IsOrdinal (a : V) := TransitiveSet m a ∧ ∀ x, m x a → TransitiveSet m x

def transitiveFormula {n} (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (.all (.imp (.mem 0 1) (.mem 0 a.succ.succ))))

def ordinalFormula {n} (a : Fin n) : HF.Formula n :=
  andF (transitiveFormula a) (.all (.imp (.mem 0 a.succ) (transitiveFormula 0)))

theorem eval_transitive {n} (a : Fin n) (ρ : Fin n → V) :
    Holds m (transitiveFormula a) ρ ↔ TransitiveSet m (ρ a) := by
  simp only [transitiveFormula,eval_all,eval_imp,eval_mem,Fin.cases_succ,Fin.cases_zero]
  rfl

theorem eval_ordinal {n} (a : Fin n) (ρ : Fin n → V) :
    Holds m (ordinalFormula a) ρ ↔ IsOrdinal m (ρ a) := by
  simp only [ordinalFormula,eval_and,eval_all,eval_imp,eval_mem,eval_transitive,
    Fin.cases_succ,Fin.cases_zero]
  rfl

variable {m} {j : V → V}

theorem Omega.ordinal (O : Omega m) : IsOrdinal m O.omegaSet :=
  ⟨O.covered, fun _ hx y hy z hz => O.transitive _ hx z y hz hy⟩

namespace IsOrdinal

variable {a b x : V}

theorem descend (ha : IsOrdinal m a) (hx : m x a) : IsOrdinal m x :=
  ⟨ha.2 x hx,fun _ hy => ha.2 _ (ha.1 _ hx _ hy)⟩

private def comparable (m : V → V → Prop) (x : V) :=
  ∀ y, IsOrdinal m y → m x y ∨ x = y ∨ m y x

private def test : HF.Formula 1 :=
  .all (.imp (ordinalFormula 0) (orF (.mem 1 0) (orF (.eq 1 0) (.mem 0 1))))

private theorem test_spec (x : V) :
    Holds m test (fun _ => x) ↔ comparable m x := by
  simp only [test,eval_all,eval_imp,eval_ordinal,eval_or,eval_mem,eval_eq]
  rfl

variable (h : SatisfiesZFWA0 m j)
include h

private theorem firstOutside (b a : V) (bad : ¬∀ t, m t b → m t a) :
    ∃ t, m t b ∧ ¬m t a ∧ ∀ v, m v b → m v t → m v a := by
  obtain ⟨d,hd⟩ := h.separation (n := 1) (.imp (.mem 0 1) .bot) (fun _ => a) b
  have spec (x) : m x d ↔ m x b ∧ ¬m x a := hd x
  obtain ⟨x,hb,hx⟩ : ∃ x, m x b ∧ ¬m x a := by simpa using bad
  have foundation := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
  obtain ⟨t,_,ht,least⟩ := foundation d trivial ⟨x,trivial,(spec _).mpr ⟨hb,hx⟩⟩
  exact ⟨t,((spec _).mp ht).1,((spec _).mp ht).2,fun v hv vt =>
    Classical.byContradiction fun no => least v trivial ((spec _).mpr ⟨hv,no⟩) vt⟩

/-- If all the members of a compare with all ordinals, so does a.
A proper extension b of a has a first point outside a, necessarily a itself. -/
private theorem step (ha : IsOrdinal m a) (ih : ∀ y, m y a → comparable m y) :
    comparable m a := by
  intro b hb
  by_cases ba : m b a
  · exact .inr (.inr ba)
  have sub (y) (hy : m y a) : m y b := by
    rcases ih y hy b hb with lt|eq|gt
    · exact lt
    · exact (ba (eq ▸ hy)).elim
    · exact (ba (ha.1 y hy b gt)).elim
  have ext := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
  by_cases rev : ∀ t, m t b → m t a
  · exact .inr (.inl (ext a trivial b trivial fun z _ => ⟨sub z,rev z⟩))
  obtain ⟨t,ht,outside,minimal⟩ := firstOutside h b a rev
  have eq : a = t := by
    apply ext a trivial t trivial
    intro z _
    refine ⟨fun hz => ?_,fun hz => minimal z (hb.1 _ ht _ hz) hz⟩
    rcases ih z hz t (hb.descend ht) with lt|e|gt
    · exact lt
    · exact (outside (e ▸ hz)).elim
    · exact (outside (ha.1 z hz t gt)).elim
  exact .inl (eq.symm ▸ ht)

/-- A minimal counterexample would have to lie inside a. Transitivity
ensures that all of its elements were tested by the same Separation. -/
theorem compare (ha : IsOrdinal m a) (hb : IsOrdinal m b) :
    m a b ∨ a = b ∨ m b a := by
  refine step h ha ?_ b hb
  intro x hx
  by_contra bad
  obtain ⟨d,hd⟩ := h.separation (n := 0) (.imp test .bot) Fin.elim0 a
  have spec (z) : m z d ↔ m z a ∧ ¬comparable m z := by
    have e : (Fin.cases z Fin.elim0 : Fin 1 → V) = fun _ => z :=
      funext fun i => Fin.cases rfl (fun k => k.elim0) i
    apply (hd z).trans
    rw [e]
    exact and_congr Iff.rfl (not_congr (test_spec _))
  have foundation := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
  obtain ⟨t,_,ht,least⟩ := foundation d trivial ⟨x,trivial,(spec _).mpr ⟨hx,bad⟩⟩
  obtain ⟨ta,fail⟩ := (spec _).mp ht
  exact fail (step h (ha.descend ta) fun v vt => Classical.byContradiction fun no =>
    least v trivial ((spec _).mpr ⟨ha.1 _ ta v vt,no⟩) vt)

/-- Inclusion of ordinals is non-strict comparison. -/
theorem subset_iff (ha : IsOrdinal m a) (hb : IsOrdinal m b) :
    (∀ t, m t a → m t b) ↔ m a b ∨ a = b := by
  constructor
  · intro sub
    rcases compare h ha hb with lt|eq|gt
    · exact .inl lt
    · exact .inr eq
    · exact ((omegaOfZF h).asymmetric _ _ (sub b gt) (sub b gt)).elim
  · rintro (lt|rfl)
    · exact hb.1 _ lt
    · exact fun _ e => e

end IsOrdinal
end WA0Beeper.Theory
