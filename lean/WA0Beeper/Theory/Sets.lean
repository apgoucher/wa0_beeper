import WA0Beeper.Theory.Omega

/-!
# Pairs and graphs in a model of ZF + WA₀

Both internal recursion and the embedding and forcing arguments need a
single set containing the ordered pairs from two given sets. Two power
sets of their union suffice. Separation then selects the desired graph.
-/

namespace WA0Beeper.Theory
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds)
variable {V : Type} {m : V → V → Prop} {j : V → V}

theorem Omega.ordered_injective {x y u v t : V} (a : Ordered m x y t) (b : Ordered m u v t) :
    x = u ∧ y = v := Ordered.injective a b

theorem Omega.doubleton (h : SatisfiesZFWA0 m j) (x y : V) : ∃ t, Doubleton m x y t := by
  obtain ⟨t,_,ht⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .pairing) x trivial y trivial
  exact ⟨t,fun z => ht z trivial⟩

namespace Sets

theorem power (h : SatisfiesZFWA0 m j) (x : V) : ∃ p, ∀ y, m y p ↔ ∀ z, m z y → m z x := by
  obtain ⟨p,_,hp⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .powerSet) x trivial
  exact ⟨p,fun y => (hp y trivial).trans ⟨fun h z => h z trivial,fun h z _ => h z⟩⟩

theorem unionSet (h : SatisfiesZFWA0 m j) (a : V) :
    ∃ b, ∀ x, m x b ↔ ∃ y, m y a ∧ m x y := by
  have ax := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .union)
  obtain ⟨b,_,hb⟩ := ax a trivial
  refine ⟨b,fun x => Iff.trans (hb x trivial) ?_⟩
  exact ⟨fun ⟨y,_,hy,hx⟩ => ⟨y,hy,hx⟩,fun ⟨y,hy,hx⟩ => ⟨y,trivial,hy,hx⟩⟩

theorem orderedPair (h : SatisfiesZFWA0 m j) (x y : V) : ∃ t, Ordered m x y t := by
  obtain ⟨s,hs⟩ := Omega.doubleton h x x
  obtain ⟨r,hr⟩ := Omega.doubleton h x y
  obtain ⟨t,ht⟩ := Omega.doubleton h s r
  exact ⟨t,s,r,hs,hr,ht⟩

theorem adjoin (h : SatisfiesZFWA0 m j) (a x : V) :
    ∃ b, ∀ z, m z b ↔ m z a ∨ z = x := by
  obtain ⟨s,hs⟩ := Omega.doubleton h x x
  obtain ⟨p,hp⟩ := Omega.doubleton h a s
  obtain ⟨b,hb⟩ := unionSet h p
  refine ⟨b,fun z => (hb _).trans ?_⟩
  constructor
  · rintro ⟨v,hv,hz⟩
    rcases (hp v).mp hv with rfl|rfl
    · exact Or.inl hz
    · exact Or.inr (((hs z).mp hz).elim id id)
  · rintro (hz|rfl)
    · exact ⟨a,(hp a).mpr (Or.inl rfl),hz⟩
    · exact ⟨s,(hp s).mpr (Or.inr rfl),(hs _).mpr (Or.inl rfl)⟩

theorem extendGraph (h : SatisfiesZFWA0 m j) (g x v : V) :
    ∃ f, ∀ y w, Entry m f y w ↔ Entry m g y w ∨ (y = x ∧ w = v) := by
  obtain ⟨p,hp⟩ := orderedPair h x v
  obtain ⟨f,hf⟩ := adjoin h g p
  refine ⟨f,fun y w => ?_⟩
  constructor
  · rintro ⟨t,ht,hm⟩
    rcases (hf t).mp hm with old | rfl
    · exact Or.inl ⟨t,ht,old⟩
    · exact Or.inr (Ordered.injective ht hp)
  · rintro (⟨t,ht,hm⟩|⟨rfl,rfl⟩)
    · exact ⟨t,ht,(hf t).mpr (.inl hm)⟩
    · exact ⟨p,hp,(hf p).mpr (.inr rfl)⟩

theorem pairBound (h : SatisfiesZFWA0 m j) (s t : V) :
    ∃ b, ∀ i y, m i s → m y t → ∃ w, Ordered m i y w ∧ m w b := by
  obtain ⟨d,hd⟩ := Omega.doubleton h s t
  obtain ⟨u,hu⟩ := unionSet h d
  obtain ⟨a,ha⟩ := power h u
  obtain ⟨b,hb⟩ := power h a
  refine ⟨b,fun i y hi hy => ?_⟩
  have iu := (hu i).mpr ⟨s,(hd _).mpr (.inl rfl),hi⟩
  have yu := (hu y).mpr ⟨t,(hd _).mpr (.inr rfl),hy⟩
  obtain ⟨w,r,q,hr,hq,hw⟩ := orderedPair h i y
  refine ⟨w,⟨r,q,hr,hq,hw⟩,(hb w).mpr ?_⟩
  intro v hv
  apply (ha v).mpr
  intro x hx
  rcases (hw _).mp hv with rfl|rfl
  · exact (((hr _).mp hx).elim id id).symm ▸ iu
  · exact ((hq _).mp hx).elim (fun e => e.symm ▸ iu) (fun e => e.symm ▸ yu)

def env {n} (i y w t s : V) (ρ : Fin n → V) : Fin (n+5) → V :=
  Fin.cases i (Fin.cases y (Fin.cases w (Fin.cases t (Fin.cases s ρ))))

/-- Separation on a set containing all pairs from t × s. -/
theorem graph (h : SatisfiesZFWA0 m j) (t s : V) {n : Nat}
    (q : HF.Formula (n+5)) (ρ : Fin n → V) (P : V → V → Prop)
    (spec : ∀ i y w, Holds m q (env i y w t s ρ) ↔ P i y) :
    ∃ g, ∀ i y, Entry m g i y ↔ m i t ∧ m y s ∧ P i y := by
  obtain ⟨b,hb⟩ := pairBound h t s
  let p : HF.Formula (n+3) := ex (ex (andF (.mem 0 3) (andF (.mem 1 4)
    (andF (ordered 0 1 2) q))))
  obtain ⟨g,hg⟩ := h.separation p (Fin.cases t (Fin.cases s ρ)) b
  have mem (w : V) : m w g ↔ m w b ∧ ∃ y i, m i t ∧ m y s ∧ Ordered m i y w ∧ P i y := by
    apply (hg _).trans
    apply and_congr Iff.rfl
    simp only [p,eval_ex,eval_and,eval_mem,eval_ordered]
    apply exists_congr
    intro y
    apply exists_congr
    intro i
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (spec i y w)))
  refine ⟨g,fun i y => ?_⟩
  constructor
  · rintro ⟨w,p,inside⟩
    obtain ⟨_,v,k,hk,hv,p',rel⟩ := (mem w).mp inside
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective p p'
    exact ⟨hk,hv,rel⟩
  · rintro ⟨hi,hy,rel⟩
    obtain ⟨w,p,hw⟩ := hb i y hi hy
    exact ⟨w,p,(mem w).mpr ⟨hw,y,i,hi,hy,p,rel⟩⟩

end Sets
end WA0Beeper.Theory
