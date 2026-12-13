import WA0Beeper.Choice.RegularUnion

/-!
# Rows of a term condition

A row is a pair of pairs ((σ,i),(y,a)). Its four coordinates are
recoverable in the pure membership language. Forming such rows from a
bounded level costs only a fixed finite increase in rank.
-/

namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds)

variable {V : Type} {m : V → V → Prop} {j : V → V} {H : Hierarchy m}
  {θ α β x y z w σ i a : V} (h : SatisfiesZFWA0 m j)

namespace SetForcing.Term

def Row (m : V → V → Prop) (w σ i y a : V) : Prop :=
  ∃ b c, Ordered m σ i b ∧ Ordered m y a c ∧ Ordered m b c w

def Has (m : V → V → Prop) (p σ i y a : V) : Prop :=
  ∃ w, m w p ∧ Row m w σ i y a

def rowF {n} (w σ i y a : Fin n) : HF.Formula n :=
  ex (ex (andF (ordered σ.succ.succ i.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))))

def hasF {n} (p σ i y a : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 p.succ) (rowF 0 σ.succ i.succ y.succ a.succ))

theorem eval_row (m : V → V → Prop) {n} (w σ i y a : Fin n) (η : Fin n → V) :
    Holds m (rowF w σ i y a) η ↔ Row m (η w) (η σ) (η i) (η y) (η a) := by
  simp only [rowF,eval_ex,eval_and,eval_ordered,Fin.cases_succ,Fin.cases_zero]
  rfl

theorem eval_has (m : V → V → Prop) {n} (p σ i y a : Fin n) (η : Fin n → V) :
    Holds m (hasF p σ i y a) η ↔ Has m (η p) (η σ) (η i) (η y) (η a) := by
  simp only [hasF,eval_ex,eval_and,eval_mem,eval_row,Fin.cases_succ,Fin.cases_zero]
  rfl

theorem Row.injective {τ k z b : V} (hw : Row m w σ i y a) (hw' : Row m w τ k z b) :
    σ = τ ∧ i = k ∧ y = z ∧ a = b := by
  obtain ⟨l,r,hl,hr,e⟩ := hw
  obtain ⟨l',r',hl',hr',e'⟩ := hw'
  obtain ⟨rfl,rfl⟩ := Omega.ordered_injective e e'
  obtain ⟨u,v⟩ := Omega.ordered_injective hl hl'
  exact ⟨u,v,Omega.ordered_injective hr hr'⟩

include h in
theorem row_exists (σ i y a : V) : ∃ w, Row m w σ i y a := by
  obtain ⟨b,hb⟩ := Theory.Sets.orderedPair h σ i
  obtain ⟨c,hc⟩ := Theory.Sets.orderedPair h y a
  obtain ⟨w,hw⟩ := Theory.Sets.orderedPair h b c
  exact ⟨w,b,c,hb,hc,hw⟩

end SetForcing.Term

namespace Hierarchy
variable (H : Hierarchy m)

theorem down (hx : m x (H.level θ)) (hy : m y x) : m y (H.level θ) :=
  (H.level_spec ..).mpr (H.trans (H.lower hy) ((H.level_spec ..).mp hx))

theorem level_mono (lt : m α β) (hx : m x (H.level α)) : m x (H.level β) :=
  (H.level_spec ..).mpr (H.trans ((H.level_spec ..).mp hx) (H.lower lt))

theorem subset_level (lt : m α β) (sub : ∀ y, m y x → m y (H.level α)) : m x (H.level β) :=
  (H.level_spec ..).mpr (H.subset sub (by rw [H.rank_level]; exact H.lower lt))

theorem pair_level (lt : m α β) (hx : m x (H.level α)) (hy : m y (H.level α))
    (p : Doubleton m x y z) : m z (H.level β) := by
  refine H.subset_level lt fun t ht => ?_
  rcases (p _).mp ht with rfl|rfl
  · exact hx
  · exact hy

theorem ordered_down (o : Ordered m x y z) (low : m z (H.level θ)) :
    m x (H.level θ) ∧ m y (H.level θ) := by
  obtain ⟨_,t,_,ht,hz⟩ := o
  have l := H.down low ((hz t).mpr (.inr rfl))
  exact ⟨H.down l ((ht x).mpr (.inl rfl)),H.down l ((ht y).mpr (.inr rfl))⟩

end Hierarchy

namespace Regular
variable (reg : Regular H θ)
include reg

theorem ordered_bound (lt : m β θ) :
    ∃ γ, m γ θ ∧ ∀ x y z, Ordered m x y z → m x (H.level β) → m y (H.level β) →
      m z (H.level γ) := by
  obtain ⟨a,u,v⟩ := reg.limit _ lt
  obtain ⟨b,w,k⟩ := reg.limit _ v
  refine ⟨b,k,?_⟩
  rintro x y z ⟨s,t,hs,ht,hz⟩ hx hy
  exact H.pair_level w (H.pair_level u hx hx hs) (H.pair_level u hx hy ht) hz

include h

theorem rank_lt (hx : m x (H.level θ)) : m (H.rank x) θ := by
  have l := (H.level_spec ..).mp hx
  rwa [reg.rank_eq h] at l

theorem level_bound (hx : m x (H.level θ)) :
    ∃ β, m β θ ∧ m x (H.level β) := by
  obtain ⟨β,u,v⟩ := reg.limit _ (reg.rank_lt h hx)
  have f : H.rank β = β := H.ordinal (x := θ) (by rwa [reg.rank_eq h])
  exact ⟨β,v,(H.level_spec ..).mpr (by rwa [f])⟩

theorem bound_two (hx : m x (H.level θ)) (hy : m y (H.level θ)) :
    ∃ β, m β θ ∧ m x (H.level β) ∧ m y (H.level β) := by
  obtain ⟨a,ha,xa⟩ := reg.level_bound h hx
  obtain ⟨b,hb,yb⟩ := reg.level_bound h hy
  rcases IsOrdinal.compare h (reg.ord.descend ha) (reg.ord.descend hb) with ab|rfl|ba
  · exact ⟨b,hb,H.level_mono ab xa,yb⟩
  · exact ⟨a,ha,xa,yb⟩
  · exact ⟨a,ha,xa,H.level_mono ba yb⟩

theorem union_low (hx : m x (H.level θ)) (hy : m y (H.level θ))
    (sub : ∀ t, m t z → m t x ∨ m t y) : m z (H.level θ) := by
  obtain ⟨_,lt,u,v⟩ := reg.bound_two h hx hy
  exact H.subset_level lt fun t ht => (sub t ht).elim (H.down u) (H.down v)

theorem pair_low (hx : m x (H.level θ)) (hy : m y (H.level θ))
    (p : Doubleton m x y z) : m z (H.level θ) := by
  obtain ⟨_,lt,u,v⟩ := reg.bound_two h hx hy
  exact H.pair_level lt u v p

theorem ordered_low (hx : m x (H.level θ)) (hy : m y (H.level θ))
    (o : Ordered m x y z) : m z (H.level θ) := by
  obtain ⟨s,t,hs,ht,hz⟩ := o
  exact reg.pair_low h (reg.pair_low h hx hx hs) (reg.pair_low h hx hy ht) hz

end Regular

namespace SetForcing.Term

theorem Row.down (hw : Row m w σ i y a) (low : m w (H.level θ)) :
    m σ (H.level θ) ∧ m i (H.level θ) ∧ m y (H.level θ) ∧ m a (H.level θ) := by
  obtain ⟨b,c,hb,hc,e⟩ := hw
  obtain ⟨bl,cl⟩ := H.ordered_down e low
  obtain ⟨s,t⟩ := H.ordered_down hb bl
  exact ⟨s,t,H.ordered_down hc cl⟩

include h in
theorem Row.low (hw : Row m w σ i y a) (reg : WA0Beeper.Choice.Regular H θ)
    (hσ : m σ (H.level θ)) (hi : m i (H.level θ)) (hy : m y (H.level θ))
    (ha : m a (H.level θ)) : m w (H.level θ) := by
  obtain ⟨b,c,hb,hc,e⟩ := hw
  exact reg.ordered_low h (reg.ordered_low h hσ hi hb) (reg.ordered_low h hy ha hc) e

theorem row_bound (reg : WA0Beeper.Choice.Regular H θ) (lt : m β θ) :
    ∃ γ, m γ θ ∧ ∀ w σ i y a, Row m w σ i y a →
      m σ (H.level β) → m i (H.level β) → m y (H.level β) → m a (H.level β) →
        m w (H.level γ) := by
  obtain ⟨u,us,low⟩ := reg.ordered_bound lt
  obtain ⟨v,vs,bound⟩ := reg.ordered_bound us
  refine ⟨v,vs,?_⟩
  rintro w σ i y a ⟨b,c,hb,hc,e⟩ lσ li ly la
  exact bound b c w e (low σ i b hb lσ li) (low y a c hc ly la)

end SetForcing.Term
end WA0Beeper.Choice
