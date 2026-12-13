import WA0Beeper.Choice.QuotientOrder
import WA0Beeper.Choice.StageOrders

/-!
# Directed families selected by a generic filter

A ground graph on pairs (i,p) selects its output whenever i belongs to
the index set and p to the generic. Taking i = p recovers the families
required for overlapping lifts.
-/

namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q R : Order m} {π : Projection P Q} {U : V}

def Selected (G : P.Generic) (X f q : V) : Prop :=
  ∃ i p w, m i X ∧ G.holds p ∧ Ordered m i p w ∧ Entry m f w q

def Mixes (π : Projection P Q) (U : V) : Prop :=
  ∀ X, m X U → ∀ f, Functional m f → ∀ G : P.Generic,
    (∀ q, Selected G X f q → π.ActiveCond G q) →
    (∀ q r, Selected G X f q → Selected G X f r →
      ∃ t, Selected G X f t ∧ π.Extends G t q ∧ π.Extends G t r) →
    ∃ q, π.ActiveCond G q ∧ ∀ r, Selected G X f r → π.Extends G q r

/-- Restrict the graph to R before replacing its input p by the pair
(p,p). The original graph need not be functional outside R. -/
private theorem diagonal (h : SatisfiesZFWA0 m j) (incl : ∀ p, R.Valid p → P.Valid p)
    (f : R.Condition → Q.Condition) (g : V)
    (code : ∀ p : R.Condition, ∀ y, Entry m g p.val y ↔ y = (f p).val) :
    ∃ a, Functional m a ∧ ∀ (F : P.Generic) y, Selected F R.carrier a y ↔
      ∃ p : R.Condition, F.holds p.val ∧ y = (f p).val := by
  obtain ⟨c,tr,pc,qc,_⟩ := Certificate.hull h P.carrier Q.carrier Q.carrier
  obtain ⟨d,td,cd,inner⟩ := Certificate.doublePower h c tr
  obtain ⟨b,_,_,outer⟩ := Certificate.doublePower h d td
  -- The slots are [y,w,p,t,R.carrier,g].
  let φ : HF.Formula 3 := ex (ex (ex (andF (.mem 2 4) (andF (ordered 2 2 1)
    (andF (entry 5 2 0) (ordered 1 0 3))))))
  obtain ⟨a,ha⟩ := h.separation φ (two R.carrier g) b
  have spec (t) : m t a ↔ m t b ∧ ∃ p w y, R.Valid p ∧ Ordered m p p w ∧
      Entry m g p y ∧ Ordered m w y t := by
    apply (ha _).trans
    change (m t b ∧ Holds m φ _) ↔ _
    simp only [φ,eval_ex,eval_and,eval_mem,eval_ordered,eval_entry]
    rfl
  have read {w y} (e : Entry m a w y) :
      ∃ p : R.Condition, Ordered m p.val p.val w ∧ y = (f p).val := by
    obtain ⟨t,o,ht⟩ := e
    obtain ⟨_,p,w',y',hp,u,v,o'⟩ := (spec t).mp ht
    obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective o o'
    exact ⟨⟨p,hp⟩,u,(code ⟨p,hp⟩ _).mp v⟩
  refine ⟨a,?_,fun F y => ?_⟩
  · intro w y z ey ez
    obtain ⟨p,o,rfl⟩ := read ey
    obtain ⟨q,o',rfl⟩ := read ez
    exact congrArg (fun r => (f r).val) (Subtype.ext (Theory.Omega.ordered_injective o o').1)
  constructor
  · rintro ⟨i,r,w,_,hr,o,e⟩
    obtain ⟨p,o',eq⟩ := read e
    exact ⟨p,(Theory.Omega.ordered_injective o o').2 ▸ hr,eq⟩
  · rintro ⟨p,hp,rfl⟩
    have low := tr _ pc _ (incl p.val p.property)
    obtain ⟨w,o,hw⟩ := inner _ _ low low
    obtain ⟨t,u,ht⟩ := outer _ _ hw (cd _ (tr _ qc _ (f p).property))
    exact ⟨p.val,p.val,w,p.property,hp,o,t,u,
      (spec t).mpr ⟨ht,p.val,w,_,p.property,o,(code p _).mpr rfl,u⟩⟩

/-- Directed closure for the ground graph used in a lift. -/
theorem Mixes.filterClosure (mixes : π.Mixes U) (small : m R.carrier U)
    (h : SatisfiesZFWA0 m j) (incl : ∀ p, R.Valid p → P.Valid p) :
    FilterClosure R π := by
  intro F f g code heads directed
  obtain ⟨a,single,selected⟩ := diagonal h incl f g code
  have active (p : R.Condition) (hp : F.holds p.val) : π.ActiveCond F (f p).val :=
    ⟨(f p).property,heads p hp⟩
  have chosen (p : R.Condition) (hp : F.holds p.val) : Selected F R.carrier a (f p).val :=
    (selected F _).mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,low⟩ := mixes _ small a single F (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (selected F y).mp hy
    exact active p hp) (by
    intro y z hy hz
    obtain ⟨p,hp,rfl⟩ := (selected F y).mp hy
    obtain ⟨r,hr,rfl⟩ := (selected F z).mp hz
    obtain ⟨t,ht,tp,tr⟩ := directed p r hp hr
    exact ⟨_,chosen t ht,π.extends_of_below F (active p hp) tp,
      π.extends_of_below F (active r hr) tr⟩)
  exact ⟨q,hq.1,hq.2,fun p hp => low _ (chosen p hp)⟩

end WA0Beeper.Choice.SetForcing.Projection
