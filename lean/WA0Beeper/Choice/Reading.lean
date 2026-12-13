import WA0Beeper.Choice.Distributivity
import WA0Beeper.Choice.QuotientGeneric

/-!
# Reading a family of dense requirements in the quotient

Dependent choice and closure in the projected extension produce a dense
set of simultaneous bounds. The full generic meets this set. Ground
parameters are read through checked names throughout.
-/

namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName Theory
open SetArithmetic (Holds rename holds_rename three)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} (π : Projection P Q) (h : SatisfiesZFWA0 m j)

/-- Every descending sequence in the projected extension of length at
most check(k) has a common extension in the quotient order. -/
def Closed (A : P.Generic) (k : V) : Prop :=
  ∀ U R : Obj h A,
    (∀ y, mem h A y U ↔ ∃ q, π.ActiveCond A q ∧ y = val h A (check h q)) →
    (∀ q r, π.ActiveCond A q → π.ActiveCond A r →
      (Entry (mem h A) R (val h A (check h q)) (val h A (check h r)) ↔ π.Extends A q r)) →
    ∀ d, (mem h A d (val h A (check h k)) ∨ d = val h A (check h k)) →
    ∀ s, Seq (mem h A) s d U →
    (∀ i j x y, mem h A i j → mem h A j d → Entry (mem h A) s i x →
      Entry (mem h A) s j y → Entry (mem h A) R y x) →
    ∃ z, mem h A z U ∧ ∀ i x, mem h A i d → Entry (mem h A) s i x → Entry (mem h A) R z x

theorem checked_ordinal (A : P.Generic) {k : V} (ok : IsOrdinal m k) :
    IsOrdinal (mem h A) (val h A (check h k)) := by
  let C := (atomic_equations h P).checkMap h A
  have tr {a} (ha : TransitiveSet m a) : TransitiveSet (mem h A) (C.send a) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := (C.members trivial x).mp hx
    obtain ⟨v,hv,rfl⟩ := (C.members trivial y).mp hy
    exact C.forward trivial (ha u hu v hv)
  refine ⟨tr ok.1,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (C.members trivial x).mp hx
  exact tr (ok.2 u hu)

/-- The extension can read a ground relation on X × B at checked inputs. -/
theorem checked_relation (A : P.Generic) (X B : V) {n} (φ : HF.Formula (n+2))
    (ξ : Fin n → V) (D : V → V → Prop)
    (spec : ∀ i r, Holds m φ (Fin.cases i (Fin.cases r ξ)) ↔ D i r) :
    ∃ T, ∀ i r, m i X → m r B →
      (Entry (mem h A) T (val h A (check h i)) (val h A (check h r)) ↔ D i r) := by
  obtain ⟨u,tr,lo,hi,_⟩ := Certificate.hull h X B B
  obtain ⟨b,_,_,pairs⟩ := Certificate.doublePower h u tr
  let slots : Fin (n+2) → Fin (n+3) := Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))
  let ψ : HF.Formula (n+1) := ex (ex (andF (ordered 0 1 2) (rename slots φ)))
  obtain ⟨R,hR⟩ := h.separation ψ ξ b
  have rel (t) : m t R ↔ m t b ∧ ∃ r i, Ordered m i r t ∧ D i r := by
    apply (hR t).trans
    apply and_congr Iff.rfl
    change Holds m ψ _ ↔ _
    simp only [ψ,eval_ex,eval_and,eval_ordered,holds_rename]
    apply exists_congr
    intro r
    apply exists_congr
    intro i
    have eq : Fin.cases i (Fin.cases r (Fin.cases t ξ)) ∘ slots =
        Fin.cases i (Fin.cases r ξ) := funext (Fin.cases rfl fun j => Fin.cases rfl (fun _ => rfl) j)
    rw [eq,spec]
    rfl
  let C := (atomic_equations h P).checkMap h A
  refine ⟨C.send R,fun i r hx hy => ?_⟩
  constructor
  · intro e
    obtain ⟨i',r',_,_,a,b,t,o,ht⟩ := C.entry_back (x := C.send i) (y := C.send r)
      (g := R) trivial e
    obtain rfl := C.inj (x := i) trivial trivial a
    obtain rfl := C.inj (x := r) trivial trivial b
    obtain ⟨_,v,w,o',k⟩ := (rel t).mp ht
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact k
  · intro d
    obtain ⟨t,o,ht⟩ := pairs i r (tr X lo _ hx) (tr B hi _ hy)
    exact C.entry_map trivial ⟨t,o,(rel t).mpr ⟨ht,r,i,o,d⟩⟩

/-- One member of the original generic extends, in the quotient order,
a condition from every row of the given family. The witnesses for
different rows need not form a ground sequence. -/
theorem reading (F : Q.Generic) (k : V) (ok : IsOrdinal m k)
    (dc : DC (mem h (π.project h F)) (val h (π.project h F) (check h k)))
    (closed : π.Closed h (π.project h F) k)
    {n} (φ : HF.Formula (n+2)) (ξ : Fin n → V) (D : V → V → Prop)
    (spec : ∀ i r, Holds m φ (Fin.cases i (Fin.cases r ξ)) ↔ D i r)
    (dense : ∀ i, m i k → ∀ q, π.ActiveCond (π.project h F) q →
      ∃ r, π.ActiveCond (π.project h F) r ∧ π.Extends (π.project h F) r q ∧ D i r) :
    ∃ q, F.holds q ∧ ∀ i, m i k →
      ∃ r, π.ActiveCond (π.project h F) r ∧ π.Extends (π.project h F) q r ∧ D i r := by
  let A := π.project h F
  let C := (atomic_equations h P).checkMap h A
  obtain ⟨U,R,hu,hr⟩ := π.quotient_order A h
  obtain ⟨T,ht⟩ := checked_relation h A k Q.carrier φ ξ D spec
  have refl (x) (hx : mem h A x U) : Entry (mem h A) R x x := by
    obtain ⟨q,hq,rfl⟩ := (hu x).mp hx
    exact (hr q q hq hq).mpr (π.extends_refl A q)
  have trans (x y z) (hx : mem h A x U) (hy : mem h A y U) (hz : mem h A z U)
      (xy : Entry (mem h A) R x y) (yz : Entry (mem h A) R y z) : Entry (mem h A) R x z := by
    obtain ⟨a,ha,rfl⟩ := (hu x).mp hx
    obtain ⟨b,hb,rfl⟩ := (hu y).mp hy
    obtain ⟨c,hc,rfl⟩ := (hu z).mp hz
    exact (hr a c ha hc).mpr (π.extends_trans A ((hr a b ha hb).mp xy) ((hr b c hb hc).mp yz))
  have rows (i) (hi : mem h A i (C.send k)) (x) (hx : mem h A x U) :
      ∃ y, mem h A y U ∧ Entry (mem h A) R y x ∧ Entry (mem h A) T i y := by
    obtain ⟨a,ha,rfl⟩ := (C.members trivial i).mp hi
    obtain ⟨q,hq,rfl⟩ := (hu x).mp hx
    obtain ⟨r,ar,rq,d⟩ := dense a ha q hq
    exact ⟨_,(hu _).mpr ⟨r,ar,rfl⟩,(hr r q ar hq).mpr rq,(ht a r ha ar.1).mpr d⟩
  have bounds := distributive (modelsZF h A) U R (C.send k) T (checked_ordinal h A ok)
    dc refl trans (closed U R hu hr) rows
  -- After the quantifiers the slots are [y,i,z,k,U,R,T].
  let ψ : HF.Formula 5 := .all (.imp (.mem 0 2) (ex (andF (.mem 0 4)
    (andF (entry 5 2 0) (entry 6 1 0)))))
  obtain ⟨B,hB⟩ := separation h A ψ (Fin.cases (C.send k) (three U R T)) U
  have good (z) : mem h A z B ↔ mem h A z U ∧ ∀ i, mem h A i (C.send k) →
      ∃ y, mem h A y U ∧ Entry (mem h A) R z y ∧ Entry (mem h A) T i y := by
    apply (hB z).trans
    simp only [ψ,eval_all,eval_imp,eval_mem,eval_ex,eval_and,eval_entry]
    rfl
  obtain ⟨q,hq,hit⟩ := π.quotient_generic h F B (by
    intro p hp
    obtain ⟨z,hz,le,all⟩ := bounds (C.send p) ((hu _).mpr ⟨p,hp,rfl⟩)
    obtain ⟨r,ar,rfl⟩ := (hu z).mp hz
    exact ⟨r,ar,(hr r p ar hp).mp le,(good _).mpr ⟨hz,all⟩⟩)
  refine ⟨q,hq,fun i hi => ?_⟩
  obtain ⟨y,hy,le,d⟩ := ((good _).mp hit).2 (C.send i) (C.forward trivial hi)
  obtain ⟨r,ar,rfl⟩ := (hu y).mp hy
  exact ⟨r,ar,(hr q r (π.active_of_holds h F hq) ar).mp le,(ht i r hi ar.1).mp d⟩

end WA0Beeper.Choice.SetForcing.Projection
