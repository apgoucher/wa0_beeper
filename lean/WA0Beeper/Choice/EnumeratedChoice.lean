import WA0Beeper.Choice.LiftGraph
import WA0Beeper.Theory.Choice
import WA0Beeper.Theory.Ordinals

/-!
# Choice from an enumeration of names

The enumeration in the extension lists checked ground objects. First
turn each checked name into its value by a set of ordered pairs. We can
then select the member of each nonempty set reached at the least index.
All minimizations are internal, even when the ordinal of indices is
externally ill-founded.
-/

namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace Selection
variable (H : BasicSets m)
include H

/-- Ordinal comparison here takes place in the extension, which need
only satisfy the pure axioms. A least incomparable index would have a
first missing element in the other index, yielding equality with it. -/
theorem compare {i a b : V} (ord : IsOrdinal m i) (ha : m a i) (hb : m b i) :
    m a b ∨ a = b ∨ m b a := by
  by_contra bad
  let p : HF.Formula 2 := ex (andF (.mem 0 2)
    (.imp (orF (.mem 1 0) (orF (.eq 1 0) (.mem 0 1))) .bot))
  obtain ⟨d,hd⟩ := H.sep p (fun _ => i) i
  have spec (x) : m x d ↔ m x i ∧ ∃ y, m y i ∧ ¬(m x y ∨ x = y ∨ m y x) := by
    apply (hd x).trans
    simp only [p,eval_ex,eval_and,eval_imp,eval_or,eval_mem,eval_eq]
    rfl
  obtain ⟨x,_,hx,least⟩ := H.core .foundation d trivial
    ⟨a,trivial,(spec _).mpr ⟨ha,b,hb,bad⟩⟩
  obtain ⟨xi,y,yi,no⟩ := (spec _).mp hx
  have sub (z) (zi : m z i) (zx : ¬m z x) (t) (tx : m t x) : m t z := by
    have cmp : m t z ∨ t = z ∨ m z t := Classical.byContradiction fun e =>
      least t trivial ((spec _).mpr ⟨ord.1 _ xi _ tx,z,zi,e⟩) tx
    rcases cmp with lt|rfl|gt
    · exact lt
    · exact (zx tx).elim
    · exact (zx (ord.2 _ xi _ tx _ gt)).elim
  have ext := H.core .extensionality
  have xy := sub y yi (fun yx => no (.inr (.inr yx)))
  obtain ⟨u,hu⟩ := H.sep (n := 1) (.imp (.mem 0 1) .bot) (fun _ => x) y
  have outside (z) : m z u ↔ m z y ∧ ¬m z x := hu z
  have ne : ∃ z, m z u := by
    by_contra fail
    exact no (.inr (.inl (ext x trivial y trivial fun t _ =>
      ⟨xy t,fun ty => Classical.byContradiction fun n => fail ⟨t,(outside t).mpr ⟨ty,n⟩⟩⟩)))
  obtain ⟨z,hz⟩ := ne
  obtain ⟨w,_,hw,first⟩ := H.core .foundation u trivial ⟨z,trivial,hz⟩
  obtain ⟨wy,wx⟩ := (outside w).mp hw
  have eq : x = w := ext x trivial w trivial fun t _ =>
    ⟨sub w (ord.1 _ yi _ wy) wx t,fun tw => Classical.byContradiction fun n =>
      first t trivial ((outside t).mpr ⟨ord.2 _ yi _ wy _ tw,n⟩) tw⟩
  exact no (.inl (eq.symm ▸ wy))

private def Read (m : V → V → Prop) (f g d y : V) :=
  ∃ u, Entry m f d u ∧ Entry m g u y

private def Hit (m : V → V → Prop) (f g d x : V) :=
  ∃ y, m y x ∧ Read m f g d y

private def readF {n} (f g d y : Fin n) : HF.Formula n :=
  ex (andF (entry f.succ d.succ 0) (entry g.succ 0 y.succ))

private def hitF {n} (f g d x : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 x.succ) (readF f.succ g.succ d.succ 0))

omit H in
private theorem read_spec {n} (f g d y : Fin n) (ρ : Fin n → V) :
    Holds m (readF f g d y) ρ ↔ Read m (ρ f) (ρ g) (ρ d) (ρ y) := by
  simp only [readF,eval_ex,eval_and,eval_entry,Fin.cases_succ,Fin.cases_zero]
  rfl

omit H in
private theorem hit_spec {n} (f g d x : Fin n) (ρ : Fin n → V) :
    Holds m (hitF f g d x) ρ ↔ Hit m (ρ f) (ρ g) (ρ d) (ρ x) := by
  simp only [hitF,eval_ex,eval_and,eval_mem,read_spec,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem select {a i f g : V} (ord : IsOrdinal m i)
    (hf : Functional m f) (hg : Functional m g)
    (hit : ∀ x, m x a → ∃ d, m d i ∧ Hit m f g d x)
    (disjoint : ∀ x, m x a → ∀ w, m w a → ∀ z, m z x → m z w → x = w) :
    ∃ c, (∀ z, m z c → ∃ x, m x a ∧ m z x) ∧
      ∀ x, m x a → ∃ y, m y x ∧ m y c ∧ ∀ z, m z x → m z c → z = y := by
  obtain ⟨u,_,hu⟩ := H.core .union a trivial
  -- [d,x,z,a,i,f,g]: z is reached at the first index hitting x.
  let p : HF.Formula 5 := ex (ex (andF (.mem 1 3) (andF (.mem 2 1)
    (andF (.mem 0 4) (andF (readF 5 6 0 2)
      (.all (.imp (.mem 0 1) (.imp (hitF 6 7 0 2) .bot))))))))
  obtain ⟨c,hc⟩ := H.sep p (Fin.cases a (three i f g)) u
  have spec (z) : m z c ↔ m z u ∧ ∃ x d, m x a ∧ m z x ∧ m d i ∧ Read m f g d z ∧
      ∀ l, m l d → ¬Hit m f g l x := by
    apply (hc z).trans
    simp only [p,eval_ex,eval_and,eval_mem,eval_all,eval_imp,read_spec,hit_spec]
    rfl
  refine ⟨c,fun z hz => ?_,fun x hx => ?_⟩
  · obtain ⟨x,_,ha,hz',_⟩ := ((spec z).mp hz).2
    exact ⟨x,ha,hz'⟩
  obtain ⟨s,hs⟩ := H.sep (hitF 1 2 0 3) (three f g x) i
  have mem (d) : m d s ↔ m d i ∧ Hit m f g d x :=
    (hs d).trans (and_congr Iff.rfl (hit_spec _ _ _ _ _))
  obtain ⟨d,hd⟩ := hit x hx
  obtain ⟨k,_,hk,first⟩ := H.core .foundation s trivial ⟨d,trivial,(mem d).mpr hd⟩
  obtain ⟨ki,y,yx,read⟩ := (mem k).mp hk
  have early (l) (lk : m l k) (hl : Hit m f g l x) : False :=
    first l trivial ((mem l).mpr ⟨ord.1 _ ki _ lk,hl⟩) lk
  refine ⟨y,yx,(spec y).mpr ⟨(hu _ trivial).mpr ⟨x,trivial,hx,yx⟩,x,k,hx,yx,ki,read,early⟩,?_⟩
  intro z zx zc
  obtain ⟨w,l,wa,zw,li,other,prev⟩ := ((spec z).mp zc).2
  obtain rfl := disjoint x hx w wa z zx zw
  rcases compare H ord li ki with lt|rfl|gt
  · exact (early _ lt ⟨z,zx,other⟩).elim
  · obtain ⟨v,ev,fv⟩ := other
    obtain ⟨b,eb,fb⟩ := read
    obtain rfl := hf _ _ _ ev eb
    exact hg _ _ _ fv fb
  · exact (prev _ gt ⟨y,yx,read⟩).elim

end Selection

noncomputable section
variable {P : Order m} (h : SatisfiesZFWA0 m j) (F : P.Generic)

/-- The partial enumeration may also list other checked names. -/
def Enumerated (U : V) : Prop :=
  ∃ i f : Obj h F, IsOrdinal (mem h F) i ∧ Functional (mem h F) f ∧
    ∀ x, m x U → ∃ d, mem h F d i ∧ Entry (mem h F) f d (val h F (CheckName.check h x))

/-- Form the pairs (check(x), x) in the ground. The first component
names the code, the second component names its generic interpretation. -/
private theorem check_pairs (U : V) :
    ∃ g, (∀ x, m x U → Entry m g (CheckName.check h x) x) ∧
      ∀ t, m t g → ∃ x, m x U ∧ Ordered m (CheckName.check h x) x t := by
  let p : HF.Formula 2 := ex (andF (CheckName.formula h 2 0) (ordered 0 2 1))
  have spec (t x) : Holds m p (two t x) ↔ Ordered m (CheckName.check h x) x t := by
    simp only [p,eval_ex,eval_and,CheckName.formula_spec,eval_ordered]
    exact ⟨fun ⟨u,e,o⟩ => by
      have eq : u = CheckName.check h x := e
      subst u
      exact o,fun o => ⟨_,rfl,o⟩⟩
  have closed (t x) : Holds m p (Fin.cases t (Fin.cases x Fin.elim0)) ↔
      Ordered m (CheckName.check h x) x t := by
    have e : (Fin.cases x Fin.elim0 : Fin 1 → V) = fun _ => x :=
      funext (Fin.cases rfl fun i => i.elim0)
    rw [e]
    exact spec _ _
  obtain ⟨a,ha⟩ := h.collection (n := 0) p U Fin.elim0 (by
    intro x _
    obtain ⟨s,hs⟩ := Omega.doubleton h (CheckName.check h x) (CheckName.check h x)
    obtain ⟨w,hw⟩ := Omega.doubleton h (CheckName.check h x) x
    obtain ⟨t,ht⟩ := Omega.doubleton h s w
    exact ⟨t,(closed _ _).mpr ⟨s,w,hs,hw,ht⟩⟩)
  let q : HF.Formula 2 := ex (andF (.mem 0 2) (SetArithmetic.rename (two 1 0) p))
  obtain ⟨g,hg⟩ := h.separation q (fun _ => U) a
  have clean (t) : m t g ↔ m t a ∧ ∃ x, m x U ∧ Ordered m (CheckName.check h x) x t := by
    apply (hg t).trans
    apply and_congr Iff.rfl
    change Holds m q _ ↔ _
    rw [eval_ex]
    apply exists_congr
    intro x
    rw [eval_and,eval_mem,SetArithmetic.holds_rename]
    have eq : three x t U ∘ two (1 : Fin 3) 0 = two t x := funext (Fin.cases rfl fun _ => rfl)
    exact and_congr Iff.rfl ((congrArg (Holds m p) eq).to_iff.trans (spec t x))
  refine ⟨g,fun x hx => ?_,fun t ht => ((clean _).mp ht).2⟩
  obtain ⟨t,ht,k⟩ := ha x hx
  have o := (closed t x).mp k
  exact ⟨t,o,(clean t).mpr ⟨ht,x,hx,o⟩⟩

theorem evaluation_graph (U : V) :
    ∃ g, Functional (mem h F) g ∧
      ∀ x, m x U → Entry (mem h F) g (val h F (CheckName.check h x)) (val h F x) := by
  obtain ⟨a,ha,clean⟩ := check_pairs h U
  obtain ⟨g,hg,_⟩ := graph_values h F a (fun t ht => by
    obtain ⟨x,_,o⟩ := clean t ht
    exact ⟨_,x,o⟩)
  have read (u v) (e : Entry (mem h F) g u v) :
      ∃ x, val h F (CheckName.check h x) = u ∧ val h F x = v := by
    obtain ⟨y,x,⟨t,o,ht⟩,e1,e2⟩ := (hg u v).mp e
    obtain ⟨z,_,q⟩ := clean t ht
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o q
    exact ⟨_,e1,e2⟩
  refine ⟨g,?_,fun x hx => (hg _ _).mpr ⟨_,_,ha x hx,rfl,rfl⟩⟩
  intro u y z ey ez
  obtain ⟨a',ea,rfl⟩ := read _ _ ey
  obtain ⟨b',eb,rfl⟩ := read _ _ ez
  have eq : a' = b' := ((atomic_equations h P).checkMap h F).inj trivial trivial
    (ea.trans eb.symm)
  exact congrArg (val h F) eq

/-- An enumeration of the checked names covering the grandchildren of
t suffices for a transversal inside the union of its interpretation. -/
theorem enumeratedChoice (t U : V)
    (cover : ∀ x y p q, Entry m t x p → Entry m x y q → m y U)
    (enumerated : Enumerated h F U)
    (ne : ∀ x, mem h F x (val h F t) → ∃ y, mem h F y x)
    (disjoint : ∀ x, mem h F x (val h F t) → ∀ w, mem h F w (val h F t) →
      ∀ z, mem h F z x → mem h F z w → x = w) :
    ∃ c, (∀ z, mem h F z c → ∃ x, mem h F x (val h F t) ∧ mem h F z x) ∧
      ∀ x, mem h F x (val h F t) → ∃ y, mem h F y x ∧ mem h F y c ∧
        ∀ z, mem h F z x → mem h F z c → z = y := by
  obtain ⟨i,f,ord,hf,listed⟩ := enumerated
  obtain ⟨g,hg,eval⟩ := evaluation_graph h F U
  apply Selection.select (modelsZF h F).toBasicSets ord hf hg _ disjoint
  intro x hx
  obtain ⟨y,hy⟩ := ne x hx
  obtain ⟨_,_,a,⟨p,ap,_⟩,rfl⟩ := (mem_iff_active h F x t).mp hx
  obtain ⟨_,_,b,⟨q,bq,_⟩,rfl⟩ := (mem_iff_active h F y a).mp hy
  have bu := cover a b p q ap bq
  obtain ⟨d,hd,e⟩ := listed b bu
  exact ⟨d,hd,_,hy,_,e,eval b bu⟩

end
end WA0Beeper.Choice.SetForcing.Extension
