import WA0Beeper.Theory.VonNeumannArithmetic

-- Adapted from laver_wa0/NumberCalibration.lean.

/-! Calibration inside a hereditary quotient. The numerical carrier may be
nonstandard. Foundation applies to sets obtained by Separation, so the
argument uses no external induction on the numerical carrier. -/
namespace LaverWA0.NumberCalibration
open VonNeumannArithmetic
open YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

variable {A : Type*} {m : A → A → Prop} {I : Structure sig}

private abbrev zero (I : Structure sig) := I.funcInterp .zero .nil
private abbrev next (I : Structure sig) (x : I.Carrier N) := I.funcInterp .succ (.cons x .nil)
private abbrev add (I : Structure sig) (x y : I.Carrier N) := I.funcInterp .add (.cons x (.cons y .nil))
private abbrev mul (I : Structure sig) (x y : I.Carrier N) := I.funcInterp .mul (.cons x (.cons y .nil))

/-- The two Separation instances distinguish membership in an inductive set
and agreement of two set-coded graphs along an initial segment. -/
structure Frame (m : A → A → Prop) (I : Structure sig) where
  name : I.Carrier N → A
  injective : Function.Injective name
  predecessor : ∀ i, i = zero I ∨ ∃ j, i = next I j
  empty : Empty m (name (zero I))
  successor : ∀ i, Succ m (name i) (name (next I i))
  covered : ∀ i x, m x (name i) → ∃ j, x = name j
  transitive : ∀ i x y, m x y → m y (name i) → m x (name i)
  extensional : ∀ {a b}, (∀ x, m x a ↔ m x b) → a = b
  foundation : PureZFCore.Law Eq m (fun _ => True) .foundation
  omegaSet : A
  omegaMembers : ∀ x, m x omegaSet ↔ ∃ i, x = name i
  difference : ∀ a, ∃ b, ∀ x, m x b ↔ m x omegaSet ∧ ¬m x a
  disagree : ∀ (n : I.Carrier N) (g h : A), ∃ b, ∀ x, m x b ↔
    (x = name n ∨ m x (name n)) ∧ ¬∃ y, Entry m g x y ∧ Entry m h x y

variable (F : Frame m I)
include F

theorem zero_spec (a : A) : Empty m a ↔ a = F.name (zero I) :=
  ⟨fun h => F.extensional fun x => iff_of_false (h x) (F.empty x), fun e => e ▸ F.empty⟩

theorem succ_spec (i : I.Carrier N) (a : A) : Succ m (F.name i) a ↔ a = F.name (next I i) :=
  ⟨fun h => F.extensional fun x => (h x).trans (F.successor i x).symm, fun e => e ▸ F.successor i⟩

/-- A nonempty represented set of numerical names has a minimal name,
including in Henkin models with externally nonstandard numbers. -/
private theorem minimum (b : A) (nonempty : ∃ x, m x b)
    (names : ∀ x, m x b → ∃ i, x = F.name i) :
    ∃ i, m (F.name i) b ∧ ∀ j, m (F.name j) (F.name i) → ¬m (F.name j) b := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨v, _, hv, least⟩ := F.foundation b trivial ⟨x,trivial,hx⟩
  obtain ⟨i, rfl⟩ := names v hv
  exact ⟨i,hv,fun j hji hj => least (F.name j) trivial hj hji⟩

theorem domain_spec (a : A) : Number m a ↔ ∃ i, a = F.name i := by
  have ind : InductiveSet m F.omegaSet := by
    refine ⟨⟨_,F.empty,(F.omegaMembers _).mpr ⟨_,rfl⟩⟩,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (F.omegaMembers x).mp hx
    exact ⟨_,F.successor i,(F.omegaMembers _).mpr ⟨_,rfl⟩⟩
  refine ⟨fun h => (F.omegaMembers _).mp (h _ ind),?_⟩
  rintro ⟨n,rfl⟩ s hs
  by_contra h
  obtain ⟨b,hb⟩ := F.difference s
  obtain ⟨i,hi,least⟩ := minimum F b
    ⟨_,(hb _).mpr ⟨(F.omegaMembers _).mpr ⟨n,rfl⟩,h⟩⟩
    (fun x hx => (F.omegaMembers x).mp ((hb x).mp hx).1)
  have outside := ((hb _).mp hi).2
  rcases F.predecessor i with rfl | ⟨j,rfl⟩
  · obtain ⟨z,he,hz⟩ := hs.1
    exact outside ((zero_spec F z).mp he ▸ hz)
  · have hj : m (F.name j) s := by
      by_contra fail
      exact least j ((F.successor j _).mpr (Or.inr rfl))
        ((hb _).mpr ⟨(F.omegaMembers _).mpr ⟨j,rfl⟩,fail⟩)
    obtain ⟨y,hy,hsuc⟩ := hs.2 _ hj
    exact outside ((succ_spec F j y).mp hy ▸ hsuc)

/-- Only the particular set graphs for addition and multiplication are used. -/
def GraphFor (f : I.Carrier N → I.Carrier N) :=
  ∃ g, Functional m g ∧ ∀ i, Entry m g (F.name i) (F.name (f i))

theorem iterate_spec (base : A → A → Prop) (step : A → A → A → Prop) (x : A)
    (f : I.Carrier N → I.Carrier N) (graph : GraphFor F f)
    (initial : ∀ a, base x a ↔ a = F.name (f (zero I)))
    (advance : ∀ i a, step x (F.name (f i)) a ↔ a = F.name (f (next I i)))
    (n : I.Carrier N) (z : A) :
    Iterates m base step x (F.name n) z ↔ z = F.name (f n) := by
  classical
  obtain ⟨h,hfun,entry⟩ := graph
  constructor
  · rintro ⟨g,q,v,hq,hv,hzero,hn,gfun,steps⟩
    have atZero : Entry m g (F.name (zero I)) (F.name (f (zero I))) :=
      (zero_spec F q).mp hq ▸ (initial v).mp hv ▸ hzero
    by_contra wrong
    obtain ⟨b,hb⟩ := F.disagree n g h
    have bad : m (F.name n) b := by
      apply (hb _).mpr
      refine ⟨Or.inl rfl,?_⟩
      rintro ⟨y,gy,hy⟩
      exact wrong ((gfun _ _ _ hn gy).trans (hfun _ _ _ hy (entry n)))
    obtain ⟨i,hi,least⟩ := minimum F b ⟨_,bad⟩ (by
      intro u hu
      rcases ((hb u).mp hu).1 with e | small
      · exact ⟨n,e⟩
      · exact F.covered n u small)
    obtain ⟨within,apart⟩ := (hb _).mp hi
    rcases F.predecessor i with rfl | ⟨j,rfl⟩
    · exact apart ⟨_,atZero,entry _⟩
    · have edge := (F.successor j (F.name j)).mpr (Or.inr rfl)
      have before : m (F.name j) (F.name n) :=
        within.elim (fun eq => eq ▸ edge) (F.transitive n _ _ edge)
      have agree : ∃ y, Entry m g (F.name j) y ∧ Entry m h (F.name j) y := by
        by_contra sep
        exact least j edge ((hb _).mpr ⟨Or.inr before,sep⟩)
      obtain ⟨y,gy,hy⟩ := agree
      obtain ⟨old,k,w,atOld,hk,hw,atNew⟩ := steps _ before
      have oldValue := (gfun _ _ _ atOld gy).trans (hfun _ _ _ hy (entry j))
      have out := (advance j w).mp (oldValue ▸ hw)
      exact apart ⟨_,(succ_spec F j k).mp hk ▸ out ▸ atNew,entry _⟩
  · rintro rfl
    refine ⟨h,_,_,F.empty,(initial _).mpr rfl,entry _,entry _,hfun,?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := F.covered n v hv
    exact ⟨_,_,_,entry _,F.successor i,(advance i _).mpr rfl,entry _⟩

/-- The exact presentation consumed by the existing arithmetic translation.
The last two premises are representability of numerical operation graphs,
which is needed only for these particular definable functions. -/
def presentation
    (az : ∀ i, add I i (zero I) = i)
    (asuc : ∀ i j, add I i (next I j) = next I (add I i j))
    (mz : ∀ i, mul I i (zero I) = zero I)
    (msuc : ∀ i j, mul I i (next I j) = add I (mul I i j) i)
    (ga : ∀ i, GraphFor F (add I i)) (gm : ∀ i, GraphFor F (mul I i)) :
    SetArithmetic.Presentation m symbols I := by
  obtain ⟨dom,emp,suc,plus,times⟩ := symbols_spec m
  have num (i) := (domain_spec F (F.name i)).mpr ⟨i,rfl⟩
  have sum (i j a) : Sum m (F.name i) (F.name j) a ↔ a = F.name (add I i j) := by
    have it := iterate_spec F Eq (fun _ => Succ m) (F.name i) (add I i) (ga i)
      (fun a => by rw [az]; exact eq_comm) (fun k a => by rw [asuc]; exact succ_spec ..) j a
    exact ⟨fun h => it.mp h.2.2.2,fun e => ⟨num _,num _,e ▸ num _,it.mpr e⟩⟩
  refine ⟨F.name,F.injective,fun a => (dom a).trans (domain_spec F a),
    fun a => (emp a).trans (zero_spec F a),fun i a => (suc ..).trans (succ_spec F i a),
    fun i j a => (plus ..).trans (sum i j a),?_⟩
  intro i j a
  apply (times ..).trans
  have it := iterate_spec F (fun _ => Empty m) (fun x v w => Sum m v x w) (F.name i)
    (mul I i) (gm i) (fun a => by rw [mz]; exact zero_spec F a)
    (fun k a => by rw [msuc]; exact sum ..) j a
  exact ⟨fun h => it.mp h.2.2.2,fun e => ⟨num _,num _,e ▸ num _,it.mpr e⟩⟩

end LaverWA0.NumberCalibration
