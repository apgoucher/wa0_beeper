import WA0Beeper.DoughertyJechRealization
import WA0Beeper.Theory.Ordinals
import WA0Beeper.Theory.Recursion

/-!
# Collapsing a set of ordinals in an arbitrary model

Given an internal set s, recursively assign each x ∈ s the set of values
assigned to the members of x which belong to s. The recursion uses only
the model's own Collection, Separation and Foundation. If s consists of
ordinals, the resulting graph is an order isomorphism onto an ordinal.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech

open LaverWA0 HereditaryModel VonNeumannArithmetic
open WA0Beeper.Theory
open SetArithmetic (Holds two)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The recursive collapse of a set s, before imposing any order on s. -/
structure SetCollapse (m : V → V → Prop) (s : V) where
  value : V → V
  code : V
  length : V
  graph : ∀ x y, Entry m code x y ↔ m x s ∧ value x = y
  range : ∀ v, m v length ↔ ∃ x, m x s ∧ value x = v
  step : ∀ x, m x s → ∀ v, m v (value x) ↔ ∃ y, m y s ∧ m y x ∧ value y = v

namespace SetCollapse

variable (h : SatisfiesZFWA0 m j)

/-- Closure under larger partial graphs avoids any choice of a global
family of partial computations. -/
private def Node (m : V → V → Prop) (s g x v : V) : Prop :=
  m x s ∧
  (∀ u, m u v → ∃ y, m y s ∧ m y x ∧ Entry m g y u) ∧
  ∀ y, m y s → m y x → ∃ u, Entry m g y u ∧ m u v

private def Good (m : V → V → Prop) (s g : V) : Prop :=
  ∀ x v, Entry m g x v → Node m s g x v

private def Value (m : V → V → Prop) (s x v : V) : Prop :=
  ∃ g, Good m s g ∧ Entry m g x v

private theorem extend {s g f x v : V} (node : Node m s g x v)
    (sub : ∀ a b, Entry m g a b → Entry m f a b) : Node m s f x v := by
  refine ⟨node.1,?_,?_⟩
  · intro u hu
    obtain ⟨y,hs,hx,e⟩ := node.2.1 u hu
    exact ⟨y,hs,hx,sub _ _ e⟩
  · intro y hs hx
    obtain ⟨u,e,hu⟩ := node.2.2 y hs hx
    exact ⟨u,sub _ _ e,hu⟩

private def good {n} (s g : Fin n) : HF.Formula n :=
  let first : HF.Formula (n+2) := .all (.imp (.mem 0 1) (ex
    (andF (.mem 0 s.succ.succ.succ.succ) (andF (.mem 0 3)
      (VonNeumannArithmetic.entry g.succ.succ.succ.succ 0 1)))))
  let second : HF.Formula (n+2) := .all (.imp (.mem 0 s.succ.succ.succ)
    (.imp (.mem 0 2) (ex (andF (VonNeumannArithmetic.entry g.succ.succ.succ.succ 1 0) (.mem 0 2)))))
  .all (.all (.imp (VonNeumannArithmetic.entry g.succ.succ 1 0) (andF (.mem 1 s.succ.succ) (andF first second))))

private theorem good_spec {n} (s g : Fin n) (ρ : Fin n → V) :
    Holds m (good s g) ρ ↔ Good m (ρ s) (ρ g) := by
  simp only [good,eval_all,eval_imp,eval_entry,eval_and,eval_ex,eval_mem,Fin.cases_succ]
  rfl

private def valueFormula {n} (s x v : Fin n) : HF.Formula n :=
  ex (andF (good s.succ 0) (VonNeumannArithmetic.entry 0 x.succ v.succ))

private theorem value_spec {n} (s x v : Fin n) (ρ : Fin n → V) :
    Holds m (valueFormula s x v) ρ ↔ Value m (ρ s) (ρ x) (ρ v) := by
  simp only [valueFormula,eval_ex,eval_and,good_spec,eval_entry,Fin.cases_succ]
  rfl

include h in
private theorem inductionOn (s : V) (p : HF.Formula 2) (P : V → Prop)
    (spec : ∀ x, Holds m p (two x s) ↔ P x)
    (step : ∀ x, m x s → (∀ y, m y s → m y x → P y) → P x) :
    ∀ x, m x s → P x := by
  obtain ⟨bad,hbad⟩ := h.separation (n := 1) (.imp p .bot) (fun _ => s) s
  have test (x : V) : m x bad ↔ m x s ∧ ¬P x :=
    (hbad x).trans (and_congr Iff.rfl (not_congr (spec x)))
  intro x hx
  by_contra no
  have foundation := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
  obtain ⟨y,_,hy,minimal⟩ := foundation bad trivial ⟨x,trivial,(test _).mpr ⟨hx,no⟩⟩
  obtain ⟨ys,fail⟩ := (test y).mp hy
  exact fail (step y ys fun z zs zy => Classical.byContradiction fun nz =>
    minimal z trivial ((test _).mpr ⟨zs,nz⟩) zy)

private def Unique (m : V → V → Prop) (s x : V) : Prop :=
  ∀ a b, Value m s x a → Value m s x b → a = b

private theorem subset {s x a b : V} (ih : ∀ y, m y s → m y x → Unique m s y)
    (ha : Value m s x a) (hb : Value m s x b) (u : V) (hu : m u a) : m u b := by
  obtain ⟨f,hf,ea⟩ := ha
  obtain ⟨g,hg,eb⟩ := hb
  obtain ⟨y,ys,yx,ey⟩ := (hf _ _ ea).2.1 u hu
  obtain ⟨w,ew,hw⟩ := (hg _ _ eb).2.2 y ys yx
  have eq := ih y ys yx _ _ ⟨f,hf,ey⟩ ⟨g,hg,ew⟩
  exact eq.symm ▸ hw

include h in
private theorem unique (s : V) : ∀ x, m x s → Unique m s x := by
  let p : HF.Formula 2 := .all (.all (.imp (valueFormula 3 2 1)
    (.imp (valueFormula 3 2 0) (.eq 1 0))))
  apply inductionOn h s p
  · intro x
    simp only [p,eval_all,eval_imp,value_spec,eval_eq]
    rfl
  · intro x _ ih a b ha hb
    have ext := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
    exact ext a trivial b trivial fun u _ =>
      ⟨subset ih ha hb u,subset ih hb ha u⟩

include h in
private theorem gather (s t : V) (ih : ∀ y, m y t → ∃ w, Value m s y w) :
    ∃ g, Good m s g ∧ ∀ y, m y t → ∃ w, Entry m g y w := by
  let p : HF.Formula 3 := andF (good 2 0) (ex (VonNeumannArithmetic.entry 1 2 0))
  have spec (y g : V) : Holds m p (Fin.cases g (Fin.cases y (fun _ => s))) ↔
      Good m s g ∧ ∃ w, Entry m g y w := by
    simp only [p,eval_and,good_spec,eval_ex,eval_entry]
    rfl
  obtain ⟨a,ha⟩ := h.collection (n := 1) p t (fun _ => s) (by
    intro y hy
    obtain ⟨w,g,hg,e⟩ := ih y hy
    exact ⟨g,(spec _ _).mpr ⟨hg,w,e⟩⟩)
  obtain ⟨b,hb⟩ := h.separation (n := 1) (good 1 0) (fun _ => s) a
  have test (f : V) : m f b ↔ m f a ∧ Good m s f :=
    (hb f).trans (and_congr Iff.rfl (good_spec 1 0 (two f s)))
  obtain ⟨g,hg⟩ := Sets.unionSet h b
  have sub (f : V) (hf : m f b) (y w : V) : Entry m f y w → Entry m g y w := by
    rintro ⟨u,pair,hu⟩
    exact ⟨u,pair,(hg u).mpr ⟨f,hf,hu⟩⟩
  refine ⟨g,?_,?_⟩
  · rintro y w ⟨u,pair,hu⟩
    obtain ⟨f,hf,mem⟩ := (hg u).mp hu
    exact extend (((test _).mp hf).2 y w ⟨u,pair,mem⟩) (sub f hf)
  · intro y hy
    obtain ⟨f,hf,p⟩ := ha y hy
    obtain ⟨goodf,w,entry⟩ := (spec y f).mp p
    exact ⟨w,sub f ((test _).mpr ⟨hf,goodf⟩) y w entry⟩

private theorem functional {s g : V} (hg : Good m s g) (h : SatisfiesZFWA0 m j) :
    Functional m g :=
  fun x y z e e' => unique h s x (hg _ _ e).1 y z ⟨g,hg,e⟩ ⟨g,hg,e'⟩

include h in
private theorem image (t g : V) (funct : Functional m g)
    (covers : ∀ y, m y t → ∃ w, Entry m g y w) :
    ∃ v, ∀ w, m w v ↔ ∃ y, m y t ∧ Entry m g y w := by
  let p : HF.Formula 3 := VonNeumannArithmetic.entry 2 1 0
  have spec (y w : V) : Holds m p (Fin.cases w (Fin.cases y (fun _ => g))) ↔
      Entry m g y w := eval_entry ..
  obtain ⟨a,ha⟩ := h.collection (n := 1) p t (fun _ => g) (by
    intro y hy
    obtain ⟨w,e⟩ := covers y hy
    exact ⟨w,(spec ..).mpr e⟩)
  let q : HF.Formula 3 := ex (andF (.mem 0 2) (VonNeumannArithmetic.entry 3 0 1))
  have test (w : V) : Holds m q (Fin.cases w (two t g)) ↔ ∃ y, m y t ∧ Entry m g y w := by
    simp only [q,eval_ex,eval_and,eval_mem,eval_entry]
    rfl
  obtain ⟨v,hv⟩ := h.separation q (two t g) a
  refine ⟨v,fun w => (hv w).trans ?_⟩
  apply (and_congr Iff.rfl (test w)).trans
  refine ⟨And.right,fun hit => ⟨?_,hit⟩⟩
  obtain ⟨y,hy,e⟩ := hit
  obtain ⟨u,hu,p⟩ := ha y hy
  exact funct _ _ _ ((spec _ _).mp p) e ▸ hu

include h in
private theorem total (s : V) : ∀ x, m x s → ∃ v, Value m s x v := by
  let p : HF.Formula 2 := ex (valueFormula 2 1 0)
  apply inductionOn h s p
  · intro x
    simp only [p,eval_ex,value_spec]
    rfl
  · intro x hx ih
    obtain ⟨t,ht⟩ := h.separation (n := 1) (.mem 0 1) (fun _ => x) s
    have test (y : V) : m y t ↔ m y s ∧ m y x := ht y
    obtain ⟨g,hg,cover⟩ := gather h s t (fun y mem =>
      ih y ((test _).mp mem).1 ((test _).mp mem).2)
    obtain ⟨v,hv⟩ := image h t g (functional hg h) cover
    have node : Node m s g x v := by
      refine ⟨hx,?_,?_⟩
      · intro u hu
        obtain ⟨y,mem,e⟩ := (hv _).mp hu
        exact ⟨y,((test _).mp mem).1,((test _).mp mem).2,e⟩
      · intro y ys yx
        have mem := (test _).mpr ⟨ys,yx⟩
        obtain ⟨u,e⟩ := cover _ mem
        exact ⟨u,e,(hv _).mpr ⟨y,mem,e⟩⟩
    obtain ⟨f,hf⟩ := Sets.extendGraph h g x v
    have sub (y w : V) (e : Entry m g y w) := (hf y w).mpr (Or.inl e)
    refine ⟨v,f,?_,(hf x v).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    intro y w e
    rcases (hf _ _).mp e with eg|⟨rfl,rfl⟩
    · exact extend (hg _ _ eg) sub
    · exact extend node sub

include h in
theorem exists_collapse (s : V) : Nonempty (SetCollapse m s) := by
  classical
  obtain ⟨g,hg,cover⟩ := gather h s s (total h s)
  obtain ⟨v,hv⟩ := image h s g (functional hg h) cover
  let f (x : V) := if hx : m x s then Classical.choose (cover x hx) else s
  have entryOf (x : V) (hx : m x s) : Entry m g x (f x) := by
    rw [show f x = _ from dif_pos hx]
    exact Classical.choose_spec _
  have graph (x y : V) : Entry m g x y ↔ m x s ∧ f x = y := by
    constructor
    · intro e
      have hx := (hg _ _ e).1
      exact ⟨hx,functional hg h x _ _ (entryOf x hx) e⟩
    · rintro ⟨hx,rfl⟩
      exact entryOf x hx
  refine ⟨⟨f,g,v,graph,?_,?_⟩⟩
  · intro w
    rw [hv]
    exact exists_congr fun y => and_congr_right fun hy =>
      (graph y w).trans (and_iff_right hy)
  · intro x hx u
    obtain ⟨_,sound,full⟩ := hg x _ (entryOf x hx)
    constructor
    · intro hu
      obtain ⟨y,hy,yx,e⟩ := sound _ hu
      exact ⟨y,hy,yx,((graph _ _).mp e).2⟩
    · rintro ⟨y,hy,yx,rfl⟩
      obtain ⟨w,e,hw⟩ := full y hy yx
      exact (((graph _ _).mp e).2.symm ▸ hw)

variable {s : V} (C : SetCollapse m s)

theorem singleValued : Functional m C.code := by
  intro x y z e f
  exact ((C.graph _ _).mp e).2.symm.trans ((C.graph _ _).mp f).2

private theorem value_transitive (ords : ∀ x, m x s → IsOrdinal m x)
    {x : V} (hx : m x s) : TransitiveSet m (C.value x) := by
  intro y hy z hz
  obtain ⟨a,ha,ax,rfl⟩ := (C.step x hx y).mp hy
  obtain ⟨b,hb,ba,eq⟩ := (C.step a ha z).mp hz
  exact (C.step x hx z).mpr ⟨b,hb,(ords x hx).1 _ ax _ ba,eq⟩

theorem value_ordinal (ords : ∀ x, m x s → IsOrdinal m x)
    {x : V} (hx : m x s) : IsOrdinal m (C.value x) := by
  refine ⟨C.value_transitive ords hx,?_⟩
  intro y hy
  obtain ⟨a,ha,_,rfl⟩ := (C.step x hx y).mp hy
  exact C.value_transitive ords ha

theorem length_ordinal (ords : ∀ x, m x s → IsOrdinal m x) : IsOrdinal m C.length := by
  constructor
  · intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := (C.range y).mp hy
    obtain ⟨b,hb,_,eq⟩ := (C.step a ha z).mp hz
    exact (C.range z).mpr ⟨b,hb,eq⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (C.range y).mp hy
    exact C.value_transitive ords ha

end SetCollapse

namespace RankEmbeddings.Realization

variable {E O : Type*} [LinearOrder O] {F : RankEmbeddings E O V}
  {H : Choice.Hierarchy m} (D : F.Realization m H) (h : SatisfiesZFWA0 m j)

private theorem rank_transitive (H : Choice.Hierarchy m) (a : V) : TransitiveSet m (H.rank a) := by
  intro x hx y hy
  have ex := H.ordinal hx
  have hy' : m y (H.rank x) := ex.symm ▸ hy
  have ey := H.ordinal hy'
  have step := H.trans (H.lower hy) (show m (H.rank x) (H.rank a) by rwa [ex])
  rwa [ey] at step

private theorem rank_ordinal (H : Choice.Hierarchy m) (a : V) : IsOrdinal m (H.rank a) := by
  refine ⟨rank_transitive H a,fun x hx => ?_⟩
  exact H.ordinal hx ▸ rank_transitive H x

include D h in
theorem ordinalName (x : V) : IsOrdinal m x ↔ ∃ α, x = F.name α := by
  rw [← D.names]
  constructor
  · intro hx
    rcases IsOrdinal.compare h hx (rank_ordinal H x) with lt|eq|gt
    · exact H.ordinal lt
    · exact eq.symm
    · obtain ⟨p,hp⟩ := Omega.doubleton h x x
      have fixed := H.ordinal (H.lower (show m x p from (hp x).mpr (Or.inl rfl)))
      have self := H.lower gt
      rw [fixed] at self
      exact False.elim ((omegaOfZF h).asymmetric _ _ self self)
  · intro e
    exact e ▸ rank_ordinal H x

include D h in
/-- Turn an internal set of ordinal names into an internal order
isomorphism. The graph as well as its range lives inside the model. -/
theorem collapseOfSet (s : Set O) (t : V)
    (represented : ∀ x, m x t ↔ ∃ α ∈ s, x = F.name α) : Nonempty (F.Collapse s) := by
  classical
  have ords (x : V) (hx : m x t) : IsOrdinal m x := by
    obtain ⟨α,_,eq⟩ := (represented x).mp hx
    exact (D.ordinalName h x).mpr ⟨α,eq⟩
  have member (α : O) : m (F.name α) t ↔ α ∈ s := by
    rw [represented]
    exact ⟨fun ⟨β,hβ,e⟩ => (F.injective e).symm ▸ hβ,fun hs => ⟨α,hs,rfl⟩⟩
  obtain ⟨C⟩ := SetCollapse.exists_collapse h t
  obtain ⟨θ,hθ⟩ := (D.ordinalName h _).mp (C.length_ordinal ords)
  have existsName (α : O) : ∃ ξ, α ∈ s → C.value (F.name α) = F.name ξ := by
    by_cases hα : α ∈ s
    · obtain ⟨ξ,e⟩ := (D.ordinalName h _).mp (C.value_ordinal ords ((member α).mpr hα))
      exact ⟨ξ,fun _ => e⟩
    · exact ⟨θ,fun mem => False.elim (hα mem)⟩
  let r (α : O) := Classical.choose (existsName α)
  have val (α : O) (hα : α ∈ s) : C.value (F.name α) = F.name (r α) :=
    Classical.choose_spec (existsName α) hα
  have strict (α : O) (hα : α ∈ s) (β : O) (hβ : β ∈ s) (lt : α < β) : r α < r β := by
    rw [← D.ordinal,← val α hα,← val β hβ]
    exact (C.step _ ((member _).mpr hβ) _).mpr
      ⟨_,(member _).mpr hα,(D.ordinal ..).mpr lt,rfl⟩
  refine ⟨⟨θ,r,C.code,?_,?_,?_,?_⟩⟩
  · intro α ξ
    rw [D.application,and_iff_right C.singleValued,C.graph,member]
    exact and_congr_right fun mem => by rw [val _ mem,F.injective.eq_iff]
  · intro α mem
    rw [← D.ordinal,← hθ,C.range]
    exact ⟨F.name α,(member α).mpr mem,val _ mem⟩
  · intro ξ lt
    rw [← D.ordinal,← hθ,C.range] at lt
    obtain ⟨x,hx,eq⟩ := lt
    obtain ⟨α,hα,rfl⟩ := (represented _).mp hx
    exact ⟨α,hα,F.injective ((val _ hα).symm.trans eq)⟩
  · intro α hα β hβ
    refine ⟨?_,strict α hα β hβ⟩
    intro lt
    rcases lt_trichotomy α β with ab|eq|ba
    · exact ab
    · exact False.elim (lt.ne (congrArg r eq))
    · exact False.elim (not_lt_of_ge (strict _ hβ _ hα ba).le lt)

include h in
/-- Values of all functions in a set have a single set bound. Each
entry of a Kuratowski graph contributes two more membership steps. -/
private theorem boundEntries (a : V) :
    ∃ b, ∀ g, m g a → ∀ x y, Entry m g x y → m y b := by
  obtain ⟨u,hu⟩ := Sets.unionSet h a
  obtain ⟨v,hv⟩ := Sets.unionSet h u
  obtain ⟨w,hw⟩ := Sets.unionSet h v
  refine ⟨w,?_⟩
  rintro g hg x y ⟨p,⟨s,t,_,pair,outer⟩,hp⟩
  have pt := (outer t).mpr (Or.inr rfl)
  have yt := (pair y).mpr (Or.inr rfl)
  exact (hw y).mpr ⟨t,(hv t).mpr ⟨p,(hu p).mpr ⟨g,hg,hp⟩,pt⟩,yt⟩

private def representedFormula : RankFormula :=
  .exV 1 <| .exV 2 <| .conj (.low 1 1) <| .conj (.low 2 1) (.observe 1 2 0)

include D h in
theorem valuesSet (δ : O) (g : V) :
    ∃ t, ∀ x, m x t ↔ ∃ α ∈ F.values δ g, x = F.name α := by
  obtain ⟨u,hu⟩ := Omega.doubleton h g g
  obtain ⟨b,hb⟩ := boundEntries h u
  obtain ⟨c,hc⟩ := boundEntries h b
  have bound (α : O) (mem : α ∈ F.values δ g) : m (F.name α) c := by
    obtain ⟨f,x,_,_,y,e,app⟩ := mem
    have low := hb _ ((hu _).mpr (Or.inl rfl)) f y ((D.application ..).mp e).2
    exact hc _ low _ _ ((D.application ..).mp app).2
  let v : Nat → V := fun _ => g
  let o : Nat → O := fun _ => δ
  obtain ⟨n,q,ρ,spec⟩ := (D.atoms h).predicate representedFormula v o
  have test (α : O) : F.holds (D.pair h) representedFormula v (Function.update o 0 α) ↔
      α ∈ F.values δ g := by
    simp [representedFormula, RankFormula.observe, holds, Function.update, v, o, values, Observe]
  obtain ⟨t,ht⟩ := h.separation q ρ c
  refine ⟨t,fun x => ?_⟩
  apply (ht x).trans
  apply (and_congr Iff.rfl (spec x)).trans
  constructor
  · rintro ⟨_,α,eq,hit⟩
    exact ⟨α,(test _).mp hit,eq⟩
  · rintro ⟨α,mem,rfl⟩
    exact ⟨bound _ mem,α,rfl,(test _).mpr mem⟩

/-- A single local graph already determines an internal order type. -/
noncomputable def localCollapse (D : F.Realization m H) (h : SatisfiesZFWA0 m j)
    (δ : O) (g : V) : F.Collapse (F.values δ g) :=
  Classical.choice ((D.valuesSet h δ g).elim fun t ht => D.collapseOfSet h _ t ht)

/-- Order collapse for the actual set of ordinals represented by a
at level δ. All graphs are sets of the original model. -/
noncomputable def collapse (D : F.Realization m H) (h : SatisfiesZFWA0 m j)
    (a : E) (δ : O) : F.Collapse (F.represented δ a) :=
  (D.localCollapse h δ (F.graph a δ)).reindex (F.values_graph a δ).symm

end RankEmbeddings.Realization

end WA0Beeper.DoughertyJech
