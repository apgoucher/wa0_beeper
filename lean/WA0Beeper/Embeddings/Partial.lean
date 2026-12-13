import WA0Beeper.Embeddings.Local
import WA0Beeper.Embeddings.TraceSet

/-!
# Chart transfer by a partial rank embedding

The comparison only uses a small number of formulas about graphs on
sets. The map acts on the chart, its ordinal bounds and the generator
restricted to a lower level. The two maps compared by the descent
need only have graphs on the cutoff itself.
-/

noncomputable section

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Choice (Hierarchy)
open WA0Beeper.Theory (omegaOfZF)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m} {k : Nat} {α : Ordinal h H}

def Preserves (m : V → V → Prop) (t : V) (fn : V → V) {n} (p : HF.Formula n) : Prop :=
  ∀ ρ, (∀ i, m (ρ i) t) → Holds m p ρ → Holds m p (fn ∘ ρ)

/-- The restriction to u of the relation read off the graph g. -/
def trim : HF.Formula 3 :=
  let p : HF.Formula 4 := andF (.mem 0 2) (RankCut.readsF 3 0)
  .all (andF (.imp (.mem 0 1) p) (.imp p (.mem 0 1)))

theorem trim_spec (d u g : V) : Holds m trim (three d u g) ↔
    ∀ w, m w d ↔ m w u ∧ RankCut.Reads m g w := by
  simp only [trim,eval_all,eval_and,eval_imp,eval_mem,RankCut.reads_spec]
  exact ⟨fun e w => ⟨(e w).1,(e w).2⟩,fun e w => ⟨(e w).mp,(e w).mpr⟩⟩

def interF : HF.Formula 3 :=
  let p : HF.Formula 4 := andF (.mem 0 2) (.mem 0 3)
  .all (andF (.imp (.mem 0 1) p) (.imp p (.mem 0 1)))

theorem interF_spec (d u v : V) : Holds m interF (three d u v) ↔
    ∀ w, m w d ↔ m w u ∧ m w v := by
  simp only [interF,eval_all,eval_and,eval_imp,eval_mem]
  exact ⟨fun e w => ⟨(e w).1,(e w).2⟩,fun e w => ⟨(e w).mp,(e w).mpr⟩⟩

def IdentityRelation (m : V → V → Prop) (t d : V) :=
  ∀ w, m w d ↔ m w t ∧ ∃ x y, Ordered m x y w ∧ m y x

def identityF : HF.Formula 2 :=
  let p : HF.Formula 3 := andF (.mem 0 1) (ex (ex (andF (ordered 1 0 2) (.mem 0 1))))
  .all (andF (.imp (.mem 0 2) p) (.imp p (.mem 0 2)))

theorem identityF_spec (t d : V) : Holds m identityF (two t d) ↔ IdentityRelation m t d := by
  simp only [identityF,eval_all,eval_and,eval_imp,eval_mem,eval_ex,eval_ordered]
  exact ⟨fun e w => ⟨(e w).1,(e w).2⟩,fun e w => ⟨(e w).mp,(e w).mpr⟩⟩

def fixesF : HF.Formula 2 :=
  .all (.imp (.mem 0 1) (VonNeumannArithmetic.entry 2 0 0))

theorem fixesF_spec (t b : V) : Holds m fixesF (two t b) ↔
    ∀ x, m x t → Entry m b x x := by
  simp only [fixesF,eval_all,eval_imp,eval_entry,eval_mem]
  rfl

/-- Either the graph is trivial below γ, or some ordinal below γ
is carried at least as high as γ. -/
def Jump (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) (g : V) : Prop :=
  let γ := cutoff h H k
  (∀ x, m x γ.level → Entry m g x x) ∨
    ∃ δ < γ, ∃ ε : Ordinal h H, γ ≤ ε ∧ Entry m g δ.val ε.val

theorem cutoff_step (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (i : Nat) :
    (Map.original h H).act (cutoff h H i) = cutoff h H (i+1) :=
  (Function.iterate_succ_apply' ..).symm

theorem cutoff_mono (h : SatisfiesZFWA0 m j) (H : Hierarchy m) : StrictMono (cutoff h H) := by
  apply strictMono_nat_of_lt_succ
  intro i
  let a := Map.original h H
  unfold cutoff
  rw [Function.iterate_succ_apply]
  exact (a.strict.iterate i) (lt_of_le_of_ne (a.inflationary _) (Ne.symm a.moves_cr))

theorem Jump.original (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :
    Jump h H k ((Map.original h H).graph (cutoff h H k)) := by
  let a := Map.original h H
  cases k with
  | zero =>
    exact Or.inl fun x hx => ((a.spec a.cr).lookup ..).mpr ⟨hx,a.fixes x hx⟩
  | succ k =>
    have lt := cutoff_mono h H (Nat.lt_succ_self k)
    refine Or.inr ⟨_,lt,_,le_refl _,((a.spec _).lookup ..).mpr ⟨(Ordinal.name ..).mpr lt,?_⟩⟩
    exact congrArg Ordinal.val (cutoff_step h H k)

/-- The functions are evaluated only on Vα and on ordinals below α.
Every formula to be transferred is displayed separately. -/
structure PartialMap (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (α : Ordinal h H) where
  fn : V → V
  act : Ordinal h H → Ordinal h H
  ordinal : ∀ δ, δ < α → fn δ.val = (act δ).val
  inflationary : ∀ δ, δ < α → δ ≤ act δ
  level : ∀ δ, δ < α → fn δ.level = (act δ).level
  empty : Preserves m α.level fn symbols.zero
  application : Preserves m α.level fn ((realization h H).atoms h).application
  chart : Preserves m α.level fn ((realization h H).atoms h).chartFormula
  restrict : Preserves m α.level fn trim
  inter : Preserves m α.level fn interF
  idRel : Preserves m α.level fn identityF
  fixes : Preserves m α.level fn fixesF

namespace PartialMap

variable (P : PartialMap h H α)

private theorem lowThree {x y z t : V} (hx : m x t) (hy : m y t) (hz : m z t) :
    ∀ i, m (three x y z i) t :=
  Fin.cases hx fun i => Fin.cases hy (fun _ => hz) i

private theorem mapThree (fn : V → V) (x y z : V) :
    fn ∘ three x y z = three (fn x) (fn y) (fn z) :=
  funext fun i => Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) i

theorem fixed {x : V} (low : m x α.level) (e : Empty m x) : P.fn x = x := by
  have t := P.empty (fun _ => x) (fun _ => low) (((symbols_spec m).2.1 x).mpr e)
  have empty' := ((symbols_spec m).2.1 (P.fn x)).mp t
  exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial fun z _ => iff_of_false (empty' z) (e z)

theorem apply_image {f x y : V} (hf : m f α.level) (hx : m x α.level) (hy : m y α.level)
    (app : (algebra h H).applies f x y) : (algebra h H).applies (P.fn f) (P.fn x) (P.fn y) := by
  let D := (realization h H).atoms h
  have t := P.application _ (lowThree hf hx hy) ((D.application_spec ..).mpr app)
  rw [mapThree] at t
  exact (D.application_spec ..).mp t

theorem chart_image {r c : V} {δ β : Ordinal h H}
    (hr : m r α.level) (hc : m c α.level) (hδ : δ < α) (hβ : β < α)
    (valid : (algebra h H).Chart ((realization h H).pair h) r δ β c) :
    (algebra h H).Chart ((realization h H).pair h) (P.fn r) (P.act δ) (P.act β) (P.fn c) := by
  let D := (realization h H).atoms h
  let ρ : Fin 4 → V := Fin.cases r (three c δ.val β.val)
  have low : ∀ i, m (ρ i) α.level :=
    Fin.cases hr (lowThree hc ((δ.name α).mpr hδ) ((β.name α).mpr hβ))
  have t := P.chart ρ low ((D.chart_spec r c δ β).mpr valid)
  have eq : P.fn ∘ ρ = Fin.cases (P.fn r) (three (P.fn c) (P.fn δ.val) (P.fn β.val)) :=
    funext fun i => Fin.cases rfl (fun l => congrFun (mapThree ..) l) i
  rw [eq,P.ordinal _ hδ,P.ordinal _ hβ] at t
  exact (D.chart_spec ..).mp t

theorem trim_image {d u g : V} (hd : m d α.level) (hu : m u α.level) (hg : m g α.level)
    (test : ∀ w, m w d ↔ m w u ∧ RankCut.Reads m g w) :
    ∀ w, m w (P.fn d) ↔ m w (P.fn u) ∧ RankCut.Reads m (P.fn g) w := by
  have t := P.restrict _ (lowThree hd hu hg) ((trim_spec ..).mpr test)
  rw [mapThree] at t
  exact (trim_spec ..).mp t

theorem inter_image {d u v : V} (hd : m d α.level) (hu : m u α.level) (hv : m v α.level)
    (test : ∀ w, m w d ↔ m w u ∧ m w v) :
    ∀ w, m w (P.fn d) ↔ m w (P.fn u) ∧ m w (P.fn v) := by
  have t := P.inter _ (lowThree hd hu hv) ((interF_spec ..).mpr test)
  rw [mapThree] at t
  exact (interF_spec ..).mp t

/-- On a level where the local graph g agrees with P, the images
of all smaller ordinals occur among the observations. -/
theorem value {g : V} (high : cutoff h H k ≤ α) (graph : Graph m P.fn (cutoff h H k).level g)
    (β : Ordinal h H) (lt : β < cutoff h H k) :
    P.act β ∈ (algebra h H).values (cutoff h H k) g := by
  let L := Embeddings.level h H k
  obtain ⟨f,hf,app⟩ := L.singleton β lt
  have low : m L.point α.level := Ordinal.mono high L.low
  have moved := P.apply_image (Ordinal.mono high hf) low ((β.name α).mpr (lt_of_lt_of_le lt high)) app
  change (algebra h H).applies _ _ (P.fn β.val) at moved
  rw [P.fixed low (omegaOfZF h).empty,P.ordinal β (lt_of_lt_of_le lt high)] at moved
  have single : Functional m g :=
    fun _ _ _ a b => ((graph.lookup ..).mp a).2.symm.trans ((graph.lookup ..).mp b).2
  exact ⟨f,L.point,hf,L.low,_,⟨single,(graph.lookup ..).mpr ⟨hf,rfl⟩⟩,moved⟩

/-- Transfer along P and restrict the new chart back to the cutoff.
Agreement of the image graph is needed only for arguments at the cutoff. -/
theorem transfers {g g' : V} (high : cutoff h H k ≤ α)
    (graph : Graph m P.fn (cutoff h H k).level g)
    (δ : Ordinal h H) (lt : δ < cutoff h H k) (jump : cutoff h H k ≤ P.act δ)
    (low : m ((Map.original h H).graph δ) α.level)
    (single : Functional m (P.fn ((Map.original h H).graph δ)))
    (agree : ∀ x y, m x (cutoff h H k).level → Entry m g' x y →
      Entry m (P.fn ((Map.original h H).graph δ)) x y) :
    Transfers h H k g g' := by
  let R := algebra h H
  let γ := cutoff h H k
  let L := Embeddings.level h H k
  let a := Map.original h H
  have singleG : Functional m g :=
    fun _ _ _ u v => ((graph.lookup ..).mp u).2.symm.trans ((graph.lookup ..).mp v).2
  refine ⟨δ,lt,fun β hβ c hc valid => ⟨P.act β,P.value high graph β hβ,P.fn c,
    ⟨singleG,(graph.lookup ..).mpr ⟨hc,rfl⟩⟩,?_⟩⟩
  have image := P.chart_image low (Ordinal.mono high hc) (lt_of_lt_of_le lt high)
    (lt_of_lt_of_le hβ high) valid
  have lift (f x : V) (ξ : Ordinal h H) (hf : m f γ.level) (obs : R.Observe g' f x ξ) :
      R.Observe (P.fn (a.graph δ)) f x ξ := by
    obtain ⟨y,e,app⟩ := obs
    exact ⟨y,⟨single,agree _ _ hf e.2⟩,app⟩
  intro f x ξ hf hx obs
  obtain ⟨η,bound,e,ord⟩ := image f x ξ (Ordinal.mono jump hf)
    (Ordinal.mono jump hx) (lift _ _ _ hf obs)
  refine ⟨η,bound,e,?_⟩
  intro f' x' ξ' η' hf' hx' obs'
  exact ord _ _ _ _ (Ordinal.mono jump hf') (Ordinal.mono jump hx') (lift _ _ _ hf' obs')

private theorem coords {x y w : V} (hw : m w (cutoff h H k).level) (p : Ordered m x y w) :
    m x (cutoff h H k).level ∧ m y (cutoff h H k).level := by
  let C := cut h H k
  obtain ⟨s,u,_,hu,hp⟩ := p
  have low := C.transitive hw ((hp u).mpr (.inr rfl))
  exact ⟨C.transitive low ((hu x).mpr (.inl rfl)),C.transitive low ((hu y).mpr (.inr rfl))⟩

theorem entry_iff {g A : V} (graph : Graph m P.fn (cutoff h H k).level g)
    (tr : Traces h H k g A) (x y : V) :
    Entry m A x y ↔ m x (cutoff h H k).level ∧ m y (cutoff h H k).level ∧ m y (P.fn x) := by
  constructor
  · rintro ⟨w,p,hw⟩
    obtain ⟨low,u,v,z,q,e,mem⟩ := (tr _).mp hw
    obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective p q
    obtain ⟨hx,rfl⟩ := (graph.lookup ..).mp e
    exact ⟨hx,(coords (k := k) low p).2,mem⟩
  · rintro ⟨hx,hy,mem⟩
    obtain ⟨w,p⟩ := Theory.Sets.orderedPair h x y
    exact ⟨w,p,(tr _).mpr ⟨(cut h H k).paired hx hy p,x,y,_,p,
      (graph.lookup ..).mpr ⟨hx,rfl⟩,mem⟩⟩

theorem cover (high : cutoff h H k ≤ α) (w : V) (hw : m w (cutoff h H k).level) :
    ∃ u, m u (cutoff h H k).level ∧ m w (P.fn u) := by
  let D := realization h H
  let γ := cutoff h H k
  have ranked : m (H.rank w) γ.val := (γ.low _).mp hw
  have named : H.rank (H.rank w) = H.rank w := H.ordinal (x := γ.val) (by rwa [γ.fixed])
  let β : Ordinal h H := ⟨H.rank w,named⟩
  have lt : β < γ := ranked
  obtain ⟨δ,below,lt'⟩ := D.iterate_limit h (Map.original h H) k β lt
  have ha : δ < α := lt_of_lt_of_le lt' high
  refine ⟨δ.level,(D.level_mem ..).mpr lt',?_⟩
  rw [P.level _ ha]
  exact Ordinal.mono (P.inflationary _ ha) ((δ.low _).mpr below)

/-- Application to an arbitrary set X in the domain computes P(X)
intersected with the cutoff. For the reverse implication choose a
small u whose image contains w and use u ∩ X in the trace. -/
theorem product {g A X : V} (high : cutoff h H k ≤ α)
    (graph : Graph m P.fn (cutoff h H k).level g) (tr : Traces h H k g A)
    (hx : m X α.level) (w : V) :
    m w (operation h A X) ↔ m w (cutoff h H k).level ∧ m w (P.fn X) := by
  rw [operation_mem h A X w]
  constructor
  · rintro ⟨u,e,sub⟩
    obtain ⟨hu,low,mem⟩ := (P.entry_iff graph tr ..).mp e
    have small := Ordinal.mono high hu
    have image := P.inter_image small small hx
      (fun z => ⟨fun hz => ⟨hz,sub z hz⟩,And.left⟩)
    exact ⟨low,((image w).mp mem).2⟩
  · rintro ⟨low,mem⟩
    obtain ⟨u,hu,inside⟩ := P.cover high w low
    obtain ⟨d,hd⟩ := h.separation (n := 1) (.mem 0 1) (fun _ => X) u
    have inter (z : V) : m z d ↔ m z u ∧ m z X := hd z
    have small := (cut h H k).subsets hu (fun z hz => ((inter z).mp hz).1)
    have image := P.inter_image (Ordinal.mono high small) (Ordinal.mono high hu) hx inter
    exact ⟨d,(P.entry_iff graph tr ..).mpr ⟨small,low,(image _).mpr ⟨inside,mem⟩⟩,
      fun z hz => ((inter z).mp hz).2⟩

/-- To compute a product trace it suffices to know the image of the
second graph on arguments below the cutoff. -/
theorem traces {g g' r A B : V} (high : cutoff h H k < α)
    (graph : Graph m P.fn (cutoff h H k).level g) (tr : Traces h H k g A)
    (low : m r α.level) (right : Traces h H k r B)
    (agree : ∀ x y, m x (cutoff h H k).level → (Entry m g' x y ↔ Entry m (P.fn r) x y)) :
    Traces h H k g' (operation h A B) := by
  let γ := cutoff h H k
  have ht : m γ.level α.level := ((realization h H).level_mem γ α).mpr high
  have hb : m B α.level :=
    (H.level_spec ..).mpr (H.subset (fun x hx => ((right x).mp hx).1) ((H.level_spec ..).mp ht))
  have image := P.trim_image hb ht low right
  intro w
  rw [P.product high.le graph tr hb,image,P.level _ high]
  apply and_congr_right
  intro hw
  rw [and_iff_right (Ordinal.mono (P.inflationary _ high) hw)]
  unfold RankCut.Reads
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply exists_congr
  intro z
  apply and_congr_right
  intro p
  exact and_congr (agree x z (coords (k := k) hw p).1).symm Iff.rfl

/-- The identity trace at the cutoff is the membership relation,
with the containing set as the first coordinate. -/
theorem identity_spec (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat) :
    IdentityRelation m (cutoff h H k).level (identity h H k) := by
  let a := comb h H k
  let γ := cutoff h H k
  have fixed (x) (hx : m x γ.level) : a.fn x = x :=
    a.fixes x (by
      have e : a.cr = γ := comb_cr h H k
      rw [e]
      exact hx)
  intro w
  apply ((cut h H k).mem h a w).trans
  apply and_congr_right
  intro hw
  constructor
  · rintro ⟨x,y,z,p,e,mem⟩
    obtain ⟨hx,rfl⟩ := ((a.spec γ).lookup ..).mp e
    exact ⟨x,y,p,by rwa [fixed x hx] at mem⟩
  · rintro ⟨x,y,p,mem⟩
    have hx := (coords (k := k) hw p).1
    exact ⟨x,y,x,p,((a.spec γ).lookup ..).mpr ⟨hx,fixed x hx⟩,mem⟩

/-- The larger membership relation obtained by applying P gives
exactly the original relation when restricted to the cutoff. -/
theorem fixes_identity {g A : V} (high : cutoff h H k < α)
    (graph : Graph m P.fn (cutoff h H k).level g) (tr : Traces h H k g A) :
    operation h A (identity h H k) = identity h H k := by
  let γ := cutoff h H k
  let d := identity h H k
  have ht : m γ.level α.level := ((realization h H).level_mem γ α).mpr high
  have spec : IdentityRelation m γ.level d := identity_spec h H k
  have hd : m d α.level :=
    (H.level_spec ..).mpr (H.subset (fun x hx => ((spec x).mp hx).1) ((H.level_spec ..).mp ht))
  have rel := P.idRel (two γ.level d) (Fin.cases ht (fun _ => hd)) ((identityF_spec ..).mpr spec)
  have eq : P.fn ∘ two γ.level d = two (P.fn γ.level) (P.fn d) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [eq,P.level _ high,identityF_spec] at rel
  apply ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)) _ trivial _ trivial
  intro w _
  apply (P.product high.le graph tr hd w).trans
  rw [rel w,spec w]
  exact and_congr_right fun hw => and_iff_right (Ordinal.mono (P.inflationary _ high) hw)

/-- A nonidentity trace rules out the first alternative of Jump. -/
theorem jump {g A : V} (high : cutoff h H k ≤ α)
    (graph : Graph m P.fn (cutoff h H k).level g) (tr : Traces h H k g A)
    (nontrivial : A ≠ identity h H k) (prop : Jump h H k g) :
    ∃ δ < cutoff h H k, cutoff h H k ≤ P.act δ := by
  let γ := cutoff h H k
  rcases prop with trivialG|⟨δ,lt,ε,ge,e⟩
  · apply False.elim
    apply nontrivial
    apply ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)) _ trivial _ trivial
    intro w _
    apply (tr w).trans
    rw [identity_spec h H k w]
    apply and_congr_right
    intro hw
    constructor
    · rintro ⟨x,y,z,p,e,mem⟩
      have hx := (coords (k := k) hw p).1
      have eq : x = z := ((graph.lookup ..).mp (trivialG _ hx)).2.symm.trans
        ((graph.lookup ..).mp e).2
      exact ⟨x,y,p,eq.symm ▸ mem⟩
    · rintro ⟨x,y,p,mem⟩
      exact ⟨x,y,x,p,trivialG x (coords (k := k) hw p).1,mem⟩
  · have eq := Ordinal.ext ((P.ordinal δ (lt_of_lt_of_le lt high)).symm.trans
      ((graph.lookup ..).mp e).2)
    exact ⟨δ,lt,eq.symm ▸ ge⟩

private theorem first_cross (γ : Ordinal h H) (q : Nat → Ordinal h H) (k : Nat)
    (start : q 0 < γ) (top : γ ≤ q k) : ∃ i < k, q i < γ ∧ γ ≤ q (i+1) := by
  induction k with
  | zero => exact (not_lt_of_ge top start).elim
  | succ k ih =>
    rcases lt_or_ge (q k) γ with l|ge
    · exact ⟨k,Nat.lt_succ_self _,l,top⟩
    · obtain ⟨i,lt,a,b⟩ := ih ge
      exact ⟨i,Nat.lt_succ_of_lt lt,a,b⟩

/-- The image of the generator fixes everything below the image of
its critical point. Above that point, the images of the first k+1
critical iterates give a finite sequence ending at or above γ. -/
theorem product_jump {c : V → V} {g' b : V} (high : cutoff h H k < α)
    (gr : Graph m c (cutoff h H k).level g') (hb : m b α.level)
    (hs : ∀ x, m x (cutoff h H 0).level → Entry m b x x)
    (agree : ∀ x y, m x (cutoff h H k).level → Entry m (P.fn b) x y → c x = y)
    (comm : ∀ i, i < k → c (P.fn (cutoff h H i).val) = P.fn (cutoff h H (i+1)).val) :
    Jump h H k g' := by
  let γ := cutoff h H k
  let κ := cutoff h H 0
  have low (i : Nat) (le : i ≤ k) : cutoff h H i < α :=
    lt_of_le_of_lt ((cutoff_mono h H).monotone le) high
  rcases le_or_gt γ (P.act κ) with ge|lt
  · have small : κ < α := low 0 (Nat.zero_le _)
    have ht : m κ.level α.level := ((realization h H).level_mem κ α).mpr small
    have e := P.fixes (two κ.level b) (Fin.cases ht (fun _ => hb)) ((fixesF_spec ..).mpr hs)
    have eq : P.fn ∘ two κ.level b = two (P.fn κ.level) (P.fn b) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [eq,P.level _ small,fixesF_spec] at e
    exact Or.inl fun x hx => (gr.lookup ..).mpr ⟨hx,agree _ _ hx (e _ (Ordinal.mono ge hx))⟩
  · obtain ⟨i,l,below,top⟩ := first_cross γ (fun i => P.act (cutoff h H i)) k lt
      (P.inflationary _ high)
    refine Or.inr ⟨_,below,_,top,(gr.lookup ..).mpr ⟨(Ordinal.name ..).mpr below,?_⟩⟩
    have e := comm i l
    rw [P.ordinal _ (low i l.le),P.ordinal _ (low (i+1) l)] at e
    exact e

end PartialMap
end WA0Beeper.DoughertyJech.Embeddings
