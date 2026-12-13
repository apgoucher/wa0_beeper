import WA0Beeper.Choice.StageOrders

/-!
# Names for a rank of the iteration

At stage α use the members of V_α whose singleton tags, including those
of all descendants, are conditions of the stage. A ground set containing
the name and closed under children witnesses the hereditary condition.
This definition works even if the ground model is externally ill-founded.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.RankNames
open LaverWA0 HereditaryModel VonNeumannArithmetic
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop} {j : V → V} {G : Ground m j} {ρ κ : V}

def Clean (m : V → V → Prop) (C t : V) : Prop :=
  ∀ x, m x t → ∀ y c, Entry m x y c → m y t ∧ ∀ d, Doubleton m d d c → m d C

private def hereditary {n} (x C : Fin n) : HF.Formula n :=
  ex (andF (.mem x.succ 0) (.all (.imp (.mem 0 1)
    (.all (.all (.imp (VonNeumannArithmetic.entry 2 1 0)
      (andF (.mem 1 3) (.all (.imp (doubleton 0 0 1) (.mem 0 C.succ.succ.succ.succ.succ))))))))))

private theorem hereditary_spec {n} (x C : Fin n) (η : Fin n → V) :
    Holds m (hereditary x C) η ↔ ∃ t, m (η x) t ∧ Clean m (η C) t := by
  simp only [hereditary,eval_ex,eval_and,eval_all,eval_imp,eval_mem,eval_entry,eval_doubleton,
    Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem select (h : SatisfiesZFWA0 m j) (L C : V) :
    ∃ A, ∀ x, m x A ↔ m x L ∧ ∃ t, m x t ∧ Clean m C t := by
  obtain ⟨A,hA⟩ := h.separation (n := 1) (hereditary 0 1) (fun _ => C) L
  exact ⟨A,fun x => (hA x).trans (and_congr Iff.rfl (hereditary_spec 0 1 (two x C)))⟩

variable (P : Index G ρ → Order m) {a b : Index G ρ}

def names (a : Index G ρ) : V := (select G.theory a.val.level (P a).carrier).choose

theorem mem (a : Index G ρ) (x : V) :
    m x (names P a) ↔ m x a.val.level ∧ ∃ t, m x t ∧ Clean m (P a).carrier t :=
  (select G.theory a.val.level (P a).carrier).choose_spec x

theorem clean (a : Index G ρ) : Clean m (P a).carrier (names P a) := by
  intro x hx y c e
  obtain ⟨low,t,xt,cl⟩ := (mem P a x).mp hx
  obtain ⟨yt,tags⟩ := cl x xt y c e
  refine ⟨(mem P a y).mpr ⟨?_,t,yt,cl⟩,tags⟩
  let H := Cumulative.ofModel G.theory
  have tr {u v} (hu : m u a.val.level) (hv : m v u) : m v a.val.level :=
    (H.level_spec ..).mpr (H.trans (H.lower hv) ((H.level_spec ..).mp hu))
  obtain ⟨w,⟨s,_,hs,_,hw⟩,wx⟩ := e
  exact tr (tr (tr low wx) ((hw s).mpr (.inl rfl))) ((hs y).mpr (.inl rfl))

theorem early (_ : a < b) : Early (P a) (P b) (names P a) where
  down hx e := (clean P a _ hx _ _ e).1
  tags hx e tag _ := (clean P a _ hx _ _ e).2 _ tag

/-- A set of sufficiently low rank built from earlier names and legitimate
tags already belongs to the selected set of names. -/
theorem intro_name {x : V} (low : m x a.val.level)
    (step : ∀ y c, Entry m x y c → m y (names P a) ∧ ∀ d, Doubleton m d d c → (P a).Valid d) :
    m x (names P a) := by
  let p : HF.Formula 3 := orF (.mem 0 1) (.eq 0 2)
  obtain ⟨t,ht⟩ := G.theory.separation p (two (names P a) x) a.val.level
  have spec (z : V) : m z t ↔ m z (names P a) ∨ z = x := by
    apply (ht z).trans
    change (m z a.val.level ∧ Holds m p (three z (names P a) x)) ↔ _
    rw [show p = orF (.mem 0 1) (.eq 0 2) from rfl,eval_or,eval_mem,eval_eq]
    exact ⟨And.right,fun k => ⟨k.elim (fun hz => ((mem P a z).mp hz).1)
      (fun eq => eq.symm ▸ low),k⟩⟩
  refine (mem P a x).mpr ⟨low,t,(spec x).mpr (.inr rfl),?_⟩
  intro z hz y c he
  have e : m y (names P a) ∧ ∀ d, Doubleton m d d c → (P a).Valid d := by
    rcases (spec z).mp hz with k|rfl
    · exact clean P a z k y c he
    · exact step y c he
  exact ⟨(spec y).mpr (.inl e.1),e.2⟩

theorem increasing (proj : ∀ {a b}, a < b → Projection (P a) (P b))
    (lt : a < b) {x} (hx : m x (names P a)) : m x (names P b) := by
  obtain ⟨low,t,xt,cl⟩ := (mem P a x).mp hx
  refine (mem P b x).mpr ⟨Ordinal.mono (show a.val ≤ b.val from lt.le) low,t,xt,?_⟩
  intro z hz y c he
  obtain ⟨yt,tags⟩ := cl z hz y c he
  exact ⟨yt,fun d hd => ((proj lt).tag (tags d hd) (P b).nonempty.choose_spec).1⟩

theorem shift (D : G.StageSystem ρ κ)
    (carrier : ∀ a, j (P a).carrier = (P (D.next a)).carrier) (a : Index G ρ) :
    j (names P a) = names P (D.next a) := by
  let q : HF.Formula 4 := andF (.mem 0 2) (hereditary 0 3)
  let p : HF.Formula 3 := .all (andF (.imp (.mem 0 1) q) (.imp q (.mem 0 1)))
  have spec (A L C : V) : Holds m p (three A L C) ↔
      ∀ x, m x A ↔ m x L ∧ ∃ t, m x t ∧ Clean m C t := by
    simp only [p,q,eval_all,eval_and,eval_imp,eval_mem,hereditary_spec]
    apply forall_congr'
    intro x
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  have e := (G.theory.elementary p _).mp ((spec _ _ _).mpr (mem P a))
  have eq : j ∘ three (names P a) a.val.level (P a).carrier =
      three (j (names P a)) (D.next a).val.level (P (D.next a)).carrier :=
    funext (Fin.cases rfl fun i => Fin.cases
      ((Map.original G.theory (Cumulative.ofModel G.theory)).level a.val).symm
      (fun _ => carrier a) i)
  rw [eq] at e
  exact (PureZFCore.sentence_spec _ _ _ _ _).mp (G.theory.core .extensionality)
    _ trivial _ trivial fun x _ => ((spec _ _ _).mp e x).trans (mem P _ x).symm

theorem low (D : G.StageSystem ρ κ) (x) (hx : m x (names P D.first)) : m x G.base := by
  let f := Map.original G.theory (Cumulative.ofModel G.theory)
  have le : D.first.val ≤ f.cr := by
    apply le_of_not_gt
    intro lt
    exact f.moves_cr (Ordinal.ext ((G.fixed _).mpr
      ((D.base _ (D.initial.1.descend lt)).mpr lt)))
  exact (G.fixed _).mp (f.fixes x (Ordinal.mono le ((mem P _ x).mp hx).1))

theorem subset {h : SatisfiesZFWA0 m j} {H : Hierarchy m}
    {u v : Ordinal h H} (lt : u < v) {x : V} (sub : ∀ z, m z x → m z u.level) :
    m x v.level := by
  apply (H.level_spec ..).mpr
  apply H.subset sub
  rw [Ordinal.level,H.rank_level,u.fixed,v.fixed]
  exact lt

theorem pair {h : SatisfiesZFWA0 m j} {H : Hierarchy m}
    {u v : Ordinal h H} (lt : u < v) {x y z : V} (hx : m x u.level) (hy : m y u.level)
    (hz : Doubleton m x y z) : m z v.level := by
  refine subset lt fun w hw => ?_
  rcases (hz _).mp hw with rfl|rfl
  · exact hx
  · exact hy

/-- There is room below the later limit ordinal for a singleton,
an ordered pair, and the set of all the ordered pairs. -/
theorem level (proj : ∀ {a b}, a < b → Projection (P a) (P b)) (lt : a < b) :
    m (Listing.name G.theory (names P a)) (names P b) := by
  apply intro_name
  · obtain ⟨δ,ad,db⟩ := Ground.StageSystem.limit b a.val lt
    obtain ⟨ε,de,eb⟩ := Ground.StageSystem.limit b δ db
    refine subset eb fun w hw => ?_
    obtain ⟨x,c,hx,hc,s,t,hs,ht,hw⟩ := (Listing.membership G.theory _ _).mp hw
    have lx := ((mem P a x).mp hx).1
    have lc : m c a.val.level := by
      let H := Cumulative.ofModel G.theory
      exact (H.level_spec ..).mpr (H.subset (fun z hz => (hc z hz).elim)
        ((H.level_spec ..).mp lx))
    exact pair de (pair ad lx lx hs) (pair ad lx lc ht) hw
  · intro y c he
    obtain ⟨hy,hc⟩ := (Listing.entries G.theory _ _ _).mp he
    exact ⟨increasing P proj lt hy,fun d hd => (hc d ((hd d).mpr (.inl rfl))).elim⟩

/-- Complete the data of a system of ground orders by taking rank names. -/
def stageOrders {D : G.StageSystem ρ κ} (B : GroundOrders D) : StageOrders D where
  toGroundOrders := B
  names := names B.P
  early := early B.P
  increasing := increasing B.P B.proj
  level := level B.P B.proj
  shift := shift B.P D B.carrier
  low := low B.P D

end WA0Beeper.Choice.SetForcing.RankNames
