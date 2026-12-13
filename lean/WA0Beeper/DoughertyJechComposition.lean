import WA0Beeper.DoughertyJechRealization

/-!
# Composition for the comparison charts

For a pair (f,x) in a lower level, read y = g(f), α = y(x), ξ = r(α).
Keep only rows whose intermediate α and final ξ are ordinal names. The
entire graph is obtained by Separation, first using a bound determined
by the rank of r. If the outputs are bounded below the critical iterate,
then the graph belongs to that same iterate.
-/

namespace WA0Beeper.DoughertyJech.RankEmbeddings.Realization

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open Theory (Omega)

variable {E O : Type*} {V : Type} [LinearOrder O]
  {F : RankEmbeddings E O V} {m : V → V → Prop} {H : Choice.Hierarchy m}
  {j : V → V} (D : F.Realization m H) (h : SatisfiesZFWA0 m j)

private def row (F : RankEmbeddings E O V) (δ : O) (g r f x : V) (ξ : O) : Prop :=
  F.inLevel δ f ∧ F.inLevel δ x ∧
    ∃ α, F.Observe g f x α ∧ F.applies r (F.name α) (F.name ξ)

private def coded (F : RankEmbeddings E O V) (m : V → V → Prop)
    (δ : O) (g r w : V) : Prop :=
  ∃ f x p ξ, Ordered m f x p ∧ Ordered m p (F.name ξ) w ∧ row F δ g r f x ξ

private def appF {n} (g x y : Fin n) : HF.Formula n :=
  andF (VonNeumannArithmetic.functional g) (VonNeumannArithmetic.entry g x y)

/-- The innermost variables are ξ, α, y, p, x, f. Then come w, the
candidate ordered pair, the level containing f and x, and g and r. -/
private def graphF (ord : HF.Formula 1) : HF.Formula 4 :=
  ex <| ex <| ex <| ex <| ex <| ex <|
    andF (.mem 5 7) <| andF (.mem 4 7) <|
    andF (ordered 5 4 3) <| andF (ordered 3 0 6) <|
    andF (rename (fun _ => 0) ord) <| andF (rename (fun _ => 1) ord) <|
    andF (appF 8 5 2) <| andF (appF 2 4 1) (appF 9 1 0)

include D

private theorem graphF_spec (δ : O) (g r w : V) :
    Holds m (graphF (D.atoms h).ordinal)
      (Fin.cases w (three (H.level (F.name δ)) g r)) ↔ coded F m δ g r w := by
  simp only [graphF,eval_ex,eval_and,eval_mem,eval_ordered,holds_rename,appF,
    eval_functional,eval_entry]
  change (∃ f x p y b z, m f (H.level (F.name δ)) ∧ m x (H.level (F.name δ)) ∧
    Ordered m f x p ∧ Ordered m p z w ∧
    Holds m (D.atoms h).ordinal (fun _ => z) ∧ Holds m (D.atoms h).ordinal (fun _ => b) ∧
    (Functional m g ∧ Entry m g f y) ∧ (Functional m y ∧ Entry m y x b) ∧
    (Functional m r ∧ Entry m r b z)) ↔ _
  simp only [(D.atoms h).ordinal_spec, ← D.application, ← D.level]
  constructor
  · rintro ⟨f,x,p,y,_,_,hf,hx,hp,hw,⟨ξ,rfl⟩,⟨α,rfl⟩,a,b,c⟩
    exact ⟨f,x,p,ξ,hp,hw,hf,hx,α,⟨y,a,b⟩,c⟩
  · rintro ⟨f,x,p,ξ,hp,hw,hf,hx,α,⟨y,a,b⟩,c⟩
    exact ⟨f,x,p,y,_,_,hf,hx,hp,hw,⟨ξ,rfl⟩,⟨α,rfl⟩,a,b,c⟩

private theorem low_member {α : O} {x y : V} (hy : F.inLevel α y) (hx : m x y) :
    F.inLevel α x := by
  rw [D.level,H.level_spec] at hy ⊢
  exact H.trans (H.lower hx) hy

private theorem low_value {α : O} {g x y : V} (hg : F.inLevel α g) (app : F.applies g x y) :
    F.inLevel α y := by
  obtain ⟨_,p,⟨s,t,_,ht,hp⟩,mem⟩ := (D.application ..).mp app
  have lp := D.low_member hg mem
  have lt := D.low_member lp ((hp t).mpr (Or.inr rfl))
  exact D.low_member lt ((ht y).mpr (Or.inr rfl))

private theorem low_doubleton {α β : O} {x y p : V} (lt : α < β)
    (hx : F.inLevel α x) (hy : F.inLevel α y) (hp : Doubleton m x y p) :
    F.inLevel β p := by
  rw [D.level,H.level_spec]
  apply H.subset (x := H.level (F.name α)) _ ((H.level_spec ..).mp ((D.level_mem ..).mpr lt))
  intro z hz
  rcases (hp z).mp hz with rfl|rfl
  · exact (D.level ..).mp hx
  · exact (D.level ..).mp hy

private theorem low_pair {α β γ : O} {x y p : V} (lt : α < β) (lt' : β < γ)
    (hx : F.inLevel α x) (hy : F.inLevel α y) (hp : Ordered m x y p) :
    F.inLevel γ p := by
  obtain ⟨s,t,hs,ht,hp⟩ := hp
  exact D.low_doubleton lt' (D.low_doubleton lt hx hx hs) (D.low_doubleton lt hx hy ht) hp

/-- Four successor steps suffice for a nested ordered pair. The same
argument works in the full hierarchy and below a limit ordinal. -/
private theorem graph_bound {A : O → Prop} (up : ∀ α, A α → ∃ β, α < β ∧ A β)
    {δ η : O} (le : δ ≤ η) (inA : A η) {g r : V}
    (low : ∀ f x ξ, row F δ g r f x ξ → F.inLevel η (F.name ξ)) :
    ∃ ε, A ε ∧ ∀ w, coded F m δ g r w → F.inLevel ε w := by
  obtain ⟨a,h₁,ha⟩ := up η inA
  obtain ⟨b,h₂,hb⟩ := up a ha
  obtain ⟨c,h₃,hc⟩ := up b hb
  obtain ⟨e,h₄,he⟩ := up c hc
  refine ⟨e,he,?_⟩
  rintro w ⟨f,x,p,ξ,hp,hw,hrow⟩
  have lp := D.low_pair h₁ h₂ (D.levels le hrow.1) (D.levels le hrow.2.1) hp
  exact D.low_pair h₃ h₄ lp (D.levels (lt_trans h₁ h₂).le (low f x ξ hrow)) hw

include h in
private theorem graph_exists (δ : O) (g r : V) :
    ∃ c, ∀ w, m w c ↔ coded F m δ g r w := by
  have up (α : O) (_ : True) : ∃ β, α < β ∧ True := by
    obtain ⟨β,cover⟩ := F.covers (F.name α)
    exact ⟨β,(F.name_mem ..).mp (cover β le_rfl),trivial⟩
  obtain ⟨ν,hr⟩ := F.covers r
  obtain ⟨ε,_,bound⟩ := D.graph_bound (A := fun _ => True) up (le_max_left δ ν) trivial
    (g := g) (r := r) (fun _ _ _ hr' => by
      obtain ⟨α,_,app⟩ := hr'.2.2
      exact D.low_value (hr _ (le_max_right ..)) app)
  obtain ⟨c,hc⟩ := h.separation (graphF (D.atoms h).ordinal) (three (H.level (F.name δ)) g r)
    (H.level (F.name ε))
  refine ⟨c,fun w => (hc w).trans ?_⟩
  exact (and_congr (D.level ..).symm (D.graphF_spec h δ g r w)).trans
    ⟨And.right,fun hw => ⟨bound w hw,hw⟩⟩

private theorem unique {g x y z : V} (a : F.applies g x y) (b : F.applies g x z) : y = z := by
  obtain ⟨func,hy⟩ := (D.application ..).mp a
  exact func x y z hy ((D.application ..).mp b).2

private theorem row_unique {δ : O} {g r f x : V} {ξ ξ' : O} (u : row F δ g r f x ξ)
    (v : row F δ g r f x ξ') : F.name ξ = F.name ξ' := by
  obtain ⟨α,⟨y,a,b⟩,c⟩ := u.2.2
  obtain ⟨α',⟨y',a',b'⟩,c'⟩ := v.2.2
  have e := D.unique a a'
  subst y'
  rw [D.unique b b'] at c
  exact D.unique c c'

omit D in
private theorem entry_read {δ : O} {g r c p z : V}
    (hc : ∀ w, m w c ↔ coded F m δ g r w) (entry : Entry m c p z) :
    ∃ f x ξ, Ordered m f x p ∧ z = F.name ξ ∧ row F δ g r f x ξ := by
  obtain ⟨w,hw,mem⟩ := entry
  obtain ⟨f,x,u,ξ,hu,hw',r⟩ := (hc w).mp mem
  obtain ⟨rfl,e⟩ := Omega.ordered_injective hw hw'
  exact ⟨f,x,ξ,hu,e,r⟩

private theorem graph_spec {δ : O} {g r c : V}
    (hc : ∀ w, m w c ↔ coded F m δ g r w) (f x : V) (ξ : O) :
    F.applies c (D.pair h f x) (F.name ξ) ↔ row F δ g r f x ξ := by
  have func : Functional m c := by
    intro p y z ey ez
    obtain ⟨f,x,ξ,hp,rfl,u⟩ := entry_read hc ey
    obtain ⟨f',x',ξ',hp',rfl,v⟩ := entry_read hc ez
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective hp hp'
    exact D.row_unique u v
  have ord : Ordered m f x (D.pair h f x) := (D.pair_spec h ..).mpr rfl
  rw [D.application,and_iff_right func]
  constructor
  · intro e
    obtain ⟨f',x',ξ',hp,eq,u⟩ := entry_read hc e
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ord hp
    exact F.injective eq ▸ u
  · intro u
    let w := D.pair h (D.pair h f x) (F.name ξ)
    have hw : Ordered m (D.pair h f x) (F.name ξ) w := (D.pair_spec h ..).mpr rfl
    exact ⟨w,hw,(hc w).mpr ⟨f,x,_,ξ,ord,hw,u⟩⟩

/-- Composition required for the internal Laver–Steel descent. The
condition on the range is used only to put the graph below the cutoff. -/
theorem compose (a : E) (k : Nat) :
    ∀ δ < (F.act a)^[k] (F.cr a), ∀ g r : V, ∃ c,
    (∀ f x ξ, F.applies c (D.pair h f x) (F.name ξ) ↔
      F.inLevel δ f ∧ F.inLevel δ x ∧
        ∃ α, F.Observe g f x α ∧ F.applies r (F.name α) (F.name ξ)) ∧
    ∀ β < (F.act a)^[k] (F.cr a),
      (∀ f x ξ, F.applies c (D.pair h f x) (F.name ξ) → ξ < β) →
      F.inLevel ((F.act a)^[k] (F.cr a)) c := by
  intro δ lt g r
  obtain ⟨c,hc⟩ := D.graph_exists h δ g r
  refine ⟨c,D.graph_spec h hc,?_⟩
  intro β below bounded
  let γ := (F.act a)^[k] (F.cr a)
  obtain ⟨ε,lε,low⟩ := D.graph_bound (A := fun α => α < γ) (D.iterate_limit h a k)
    (le_max_left δ β) (max_lt lt below) (g := g) (r := r)
    (fun f x ξ r' => (F.name_mem ..).mpr
      (lt_of_lt_of_le (bounded f x ξ ((D.graph_spec h hc f x ξ).mpr r')) (le_max_right ..)))
  let C := D.cut h a k
  apply (C.low c).mp
  apply C.subsets ((D.level_mem ..).mpr lε)
  exact fun w hw => (D.level ..).mp (low w ((hc w).mp hw))

end WA0Beeper.DoughertyJech.RankEmbeddings.Realization
