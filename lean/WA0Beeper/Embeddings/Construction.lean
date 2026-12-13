import WA0Beeper.Embeddings.Window
import WA0Beeper.Embeddings.LocalSyntax
import WA0Beeper.Embeddings.PartialFamily
import WA0Beeper.Embeddings.Restriction

/-!
# Application of certified partial embeddings

For a fixed cutoff γ, store just a graph on Vγ. To qualify at height α
it must extend to a map between two sets correct for a finite list of
formulas, with the source containing Vα and the next critical level.
To apply A to B, take A large enough to contain both sets for B and
its certifying graph. Their images give the new certificate.
-/

noncomputable section
set_option autoImplicit false
namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m} {k : Nat}
  {α β : Ordinal h H} {a b : V}

private def tests (h : SatisfiesZFWA0 m j) (H : Hierarchy m) : Fragment :=
  ⟨3,Relations.certificateFormula⟩ :: ⟨3,restrictF⟩ :: ⟨1,functional 0⟩ ::
    ⟨3,VonNeumannArithmetic.entry 0 1 2⟩ :: (windowTests ++ partialFragment h H)

private theorem lowered {U : V} {L : Fragment} (u : Window m L U)
    (le : α ≤ β) (inside : m β.level U) : m α.level U := by
  rcases le with lt | rfl
  · exact u.trans inside (((realization h H).level_mem ..).mpr lt)
  · exact inside

private structure Box (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    (α : Ordinal h H) (r : V) where
  U : V
  W : V
  g : V
  u : Window m (tests h H) U
  w : Window m (tests h H) W
  cert : Holds m Relations.certificateFormula (three U W g)
  top : m α.level U
  base : m (cutoff h H (k+1)).level U
  res : Restricts m g (cutoff h H k).level r

private theorem box_spec (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    (α : Ordinal h H) (r : V) :
    Holds m (localDataFormula (windowF (tests h H)) Relations.certificateFormula
      restrictF H.level_def.choose)
      (Fin.cases r (three α.val (cutoff h H k).level (cutoff h H (k+1)).level)) ↔
    Nonempty (Box h H k α r) := by
  rw [localData_spec]
  constructor
  · rintro ⟨U,W,g,s,u,w,f,level,top,base,res⟩
    rw [(H.level_def.choose_spec ..).mp level] at top
    exact ⟨U,W,g,(window_spec ..).mp u,(window_spec ..).mp w,f,top,base,
      (restrict_spec ..).mp res⟩
  · rintro ⟨D⟩
    exact ⟨D.U,D.W,D.g,α.level,(window_spec ..).mpr D.u,(window_spec ..).mpr D.w,
      D.cert,(H.level_def.choose_spec ..).mpr rfl,D.top,D.base,(restrict_spec ..).mpr D.res⟩

private theorem Box.extensionAt (D : Box h H k α a) (δ : Ordinal h H)
    (high : cutoff h H k < δ) (inside : m δ.level D.U) :
    ∃ A : Extension h H k a, A.height = δ ∧ Relations.Certificate m D.U D.W A.map.fn ∧
      ∀ x, m x D.U → ∀ y, Entry m D.g x y ↔ A.map.fn x = y := by
  obtain ⟨f,cert,read⟩ := Relations.certificate_of_formula _ _ _ D.cert
  have look (x) (hx : m x D.U) := read x (fun _ => D.u.trans hx)
  have keep : Respects m D.U f (partialFragment h H) := by
    intro n φ hp
    apply D.u.respects D.w h cert φ
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp))))
  obtain ⟨P,rfl⟩ := extendPartial h H δ D.U D.g f inside D.u.trans look keep
  have gr := graph_of_restrict D.res
    (fun x hx => look x (D.u.trans (lowered D.u high.le inside) hx))
  exact ⟨⟨δ,high,P,gr⟩,rfl,cert,look⟩

private theorem initialBox (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    (rich : ∀ x, ∃ U, m x U ∧ Window m (tests h H) U) (α : Ordinal h H) :
    Nonempty (Box h H k α ((Map.original h H).graph (cutoff h H k))) := by
  let γ := cutoff h H k
  let η := cutoff h H (k+1)
  obtain ⟨U,inU,u⟩ := rich (max α η).level
  have w : Window m (tests h H) (j U) := (window_spec ..).mp
    ((h.elementary (windowF (tests h H)) (fun _ => U)).mp ((window_spec ..).mpr u))
  obtain ⟨g,cert,read⟩ := certGraph h H (Map.original h H) U u.trans
  have base := lowered u (le_max_right α η) inU
  have low := lowered u ((cutoff_mono h H (Nat.lt_succ_self k)).le) base
  exact ⟨U,j U,g,u,w,cert,lowered u (le_max_left ..) inU,base,
    restrict_of_graph ((Map.original h H).spec γ)
      (fun x hx => read x (fun _ => u.trans (u.trans low hx)))⟩


private theorem moveThree {U x y z : V} {f : V → V} {p : HF.Formula 3}
    (keep : Preserves m U f p) (hx : m x U) (hy : m y U) (hz : m z U)
    (hp : Holds m p (three x y z)) : Holds m p (three (f x) (f y) (f z)) := by
  have e : f ∘ three x y z = three (f x) (f y) (f z) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  rw [← e]
  exact keep _ (Fin.cases hx fun i => Fin.cases hy (fun _ => hz) i) hp

private theorem Box.bound (D : Box h H k α b) :
    ∃ τ : Ordinal h H, α < τ ∧ cutoff h H (k+1) < τ ∧
      m D.U τ.level ∧ m D.W τ.level ∧ m D.g τ.level := by
  obtain ⟨u,hu⟩ := Ordinal.above h H D.U
  obtain ⟨w,hw⟩ := Ordinal.above h H D.W
  obtain ⟨g,hg⟩ := Ordinal.above h H D.g
  let τ := max u (max w g)
  have sub {x y} (hy : m y τ.level) (hx : m x y) : m x τ.level :=
    (H.level_spec ..).mpr (H.trans (H.lower hx) ((H.level_spec ..).mp hy))
  have low : m D.U τ.level := Ordinal.mono (le_max_left ..) hu
  exact ⟨τ,((realization h H).level_mem ..).mp (sub low D.top),
    ((realization h H).level_mem ..).mp (sub low D.base),low,
    Ordinal.mono (le_trans (le_max_left ..) (le_max_right ..)) hw,
    Ordinal.mono (le_trans (le_max_right ..) (le_max_right ..)) hg⟩

private theorem applyBox (D : Box h H k α b) :
    ∃ B : Extension h H k b, ∃ τ, ∀ a, Nonempty (Box h H k τ a) →
      ∃ A : Extension h H k a, ∃ c, Nonempty (Box h H k α c) ∧
        ∃ C : Extension h H k c, LocalProduct A B C := by
  let γ := cutoff h H k
  let η := cutoff h H (k+1)
  have up : γ < η := cutoff_mono h H (Nat.lt_succ_self k)
  obtain ⟨B,hB,bcert,readB⟩ := D.extensionAt η up D.base
  obtain ⟨τ,ατ,ητ,hu,hw,hg⟩ := D.bound
  refine ⟨B,τ,?_⟩
  rintro a ⟨E⟩
  obtain ⟨A,hA,acert,_⟩ := E.extensionAt τ (lt_trans up ητ) E.top
  let f := A.map.fn
  have small {x} (hx : m x τ.level) : m x E.U := E.u.trans E.top hx
  have keep : Respects m E.U A.map.fn (tests h H) := E.u.respects E.w h acert
  have cl : ∀ p ∈ windowTests, p ∈ tests h H :=
    fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))
  have u := E.u.image E.w D.u cl h acert (small hu)
  have w := E.u.image E.w D.w cl h acert (small hw)
  have image {δ : Ordinal h H} (lt : δ < τ) (low : m δ.level D.U) :
      m (A.map.act δ).level (f D.U) := by
    rw [← A.map.level δ (by rwa [hA])]
    exact (acert.member _ _ (E.u.trans (small hu) low)
      (fun _ => E.u.trans (small hu))).mp low
  have moved := image ητ D.base
  have ge : η ≤ A.map.act η := A.map.inflationary _ (by rwa [hA])
  have cert := moveThree (keep Relations.certificateFormula List.mem_cons_self)
    (small hu) (small hw) (small hg) D.cert
  obtain ⟨c,res,_⟩ := exists_restriction h (f D.g) γ.level
  let F : Box h H k α c := ⟨f D.U,f D.W,f D.g,u,w,cert,
    lowered u (A.map.inflationary _ (by rwa [hA])) (image ατ D.top),lowered u ge moved,res⟩
  obtain ⟨C,hC,_,readC⟩ := F.extensionAt _ (lt_of_lt_of_le up ge) moved
  refine ⟨A,c,⟨F⟩,C,?_,?_⟩
  · intro δ le r graph
    have low := lowered D.u (le_trans le up.le) D.base
    have rr := restrict_of_graph graph (fun x hx => readB x (D.u.trans low hx))
    have hr : m r τ.level := intersection_mem h
      (fun hy sub => (H.level_spec ..).mpr (H.subset sub ((H.level_spec ..).mp hy))) hg rr
    have func : Functional m r := fun x y z e d =>
      ((graph.lookup x y).mp e).2.symm.trans ((graph.lookup x z).mp d).2
    have single := keep (functional 0 : HF.Formula 1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ => r) (fun _ => small hr) ((eval_functional ..).mpr func)
    refine ⟨by rwa [hA],(eval_functional ..).mp single,?_⟩
    intro above x y hx
    have movedR := moveThree (keep restrictF (List.mem_cons_of_mem _ List.mem_cons_self))
      (small hg) (E.u.trans (small hu) low) (small hr) ((restrict_spec ..).mpr rr)
    rw [A.map.level δ (by rw [hA]; exact lt_of_le_of_lt le (lt_trans up ητ))] at movedR
    rw [res.1 x y,((restrict_spec ..).mp movedR).1 x y,and_iff_right hx,
      and_iff_right (Ordinal.mono above hx)]
  · intro X below
    have hx : m X η.level := hB ▸ B.low below
    have inside := D.u.trans D.base hx
    have bx := bcert.low _ inside
    have ax : m (f X) (A.map.act η).level := by
      rw [← A.map.level η (by rwa [hA])]
      exact (acert.member _ _ (E.u.trans (small hu) inside)
        (fun _ hy => E.u.trans (small hu) (D.u.trans D.base hy))).mp hx
    have low : m (B.map.fn X) τ.level :=
      (H.level_spec ..).mpr (H.trans (H.lower bx) ((H.level_spec ..).mp hw))
    refine ⟨by rwa [hA],by rw [hC]; exact ax,?_⟩
    have hit := moveThree (keep (VonNeumannArithmetic.entry 0 1 2 : HF.Formula 3)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))) (small hg) (E.u.trans (small hu) inside) (small low)
      ((eval_entry ..).mpr ((readB _ inside _).mpr rfl))
    exact (readC _ (u.trans moved ax) _).mp ((eval_entry ..).mp hit)

/-- The local predicate and its application law are obtained uniformly
in the cutoff from cofinally many correct sets. -/
theorem partialFamily (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (k : Nat)
    (rich : ∀ L : Fragment, ∀ x, ∃ U, m x U ∧ Window m L U) :
    Nonempty (PartialFamily h H k) := by
  refine ⟨fun α g => Nonempty (Box h H k α g),
    ⟨2,localDataFormula (windowF (tests h H)) Relations.certificateFormula restrictF
      H.level_def.choose,two (cutoff h H k).level (cutoff h H (k+1)).level,box_spec h H k⟩,
    initialBox h H k (rich _),?_,fun _ _ e => applyBox e.some⟩
  rintro α δ g le ⟨D⟩
  exact ⟨{ D with top := lowered D.u le D.top }⟩

end WA0Beeper.DoughertyJech.Embeddings

