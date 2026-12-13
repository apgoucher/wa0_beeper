import WA0Beeper.Embeddings.Basic
import WA0Beeper.DoughertyJechTrace

/-!
# The set of extendible traces and the operation on subsets of a rank

Separation picks out the subsets of t whose local witnesses extend
through every ordinal. Independently of those witnesses, the formula
for application gives a total operation on subsets of any transitive t.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (T : Ordinal h H → V → Prop) (t : V)

namespace TraceSet

private def test {n} (marker : HF.Formula 2) (q : HF.Formula (n+2)) : HF.Formula (n+2) :=
  let s : Fin (n+2) → Fin (n+4) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  let read : HF.Formula (n+5) := andF (.mem 0 4) (RankCut.readsF 1 0)
  .all (.imp (rename (two 0 0) marker) (ex (andF (rename s q)
    (.all (andF (.imp (.mem 0 3) read) (.imp read (.mem 0 3)))))))

private theorem spec {n} (q : HF.Formula (n+2)) (ρ : Fin n → V)
    (hq : ∀ α g, Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g) (x : V) :
    Holds m (test H.rank_def.choose q) (Fin.cases x (Fin.cases t ρ)) ↔
      ∀ α, ∃ g, T α g ∧ ∀ w, m w x ↔ m w t ∧ RankCut.Reads m g w := by
  let s : Fin (n+2) → Fin (n+4) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  let η : Fin (n+2) → V := Fin.cases x (Fin.cases t ρ)
  have fst (a : V) : (Fin.cases a η : Fin (n+3) → V) ∘ two 0 0 = two a a :=
    funext (Fin.cases rfl fun _ => rfl)
  have snd (a g : V) :
      (Fin.cases g (Fin.cases a η) : Fin (n+4) → V) ∘ s = Fin.cases g (Fin.cases a ρ) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  simp only [test,eval_all,eval_imp,holds_rename,eval_ex,eval_and,eval_mem,RankCut.reads_spec]
  let P (g w : V) := m w t ∧ RankCut.Reads m g w
  change (∀ a, Holds m H.rank_def.choose (Fin.cases a η ∘ two 0 0) →
    ∃ g, Holds m q (Fin.cases g (Fin.cases a η) ∘ s) ∧
      ∀ w, (m w x → P g w) ∧ (P g w → m w x)) ↔ _
  simp only [fst,snd,H.rank_def.choose_spec]
  constructor
  · intro f α
    obtain ⟨g,hg,e⟩ := f α.val α.fixed.symm
    exact ⟨g,(hq α g).mp hg,fun w => ⟨(e w).1,(e w).2⟩⟩
  · intro f a ha
    obtain ⟨g,hg,e⟩ := f ⟨a,ha.symm⟩
    exact ⟨g,(hq ⟨a,ha.symm⟩ g).mpr hg,fun w => ⟨(e w).mp,(e w).mpr⟩⟩

end TraceSet

/-- All traces extendible to every stage form a set. The witnesses for
distinct stages are not required to agree outside the trace. -/
theorem traceSet (tdef : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
    Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g) :
    ∃ s, ∀ x, m x s ↔ ∀ α, ∃ g, T α g ∧ ∀ w, m w x ↔ m w t ∧ RankCut.Reads m g w := by
  obtain ⟨n,q,ρ,hq⟩ := tdef
  obtain ⟨b,_,hb⟩ := ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .powerSet)) t trivial
  obtain ⟨s,hs⟩ := h.separation (TraceSet.test H.rank_def.choose q) (Fin.cases t ρ) b
  refine ⟨s,fun x => (hs x).trans ((and_congr Iff.rfl
    (TraceSet.spec h H T t q ρ hq x)).trans ⟨And.right,fun all => ⟨?_,all⟩⟩)⟩
  obtain ⟨α,_⟩ := Ordinal.above h H t
  obtain ⟨g,_,e⟩ := all α
  exact (hb x trivial).mpr fun w _ hw => ((e w).mp hw).1

/-- The coordinates of a pair in A belong to the second union of A. -/
private theorem coords {A u w : V} (e : Entry m A u w) :
    ∃ p v, m p A ∧ m v p ∧ m w v := by
  obtain ⟨p,⟨s,v,_,hv,hp⟩,mem⟩ := e
  exact ⟨p,v,mem,(hp v).mpr (.inr rfl),(hv w).mpr (.inr rfl)⟩

include h

private theorem upper (x : V) : ∃ y, ∀ a b, m a b → m b x → m a y := by
  obtain ⟨y,_,hy⟩ := ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .union)) x trivial
  exact ⟨y,fun a b ha hb => (hy a trivial).mpr ⟨b,trivial,hb,ha⟩⟩

theorem operation_exists (A B : V) :
    ∃! z, Holds m RankCut.operationFormula (three A B z) := by
  obtain ⟨a,ha⟩ := upper h A
  obtain ⟨b,hb⟩ := upper h a
  have bound (w) (e : RankCut.Product m A B w) : m w b := by
    obtain ⟨_,e,_⟩ := e
    obtain ⟨p,v,l,q,r⟩ := coords e
    exact hb w v r (ha v p q l)
  obtain ⟨z,hz⟩ := h.separation (RankCut.productF 1 2 0) (two A B) b
  have e (w) : m w z ↔ RankCut.Product m A B w :=
    (hz w).trans ((and_congr Iff.rfl (RankCut.product_spec (m := m) 1 2 0 (three w A B))).trans
      ⟨And.right,fun p => ⟨bound _ p,p⟩⟩)
  simp only [RankCut.operationFormula,eval_all,eval_and,eval_imp,eval_mem,RankCut.product_spec]
  refine ⟨z,fun w => ⟨(e w).mp,(e w).mpr⟩,fun y hy => ?_⟩
  exact ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    y trivial z trivial fun w _ => (Iff.intro (hy w).1 (hy w).2).trans (e w).symm

noncomputable def operation (h : SatisfiesZFWA0 m j) (A B : V) : V :=
  (operation_exists h A B).exists.choose

theorem operation_iff (A B z : V) :
    Holds m RankCut.operationFormula (three A B z) ↔ operation h A B = z := by
  have valid : Holds m RankCut.operationFormula (three A B (operation h A B)) :=
    (operation_exists h A B).exists.choose_spec
  exact ⟨fun e => (operation_exists h A B).unique valid e,fun e => e ▸ valid⟩

theorem operation_mem (A B w : V) :
    m w (operation h A B) ↔ RankCut.Product m A B w := by
  have valid := (operation_iff h A B _).mpr rfl
  simp only [RankCut.operationFormula,eval_all,eval_and,eval_imp,eval_mem,RankCut.product_spec] at valid
  exact ⟨(valid w).1,(valid w).2⟩

/-- Transitivity alone suffices. Only A needs to be a subset of t. -/
theorem operation_sub (trans : ∀ {x y}, m y t → m x y → m x t) (A B : V)
    (hA : ∀ w, m w A → m w t) : ∀ w, m w (operation h A B) → m w t := by
  intro w hw
  obtain ⟨_,e,_⟩ := (operation_mem h ..).mp hw
  obtain ⟨p,v,l,q,r⟩ := coords e
  exact trans (trans (hA _ l) q) r

end WA0Beeper.DoughertyJech.Embeddings
