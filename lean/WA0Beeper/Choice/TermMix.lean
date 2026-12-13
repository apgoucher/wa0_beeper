import WA0Beeper.Choice.Mixing
import WA0Beeper.Choice.TermCut

/-!
# Mixing an indexed family of term conditions

Each selected later condition contributes the rows above c, with its
selecting condition added to each guard. The family of contributing
conditions has bounded rank by regularity, since it is indexed by pairs
from the old carrier and the index set.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds two)
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)

def Chosen (P Q : Order m) (X f i p q : V) :=
  m i X ∧ P.Valid p ∧ Q.Valid q ∧ ∃ w, Ordered m i p w ∧ Entry m f w q

def Mixed (P Q : Order m) (c X f w : V) :=
  ∃ i p q σ k y a, Chosen P Q X f i p q ∧ m c σ ∧ Has m q σ k y a ∧
    Row m w σ k y (joinSet h a p)

def chosenF {n} (B C X f i p q : Fin n) : HF.Formula n :=
  andF (.mem i X) (andF (.mem p B) (andF (.mem q C)
    (ex (andF (ordered i.succ p.succ 0) (entry f.succ 0 q.succ)))))

private def mixedF : HF.Formula 6 :=
  -- The slots inside are [b,a,y,k,σ,q,p,i,w,P.carrier,Q.carrier,c,X,f].
  ex (ex (ex (ex (ex (ex (ex (ex
    (andF (chosenF 9 10 12 13 7 6 5) (andF (.mem 11 4) (andF (hasF 5 4 3 2 1)
      (andF (unionF 1 6 0) (rowF 8 4 3 2 0))))))))))))

private theorem eval_mixed (P Q : Order m) (c X f w : V) :
    Holds m mixedF (Fin.cases w (Atomic.five P.carrier Q.carrier c X f)) ↔
      Mixed h P Q c X f w := by
  have eq (a p b : V) : UnionOf m a p b ↔ b = joinSet h a p := by
    constructor
    · intro u
      exact (PureZFCore.sentence_spec ..).mp (h.core .extensionality)
        _ trivial _ trivial fun z _ => (u z).trans (join_spec h a p z).symm
    · rintro rfl
      exact join_spec h a p
  simp only [mixedF,chosenF,eval_ex,eval_and,eval_mem,eval_has,eval_union,eq,eval_row,
    eval_ordered,eval_entry]
  change (∃ i p q σ k y a b, Chosen P Q X f i p q ∧ m c σ ∧ Has m q σ k y a ∧
    b = joinSet h a p ∧ Row m w σ k y b) ↔ _
  constructor
  · rintro ⟨i,p,q,σ,k,y,a,b,choice,lt,row,rfl,e⟩
    exact ⟨i,p,q,σ,k,y,a,choice,lt,row,e⟩
  · rintro ⟨i,p,q,σ,k,y,a,choice,lt,row,e⟩
    exact ⟨i,p,q,σ,k,y,a,_,choice,lt,row,rfl,e⟩

variable {P Q : Order m} {c X f u z δ : V}

/-- Passing from the original row to a mixed row requires only finitely
many rank increases. The same bound works with no ceiling and below any
limit stage. -/
private theorem mixed_bound (B : V → Prop) (step : ∀ a, B a → ∃ b, m a b ∧ B b)
    {α : V} (ha : B α)
    (heads : ∀ p, P.Valid p → m p ((ofModel h).level α))
    (tails : ∀ i p q, Chosen P Q X f i p q → m q ((ofModel h).level α)) :
    ∃ β, B β ∧ ∀ w, Mixed h P Q c X f w → m w ((ofModel h).level β) := by
  let H := ofModel h
  obtain ⟨b,ab,hb⟩ := step _ ha
  obtain ⟨d,bd,hd⟩ := step _ hb
  obtain ⟨e,de,he⟩ := step _ hd
  obtain ⟨g,eg,hg⟩ := step _ he
  obtain ⟨t,gt,ht⟩ := step _ hg
  have inner {x y w} (hx : m x (H.level b)) (hy : m y (H.level b))
      (o : Ordered m x y w) : m w (H.level e) := by
    obtain ⟨s,r,hs,hr,hw⟩ := o
    exact H.pair_level de (H.pair_level bd hx hx hs) (H.pair_level bd hx hy hr) hw
  refine ⟨t,ht,?_⟩
  rintro w ⟨i,p,q,σ,k,y,a,choice,_,⟨v,vq,row⟩,l,r,hl,hr,s,d',hs,hd',hw⟩
  obtain ⟨lo,li,ly,la⟩ := row.down (H.down (tails i p q choice) vq)
  have join : m (joinSet h a p) (H.level b) := by
    apply H.subset_level ab
    intro x hx
    exact ((join_spec h a p x).mp hx).elim (H.down la) (H.down (heads _ choice.2.1))
  have left := inner (H.level_mono ab lo) (H.level_mono ab li) hl
  have right := inner (H.level_mono ab ly) join hr
  exact H.pair_level gt (H.pair_level eg left left hs) (H.pair_level eg left right hd') hw

theorem mix_exists (P Q : Order m) (c X f u : V) :
    ∃ z, ∀ w, m w z ↔ m w u ∨ Mixed h P Q c X f w := by
  let H := ofModel h
  let α := joinSet h P.carrier Q.carrier
  have step (a : V) (_ : True) : ∃ b, m a b ∧ True := by
    obtain ⟨b,hb⟩ := Omega.doubleton h a a
    exact ⟨b,(hb a).mpr (.inl rfl),trivial⟩
  have heads (p) (hp : P.Valid p) : m p (H.level α) :=
    (H.level_spec ..).mpr (H.lower ((join_spec h _ _ p).mpr (.inl hp)))
  have tails (i p q) (choice : Chosen P Q X f i p q) : m q (H.level α) :=
    (H.level_spec ..).mpr (H.lower ((join_spec h _ _ q).mpr (.inr choice.2.2.1)))
  obtain ⟨β,_,bound⟩ := mixed_bound h (c := c) (fun _ => True) step trivial heads tails
  obtain ⟨a,ha⟩ := h.separation mixedF (Atomic.five P.carrier Q.carrier c X f) (H.level β)
  refine ⟨joinSet h u a,fun w => (join_spec h u a w).trans (or_congr Iff.rfl ?_)⟩
  apply (ha w).trans
  exact (and_congr Iff.rfl (eval_mixed h P Q c X f w)).trans
    ⟨And.right,fun e => ⟨bound _ e,e⟩⟩

/-- All contributing conditions are bounded in rank. Apply regularity
to a level containing X × P. A given input contributes at most one
condition, and inputs outside the domain contribute nothing. -/
theorem chosen_bound (reg : WA0Beeper.Choice.Regular (ofModel h) δ)
    (hp : m P.carrier ((ofModel h).level δ)) (hx : m X ((ofModel h).level δ))
    (low : ∀ q, Q.Valid q → m q ((ofModel h).level δ)) (fn : Functional m f) :
    ∃ β, m β δ ∧ ∀ i p q, Chosen P Q X f i p q → m q ((ofModel h).level β) := by
  let H := ofModel h
  obtain ⟨α,ha,xα,pα⟩ := reg.bound_two h hx hp
  obtain ⟨γ,hg,bound⟩ := reg.ordered_bound ha
  have small : m (H.level γ) (H.level δ) :=
    (H.level_spec ..).mpr (by rw [H.rank_level]; exact H.lower hg)
  let R (d q) := Entry m f d q ∧ Q.Valid q
  let φ : HF.Formula 4 := andF (entry 2 0 1) (.mem 1 3)
  obtain ⟨β,hb,below⟩ := reg.union_rank h small φ (two f Q.carrier) R (by
    intro d q
    rw [eval_and,eval_entry,eval_mem]
    rfl) (by
    intro d _
    by_cases yes : ∃ q, R d q
    · obtain ⟨q,e,v⟩ := yes
      obtain ⟨a,lt,lo⟩ := reg.level_bound h (low _ v)
      exact ⟨a,lt,fun r hr => fn d q r e hr.1 ▸ lo⟩
    · exact ⟨γ,hg,fun q hq => (yes ⟨q,hq⟩).elim⟩)
  refine ⟨β,hb,?_⟩
  rintro i p q ⟨hi,pv,qv,d,o,e⟩
  exact below d (bound i p d o (H.down xα hi) (H.down pα pv)) q ⟨e,qv⟩

theorem mix_low (reg : WA0Beeper.Choice.Regular (ofModel h) δ)
    (hp : m P.carrier ((ofModel h).level δ)) (hu : m u ((ofModel h).level δ))
    (hx : m X ((ofModel h).level δ))
    (low : ∀ q, Q.Valid q → m q ((ofModel h).level δ)) (fn : Functional m f)
    (spec : ∀ w, m w z ↔ m w u ∨ Mixed h P Q c X f w) :
    m z ((ofModel h).level δ) := by
  let H := ofModel h
  have level {β} (hb : m β δ) : m (H.level β) (H.level δ) :=
    (H.level_spec ..).mpr (by rw [H.rank_level]; exact H.lower hb)
  obtain ⟨β,hb,below⟩ := chosen_bound h reg hp hx low fn
  obtain ⟨α,ha,pα,qα⟩ := reg.bound_two h hp (level hb)
  obtain ⟨γ,hg,bound⟩ := mixed_bound h (P := P) (Q := Q) (c := c) (X := X) (f := f)
    (fun a => m a δ) reg.limit ha (fun _ v => H.down pα v)
    (fun i p q e => H.down qα (below i p q e))
  exact reg.union_low h hu (level hg) fun w hw => ((spec w).mp hw).imp id (bound w)

end WA0Beeper.Choice.SetForcing.Term
