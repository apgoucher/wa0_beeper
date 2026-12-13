import WA0Beeper.Choice.TermLaws
import WA0Beeper.Choice.ListingRows

/-!
# Collapse enumerations from term conditions

A row with empty antecedent is active at every earlier condition. Add
such a row at a fresh index to enumerate any given ground set of low
rank. Two promises at the same index agree whenever the conditions
are compatible, as witnessed by the restriction of a common extension.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Extension
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) {δ σ p q t : V}
local notation "H" => ofModel h
local notation "Reg" => WA0Beeper.Choice.Regular H

theorem weaken_target (reg : Reg δ) (le : Below h δ t q)
    (low : m p ((ofModel h).level δ)) (sub : ∀ z, m z p → m z q) : Below h δ t p := by
  obtain ⟨ht,_,keep⟩ := (below_iff h reg).mp le
  refine (below_iff h reg).mpr ⟨ht,low,?_⟩
  rintro τ lt k r rr i y ⟨a,⟨w,hw,o⟩,e⟩
  exact keep τ lt k r rr i y ⟨a,⟨w,sub _ hw,o⟩,e⟩

theorem insert_unconditional (reg : Reg δ) (coord : Coordinate H σ)
    (lt : m σ δ) {y} (hy : m y ((ofModel h).level σ)) (hp : Valid h δ p) :
    ∃ q i ε, Below h δ q p ∧ m i σ ∧ Empty m ε ∧ Has m q σ i y ε := by
  let O := omegaOfZF h
  obtain ⟨pl,raw,test⟩ := (valid_iff h reg).mp hp
  obtain ⟨i,w,hi,row,fresh,insert⟩ := raw.fresh h coord hy O.empty
  obtain ⟨s,hs⟩ := Omega.doubleton h w w
  let q := joinSet h p s
  have eq (v) : m v q ↔ m v p ∨ v = w :=
    (join_spec h p s v).trans (or_congr Iff.rfl (by rw [hs,or_self]))
  have sub (v) (hv : m v p) : m v q := (eq v).mpr (.inl hv)
  have hσ : m σ ((ofModel h).level δ) := by
    rw [(ofModel h).level_spec,coord.1.rank_eq h,reg.rank_eq h]
    exact lt
  have e : m O.zero ((ofModel h).level σ) := (ofModel h).subset_level hi
    (fun z hz => (O.empty z hz).elim)
  have wl := row.low h reg hσ ((ofModel h).down hσ hi)
    ((ofModel h).level_mono lt hy) ((ofModel h).level_mono lt e)
  have sl := reg.pair_low h wl wl hs
  have ql : m q ((ofModel h).level δ) :=
    reg.union_low h pl sl fun z => (join_spec h p s z).mp
  have result : Valid h δ q := by
    refine (valid_iff h reg).mpr ⟨ql,insert q eq,?_⟩
    intro τ td ct r rr k x ax z az
    have low := raw.bounded ct.1 (q := cut h p τ) (fun v => (cut_spec h p τ v).mp)
    have old : Below h τ r (cut h p τ) := weaken_target h ct.1 rr low (by
      intro v hv
      obtain ⟨vp,vl⟩ := (cut_spec h p τ v).mp hv
      exact (cut_spec h q τ v).mpr ⟨sub _ vp,vl⟩)
    have splitActive (x) (a : Active h q τ r k x) :
        Active h p τ r k x ∨ τ = σ ∧ k = i ∧ x = y := by
      obtain ⟨b,⟨v,hv,o⟩,eb⟩ := a
      rcases (eq v).mp hv with vp|vw
      · exact .inl ⟨b,⟨v,vp,o⟩,eb⟩
      · subst v
        obtain ⟨e1,e2,e3,_⟩ := o.injective row
        exact .inr ⟨e1,e2,e3⟩
    have excl (x) (u : Active h p τ r k x) (t : τ = σ) (l : k = i) : False := by
      obtain ⟨a,ha,_⟩ := u
      exact fresh x a (by rwa [← t,← l])
    rcases splitActive x ax with ux|⟨s1,t1,e1⟩ <;> rcases splitActive z az with uz|⟨s2,t2,e2⟩
    · exact test τ td ct r old k x ux z uz
    · exact (excl x ux s2 t2).elim
    · exact (excl z uz s1 t1).elim
    · exact e1.trans e2.symm
  exact ⟨q,i,O.zero,weaken_target h reg result pl sub,hi,O.empty,w,(eq w).mpr (.inr rfl),row⟩

theorem enumerate (reg : Reg δ) (Q : Order m)
    (valid : ∀ p, Q.Valid p ↔ Valid h δ p)
    (below : ∀ p q, Q.Below p q ↔ Below h δ p q ∧ Valid h δ q)
    (F : Q.Generic) (σ : V) (coord : Coordinate H σ) (lt : m σ δ) :
    ∃ f, Functional (mem h F) f ∧ ∀ x, m x ((ofModel h).level σ) →
      ∃ d, mem h F d (checkedSet h F σ) ∧ Entry (mem h F) f d (checkedSet h F x) := by
  let D (r i y : V) := ∃ ε, Empty m ε ∧ Has m r σ i y ε
  let φ : HF.Formula 4 := ex (andF (empty 0) (hasF 1 4 2 3 0))
  apply listingRows Q h F σ ((ofModel h).level σ) D (n := 1) φ (fun _ => σ)
  · intro r i y
    simp only [φ,eval_ex,eval_and,eval_empty,eval_has]
    rfl
  · intro y hy p hp
    have vp := (valid p).mp hp
    obtain ⟨q,i,ε,qp,hi,e,has⟩ := insert_unconditional h reg coord lt hy vp
    exact ⟨q,(below _ _).mpr ⟨qp,vp⟩,i,hi,ε,e,has⟩
  · intro r t u i x y _ _ ur ut hi _ _ dx dy
    have vu := (valid _).mp ur.1
    have vc := valid_cut h reg coord.1 lt vu
    have active (v z) (le : Q.Below u v) (d : D v i z) : Active h u σ (cut h u σ) i z := by
      obtain ⟨ε,e,has⟩ := d
      have small : m ε ((ofModel h).level σ) := (ofModel h).subset_level hi
        (fun w hw => (e w hw).elim)
      have trigger := weaken_target h coord.1 vc small fun w hw => (e w hw).elim
      have keep := ((below_iff h reg).mp ((below u v).mp le).1).2.2
      exact keep σ lt coord _ vc i z ⟨ε,has,trigger⟩
    exact ((valid_iff h reg).mp vu).2.2 σ lt coord _ vc i x
      (active _ _ ur dx) y (active _ _ ut dy)

theorem lists {G : Ground m j} {ρ κ : V} {S : G.StageSystem ρ κ} (B : GroundOrders S)
    (valid : ∀ s p, (B.P s).Valid p ↔ Valid G.theory s.val.val p)
    (below : ∀ s p q, (B.P s).Below p q ↔ Below G.theory s.val.val p q ∧
      Valid G.theory s.val.val q) : B.Lists := by
  rintro s F β ⟨τ,bt,ts,rt⟩
  obtain ⟨σ,lt,up,coord⟩ := coordinate_between _ G.theory bt rt
  have low : m σ s.val.val :=
    up.elim (fun k => s.property.2.ord.1 τ ts σ k) (fun eq => eq.symm ▸ ts)
  obtain ⟨f,hf,cover⟩ := enumerate G.theory s.property.2.toRegular (B.P s) (valid s) (below s) F σ coord low
  exact ⟨σ,f,low,hf,fun x hx => cover x ((ofModel G.theory).level_mono lt hx)⟩

end WA0Beeper.Choice.SetForcing.Term
