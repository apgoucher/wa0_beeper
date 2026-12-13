import WA0Beeper.Choice.TermMix
import WA0Beeper.Choice.TermListing
import WA0Beeper.Choice.TermLaws

/-!
# Recovering a selected condition from the mixture

Below the selecting condition p, all the guards added to q above c
are satisfied. Thus a common extension of the mixture, p and the head
of q already extends q, at every stage at which we test the mixture.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
  {P Q : Order m} {c τ t X f i p q r u z : V}
local notation "H" => ofModel h
local notation "Reg" => WA0Beeper.Choice.Regular H

/-- Restrict a comparison when the right side already lies in the
smaller level. This also works for a possibly invalid antecedent. -/
theorem below_low (reg : Reg τ) (early : Reg t) (lt : m t τ)
    (lp : m p ((ofModel h).level t)) (rp : Below h τ r p) :
    Below h t (cut h r t) p := by
  obtain ⟨vr,_,keep⟩ := (below_iff h reg).mp rp
  have raw := ((valid_iff h reg).mp vr).2.1
  refine (below_iff h early).mpr ⟨valid_cut h reg early lt vr,lp,?_⟩
  intro s st cs v vv k y a
  rw [cut_cut h cs.1 early st] at vv
  exact (active_cut h early raw st).mpr (keep s (reg.ord.1 _ lt _ st) cs v vv k y a)

theorem boundAt (lc : LimitStage H c) (reg : Reg τ) (_lt : m c τ)
    (spec : ∀ w, m w z ↔ m w u ∨ Mixed h P Q c X f w)
    (rz : Raw H z) (rq : Raw H q) (lp : m p ((ofModel h).level c))
    (ch : Chosen P Q X f i p q) (rz' : Below h τ r (cut h z τ))
    (rp : Below h τ r p) (rh : Below h τ r (cut h q c)) :
    Below h τ r (cut h q τ) := by
  obtain ⟨vr,_,keep⟩ := (below_iff h reg).mp rz'
  refine (below_iff h reg).mpr ⟨vr,rq.bounded reg (fun w => (cut_spec h ..).mp),?_⟩
  intro t tt ct v vv k y a
  have aq := (active_cut h reg rq tt).mp a
  rcases IsOrdinal.compare h ct.1.ord lc.ord with tc|e|ct'
  · exact ((below_iff h reg).mp rh).2.2 t tt ct v vv k y
      ((active_cut h lc.toRegular rq tc).mpr aq)
  · exact (ct.2 (e.symm ▸ lc)).elim
  · obtain ⟨b,row,vb⟩ := aq
    have small := (ofModel h).level_mono ct' lp
    have vp := trans h ct.1 vv (valid_cut h reg ct.1 tt vr)
      (below_low h reg ct.1 tt small rp)
    have trigger := (below_join h ct.1 (rq.typed row).2.2.2 small).mpr ⟨vb,vp⟩
    obtain ⟨w,ow⟩ := row_exists h t k y (joinSet h b p)
    have wz := (spec w).mpr (.inr ⟨i,p,q,t,k,y,b,ch,ct',row,ow⟩)
    exact keep t tt ct v vv k y ((active_cut h reg rz tt).mpr ⟨_,⟨w,wz,ow⟩,trigger⟩)

end WA0Beeper.Choice.SetForcing.Term
