import WA0Beeper.Choice.TermMix
import WA0Beeper.Choice.TermListing
import WA0Beeper.Choice.TermLaws

/-!
# Reading the head and tail of a mixed condition

The restriction to c is exactly the prescribed head, so all earlier
coordinates pass their consistency tests. At each later coordinate,
an active mixed row supplies both its selecting condition and the active
row of the condition it selected.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
  {P Q : Order m} {c X f u z τ r i y y' : V}
  (lc : LimitStage (ofModel h) c)
  (spec : ∀ w, m w z ↔ m w u ∨ Mixed h P Q c X f w)
include lc spec

theorem head (lu : m u ((ofModel h).level c)) : cut h z c = u := by
  let H := ofModel h
  refine (PureZFCore.sentence_spec ..).mp (h.core .extensionality) _ trivial _ trivial ?_
  intro w _
  rw [cut_spec h,spec]
  constructor
  · rintro ⟨hw|⟨_,_,_,σ,_,_,_,_,ct,_,row⟩,low⟩
    · exact hw
    · have high := (ofModel h).lower ct
      rw [lc.toRegular.rank_eq h] at high
      exact ((omegaOfZF h).asymmetric _ _ high (lc.toRegular.rank_lt h (row.down low).1)).elim
  · exact fun hw => ⟨Or.inl hw,H.down lu hw⟩

theorem early_agree (rz : Raw (ofModel h) z) (vu : Valid h c u)
    (coord : Coordinate (ofModel h) τ) (tc : m τ c) (rr : Below h τ r (cut h z τ))
    (a : Active h z τ r i y) (b : Active h z τ r i y') : y = y' := by
  obtain ⟨lu,_,agree⟩ := (valid_iff h lc.toRegular).mp vu
  rw [← head h lc spec lu] at agree
  apply agree τ tc coord r _ i y ((active_cut h lc.toRegular rz tc).mpr a) y'
    ((active_cut h lc.toRegular rz tc).mpr b)
  rwa [cut_cut h coord.1 lc.toRegular tc]

theorem trigger (lu : m u ((ofModel h).level c))
    (small : ∀ p, P.Valid p → m p ((ofModel h).level c))
    (raw : ∀ q, Q.Valid q → Raw (ofModel h) q)
    (coord : Coordinate (ofModel h) τ) (ct : m c τ) (a : Active h z τ r i y) :
    ∃ k p q, Chosen P Q X f k p q ∧ Below h τ r p ∧ Active h q τ r i y := by
  obtain ⟨b,⟨w,hw,row⟩,rb⟩ := a
  rcases (spec w).mp hw with old|⟨k,p,q,σ,l,v,a,chosen,_,has,mixed⟩
  · have tc := has_lt h lc.toRegular lu coord ⟨w,old,row⟩
    exact ((omegaOfZF h).asymmetric _ _ ct tc).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := row.injective mixed
  have la := ((raw _ chosen.2.2.1).typed has).2.2.2
  have lp := (ofModel h).level_mono ct (small _ chosen.2.1)
  obtain ⟨ra,rp⟩ := (below_join h coord.1 la lp).mp rb
  exact ⟨k,p,q,chosen,rp,a,has,ra⟩

end WA0Beeper.Choice.SetForcing.Term
