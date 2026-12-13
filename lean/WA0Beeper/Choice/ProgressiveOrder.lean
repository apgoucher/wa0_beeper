import WA0Beeper.Choice.Progressive
import WA0Beeper.Choice.TermProjection
import WA0Beeper.Choice.TermListing
import WA0Beeper.Choice.MixingChains

/-!
# The system of term orders

Mixing has two uses. Applied to an earlier carrier it supplies bounds
for overlapping lifts. Applied to descending sequences in the generic
extension it gives closure below the stage. The latter, together with
the collapse enumerations, yields simultaneous decisions.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel Theory
open Cumulative (ofModel)
open Ground.StageSystem (Index)

variable {V : Type} {m : V → V → Prop} {j : V → V}

def Mixing (h : SatisfiesZFWA0 m j) : Prop :=
  ∀ {c δ} (lc : LimitStage (ofModel h) c) (ld : LimitStage (ofModel h) δ) (lt : m c δ),
    (projection h ld.toRegular lc.toRegular lt).Mixes ((ofModel h).level c)

variable {G : Ground m j} {ρ κ : V} (D : G.StageSystem ρ κ) (mix : Mixing G.theory)

def groundOrders : GroundOrders D where
  P a := order G.theory a.val.val a.property.2.toRegular
  proj := fun {a b} lt => projection G.theory b.property.2.toRegular a.property.2.toRegular lt
  retract := by
    intro a b _ p hp
    have reg := a.property.2.toRegular
    exact cut_low G.theory reg ((valid_iff G.theory reg).mp ((valid G.theory reg p).mp hp)).1
  natural := fun {a _} _ p _ => (cut_shift G.theory p a.val.val).symm
  small := by
    intro p hp
    have reg := D.first.property.2.toRegular
    have low := ((valid_iff G.theory reg).mp ((valid G.theory reg p).mp hp)).1
    exact (G.fixed p).mp ((D.fixedLevel p).mpr low)
  carrier := fun a => (shift G.theory a.property.2.toRegular (D.next a).property.2.toRegular).1
  relation := fun a => (shift G.theory a.property.2.toRegular (D.next a).property.2.toRegular).2
  closed := by
    intro b c d bc cd
    let H := ofModel G.theory
    have rb := b.property.2.toRegular
    have rc := c.property.2.toRegular
    have low : m (order G.theory b.val.val rb).carrier (H.level c.val.val) :=
      H.subset_level (show m b.val.val c.val.val from bc) fun p hp =>
        ((valid_iff G.theory rb).mp ((valid G.theory rb p).mp hp)).1
    apply (mix c.property.2 d.property.2 cd).filterClosure low G.theory
    intro p hp
    exact (valid G.theory rc p).mpr
      (incl G.theory rc rb bc ((valid G.theory rb p).mp hp))

variable [Countable V]

theorem closed : (groundOrders D mix).Closed := by
  intro s δ lt A k hk
  have ls := s.property.2
  have ok := ls.ord.descend hk
  have low : m k s.val.level := by
    apply (s.val.low k).mpr
    have eq := (ofModel G.theory).ordinal (x := s.val.val) (a := k) (by rwa [s.val.fixed])
    rwa [eq]
  exact (mix ls δ.property.2 lt).closed G.theory A k low ok
    (fun _ hx _ hy => (ofModel G.theory).down hx hy)

include mix in
theorem stages : ∃ B : GroundOrders D, B.Decisions ∧ B.Enumerations := by
  let B := groundOrders D mix
  have enumerate : B.Lists := lists B
    (fun s => valid G.theory s.property.2.toRegular)
    (fun s => below G.theory s.property.2.toRegular)
  exact ⟨B,B.decisions enumerate (closed D mix),B.enumerations enumerate⟩

end WA0Beeper.Choice.SetForcing.Term
