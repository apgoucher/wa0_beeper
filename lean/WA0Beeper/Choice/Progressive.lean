import WA0Beeper.Choice.DecisionTransfer
import WA0Beeper.Choice.WeakDecisions
import WA0Beeper.Choice.SequenceDecisions
import WA0Beeper.Choice.Mixing

/-!
# From closure and enumerations to rank preservation

There is no hypothesis of dependent choice here. Once the quotients
are closed, preservation of short histories follows at each length
where DC already holds. This rules out a first failure by lifting. The
resulting DC statement transfers along the critical sequence, so the
same distributivity argument decides the entries of any subset of a
bounded family of names.
-/

namespace WA0Beeper.Choice.SetForcing.GroundOrders
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension
open Ground.StageSystem (Index)
open DoughertyJech.Embeddings

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {G : Ground m j} {ρ κ : V} {D : G.StageSystem ρ κ}
  (B : GroundOrders D)

/-- Closure up to every length strictly below the stage. -/
def Closed : Prop :=
  ∀ {s δ} (lt : s < δ) (A : (B.P s).Generic) k, m k s.val.val →
    (B.proj lt).Closed G.theory A k

variable [Countable V]

theorem short (closed : B.Closed) : B.ShortSequences := by
  intro n up A F agree L d hd
  let π := B.proj up
  have eq : A = π.project G.theory F := by
    have e : A.holds = (π.project G.theory F).holds := by
      funext p
      apply propext
      by_cases valid : (B.P D.first).Valid p
      · exact (agree p valid).symm.trans (π.project_iff G.theory F valid).symm
      · exact ⟨fun hp => (valid (A.valid hp)).elim,fun hp => (valid hp.1).elim⟩
    cases A
    congr
  have fixed (x) (hx : m x κ) : j^[n] x = x :=
    Function.iterate_fixed ((G.fixed _).mpr ((D.base _ (D.initial.1.descend hx)).mpr hx)) n
  subst A
  exact WholeLift.preserves G.theory π F L d (D.initial.1.descend hd) (fixed _ hd)
    (fun i hi => fixed i (D.initial.1.1 _ hd _ hi)) (closed up _ _ hd)

theorem dc (lists : B.Lists) (closed : B.Closed) (i : ℕ) :
    ∀ A : (B.P (D.next^[i] D.first)).Generic, ∀ k, m k (D.next^[i] D.first).val.val →
      DC (mem G.theory A) (checkedSet G.theory A k) := by
  induction i with
  | zero => exact B.dependentChoice lists (B.short closed)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Order.dc_transfer G.theory (B.carrier _) (B.relation _) ih

theorem decisions (lists : B.Lists) (closed : B.Closed) : B.Decisions := by
  intro i δ lt F
  let s := D.next^[i] D.first
  let π := B.proj lt
  apply RankNames.decides_of_pointwise B.P δ s F π
  apply RankNames.weak B.P δ s π F _ (B.dc lists closed i _) (closed lt _)
  intro β lo
  have e : s.val.val = j^[i] κ := stage_val D i
  obtain ⟨σ,hs,gt,_,reg⟩ := D.cofinal_regular_stages i β.val
    (by rw [← e]; exact lo)
  exact lists s _ β.val ⟨σ,gt,by rw [e]; exact hs,reg⟩

end WA0Beeper.Choice.SetForcing.GroundOrders
