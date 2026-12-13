import WA0Beeper.Choice.TermOrder
import WA0Beeper.Choice.Projection

/-!
# Projection of term conditions

The projection to σ just keeps the rows belonging to Vσ. If an earlier
condition p strengthens the projection of q, their union is a common
extension. Below σ the active values in the union are already active
in p. At the remaining coordinates only q can supply an active row.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open Cumulative (ofModel)
variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) {δ σ p q : V}
local notation "Reg" => WA0Beeper.Choice.Regular (ofModel h)

theorem incl (reg : Reg δ) (early : Reg σ) (lt : m σ δ)
    (hp : Valid h σ p) : Valid h δ p := by
  obtain ⟨low,raw,ok⟩ := (valid_iff h early).mp hp
  refine (valid_iff h reg).mpr ⟨(ofModel h).level_mono lt low,raw,?_⟩
  intro τ _ coord r le i y active
  have small := has_lt h early low coord active.choose_spec.1
  exact ok τ small coord r le i y active

theorem tag (reg : Reg δ) (early : Reg σ) (lt : m σ δ)
    (hp : Valid h σ p) (hq : Valid h δ q) :
    Below h δ q p ↔ Below h σ (cut h q σ) p := by
  have low := ((valid_iff h early).mp hp).1
  constructor
  · intro qp
    have le := below_cut h reg early lt qp (incl h reg early lt hp)
    rwa [cut_low h early low] at le
  · intro le
    have keep := ((below_iff h early).mp le).2.2
    have raw := ((valid_iff h reg).mp hq).2.1
    refine (below_iff h reg).mpr ⟨hq,(ofModel h).level_mono lt low,?_⟩
    intro τ _ coord r below i y active
    have small := has_lt h early low coord active.choose_spec.1
    apply (active_cut h early raw small).mp
    apply keep τ small coord r _ i y active
    rwa [cut_cut h coord.1 early small]

theorem amalgamate (reg : Reg δ) (early : Reg σ) (lt : m σ δ)
    (hq : Valid h δ q) (le : Below h σ p (cut h q σ)) :
    Below h δ (joinSet h q p) q ∧ Below h δ (joinSet h q p) p := by
  obtain ⟨hp,_,keep⟩ := (below_iff h early).mp le
  obtain ⟨low,_,_⟩ := (valid_iff h early).mp hp
  obtain ⟨lp,rp,okp⟩ := (valid_iff h reg).mp (incl h reg early lt hp)
  obtain ⟨lq,rq,okq⟩ := (valid_iff h reg).mp hq
  apply (below_join h reg lq lp).mp
  apply (valid_iff h reg).mpr
  refine ⟨reg.union_low h lq lp (fun w => (join_spec h q p w).mp),
    rq.union h rp (join_spec h q p),?_⟩
  intro τ ht coord r le i y ay z az
  rw [cut_join h] at le
  obtain ⟨rq',rp'⟩ := (below_join h coord.1
    (rq.bounded coord.1 (fun _ => (cut_spec h ..).mp))
    (rp.bounded coord.1 (fun _ => (cut_spec h ..).mp))).mp le
  by_cases small : m τ σ
  · have into {x} (a : Active h (joinSet h q p) τ r i x) : Active h p τ r i x :=
      ((active_join h).mp a).elim
        (fun b => keep τ small coord r rp' i x ((active_cut h early rq small).mpr b)) id
    exact okp τ ht coord r rp' i y (into ay) z (into az)
  · have into {x} (a : Active h (joinSet h q p) τ r i x) : Active h q τ r i x :=
      ((active_join h).mp a).resolve_right fun b =>
        small (has_lt h early low coord b.choose_spec.1)
    exact okq τ ht coord r rq' i y (into ay) z (into az)

/-- The restriction map is given by its actual ground graph. -/
def projection (reg : Reg δ) (early : Reg σ) (lt : m σ δ) :
    Projection (order h σ early) (order h δ reg) where
  map q := cut h q σ
  graph := (cut_graph h σ (order h δ reg).carrier).choose
  image := fun {q} hq d => (cut_graph h σ (order h δ reg).carrier).choose_spec q hq d
  valid := fun {q} hq => (valid h early _).mpr (valid_cut h reg early lt ((valid h reg q).mp hq))
  mono := by
    intro q r hq rq
    have v := (valid h reg q).mp hq
    exact (below h early _ _).mpr ⟨below_cut h reg early lt ((below h reg r q).mp rq).1 v,
      valid_cut h reg early lt v⟩
  lift := by
    intro q p hq le
    have v := (valid h reg q).mp hq
    have hp := (valid h early p).mp le.1
    obtain ⟨rq,rp⟩ := amalgamate h reg early lt v ((below h early _ _).mp le).1
    have vr := ((below_iff h reg).mp rq).1
    exact ⟨joinSet h q p,(below h reg _ _).mpr ⟨rq,v⟩,
      (below h early _ _).mpr ⟨(tag h reg early lt hp vr).mp rp,hp⟩⟩
  tag := by
    intro p q hp hq
    have u := (valid h early p).mp hp
    have v := incl h reg early lt u
    refine ⟨(valid h reg p).mpr v,?_⟩
    rw [below h reg,below h early,and_iff_left v,and_iff_left u]
    exact tag h reg early lt u ((valid h reg q).mp hq)

end WA0Beeper.Choice.SetForcing.Term
