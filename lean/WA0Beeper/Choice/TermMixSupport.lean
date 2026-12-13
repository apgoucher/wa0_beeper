import WA0Beeper.Choice.TermMix
import WA0Beeper.Choice.TermSupport

/-!
# Support bounds for mixed conditions

At a regular stage θ above c, the pairs indexing the chosen conditions
belong to Vc, which itself belongs to Vθ. We can therefore take one
bound on all their coordinates below θ. Adding a selecting condition
to a guard keeps the guard below its coordinate, so forming the new rows
costs only a finite increase in this common bound. The same regularity
argument bounds the indices used at each individual coordinate.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds two rename holds_rename)
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) (P Q : Order m) {c X f u z : V}
  (lc : LimitStage (ofModel h) c) (hx : m X ((ofModel h).level c))
  (hf : Functional m f) (small : ∀ p, P.Valid p → m p ((ofModel h).level c))
  (raw : ∀ q, Q.Valid q → Raw (ofModel h) q)

include lc hx hf small

/-- Pass from a bound for each individual q to a simultaneous bound
for every q chosen by f. If θ is not above c there are no relevant
mixed rows, so the conclusion only needs to apply when c < θ. -/
private theorem chosen_ordinal_bound {θ} (reg : WA0Beeper.Choice.Regular (ofModel h) θ)
    {n} (φ : HF.Formula (n+2)) (ξ : Fin n → V) (T : V → V → Prop)
    (test : ∀ q k, Holds m φ (Fin.cases q (Fin.cases k ξ)) ↔ T q k)
    (each : ∀ q, Q.Valid q → ∃ β, m β θ ∧ ∀ k, T q k → m k β) :
    ∃ β, m β θ ∧ ∀ i p q, Chosen P Q X f i p q → m c θ → ∀ k, T q k → m k β := by
  by_cases lt : m c θ
  · let H := ofModel h
    have low : m (H.level c) (H.level θ) :=
      (H.level_spec ..).mpr (by rw [H.rank_level]; exact H.lower lt)
    -- [q,w,k,f,Q.carrier,parameters] where w is the pair (i,p).
    let slots : Fin (n+2) → Fin (n+5) :=
      Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ.succ.succ))
    let ψ : HF.Formula (n+4) := ex (andF (entry 3 1 0) (andF (.mem 0 4) (rename slots φ)))
    let η : Fin (n+2) → V := Fin.cases f (Fin.cases Q.carrier ξ)
    let R (w k) := ∃ q, Entry m f w q ∧ Q.Valid q ∧ T q k
    have spec (w k) : Holds m ψ (Fin.cases w (Fin.cases k η)) ↔ R w k := by
      simp only [ψ,eval_ex,eval_and,eval_entry,eval_mem,holds_rename]
      apply exists_congr
      intro q
      have e : Fin.cases q (Fin.cases w (Fin.cases k η)) ∘ slots = Fin.cases q (Fin.cases k ξ) :=
        funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
      rw [e,test]
      rfl
    obtain ⟨β,hβ,bound⟩ := reg.union_ordinal h low ψ η R spec (by
      intro w _
      by_cases hit : ∃ q, Entry m f w q ∧ Q.Valid q
      · obtain ⟨q,e,hq⟩ := hit
        obtain ⟨β,hβ,b⟩ := each q hq
        refine ⟨β,hβ,?_⟩
        rintro k ⟨r,e',_,tr⟩
        obtain rfl := hf w q r e e'
        exact b _ tr
      · obtain ⟨β,hβ⟩ := reg.nonempty
        exact ⟨β,hβ,fun _ ⟨q,e,hq,_⟩ => (hit ⟨q,e,hq⟩).elim⟩)
    refine ⟨β,hβ,?_⟩
    rintro i p q ⟨hi,hp,hq,w,o,e⟩ _ k tk
    have hw := lc.toRegular.ordered_low h (H.down hx hi) (small p hp) o
    exact bound w hw k ⟨q,e,hq,tk⟩
  · obtain ⟨β,hβ⟩ := reg.nonempty
    exact ⟨β,hβ,fun _ _ _ _ l => (lt l).elim⟩

include raw

/-- The coordinates of all chosen conditions below θ have a common
bound below θ. This is a bound on the original rows, before mixing. -/
private theorem coordinate_bound {θ} (reg : WA0Beeper.Choice.Regular (ofModel h) θ) :
    ∃ β, m β θ ∧ ∀ i p q, Chosen P Q X f i p q → m c θ →
      ∀ σ, m σ θ ∧ (∃ k y a, Has m q σ k y a) → m σ β := by
  let H := ofModel h
  let φ : HF.Formula 3 := andF (.mem 1 2) (ex (ex (ex (hasF 3 4 2 1 0))))
  refine chosen_ordinal_bound h P Q lc hx hf small reg φ (fun _ => θ)
    (fun q σ => m σ θ ∧ ∃ k y a, Has m q σ k y a) ?_ ?_
  · intro q σ
    simp only [φ,eval_and,eval_mem,eval_ex,eval_has]
    rfl
  intro q hq
  obtain ⟨β,hβ,head⟩ := (raw q hq).2.1 θ reg
  refine ⟨β,hβ,?_⟩
  rintro σ ⟨lt,k,y,a,w,hw,row⟩
  obtain ⟨coord,hk,hy,ha⟩ := (raw q hq).typed ⟨w,hw,row⟩
  have low : m σ (H.level θ) := (H.level_spec ..).mpr (by
    rw [coord.1.rank_eq h,reg.rank_eq h]; exact lt)
  have hw' := row.low h reg low (H.down low hk) (H.level_mono lt hy) (H.level_mono lt ha)
  have rk := (H.level_spec ..).mp (row.down (head w hw hw')).1
  have eq : H.rank β = β := H.ordinal (x := θ) (by rwa [reg.rank_eq h])
  rwa [coord.1.rank_eq h,eq] at rk

theorem mix_raw (hu : Raw (ofModel h) u)
    (spec : ∀ w, m w z ↔ m w u ∨ Mixed h P Q c X f w) : Raw (ofModel h) z := by
  let H := ofModel h
  have guard {p q σ k y a} (hp : P.Valid p) (hq : Q.Valid q) (cs : m c σ)
      (has : Has m q σ k y a) : m (joinSet h a p) (H.level σ) := by
    obtain ⟨coord,_,_,ha⟩ := (raw q hq).typed has
    exact coord.1.union_low h ha (H.level_mono cs (small p hp))
      (fun w => (join_spec h a p w).mp)
  refine ⟨?_,?_,?_⟩
  · intro w hw
    rcases (spec w).mp hw with old|⟨i,p,q,σ,k,y,a,sel,cs,has,row⟩
    · exact hu.1 w old
    · obtain ⟨coord,hk,hy,_⟩ := (raw _ sel.2.2.1).typed has
      exact ⟨σ,k,y,_,row,coord,hk,hy,guard sel.2.1 sel.2.2.1 cs has⟩
  · intro θ reg
    obtain ⟨α,hα,head⟩ := hu.2.1 θ reg
    obtain ⟨β,hβ,coords⟩ := coordinate_bound h P Q lc hx hf small raw reg
    obtain ⟨γ,hγ,rows⟩ := row_bound reg hβ
    obtain ⟨δ,hδ,ad,gd⟩ := common h reg hα hγ
    refine ⟨δ,hδ,?_⟩
    intro w hw low
    rcases (spec w).mp hw with old|⟨i,p,q,σ,k,y,a,sel,cs,has,row⟩
    · exact H.level_mono ad (head w old low)
    obtain ⟨coord,hk,hy,_⟩ := (raw _ sel.2.2.1).typed has
    have st := reg.rank_lt h (row.down low).1
    rw [coord.1.rank_eq h] at st
    have sb := coords i p q sel (reg.ord.1 _ st _ cs) σ ⟨st,k,y,a,has⟩
    have eq : H.rank β = β := H.ordinal (x := θ) (by rwa [reg.rank_eq h])
    have bs : m σ (H.level β) := (H.level_spec ..).mpr (by rwa [coord.1.rank_eq h,eq])
    exact H.level_mono gd (rows _ _ _ _ _ row bs (H.down bs hk) (H.level_mono sb hy)
      (H.level_mono sb (guard sel.2.1 sel.2.2.1 cs has)))
  · intro σ coord
    obtain ⟨α,hα,head⟩ := hu.2.2 σ coord
    let φ : HF.Formula 3 := ex (ex (hasF 2 4 3 1 0))
    obtain ⟨β,hβ,indices⟩ := chosen_ordinal_bound h P Q lc hx hf small coord.1 φ (fun _ => σ)
      (fun q k => ∃ y a, Has m q σ k y a) (by
        intro q k
        simp only [φ,eval_ex,eval_has]
        rfl) (by
        intro q hq
        obtain ⟨β,hβ,lim⟩ := (raw q hq).2.2 σ coord
        exact ⟨β,hβ,fun k ⟨y,a,e⟩ => lim k y a e⟩)
    obtain ⟨δ,hδ,ad,bd⟩ := common h coord.1 hα hβ
    refine ⟨δ,hδ,?_⟩
    rintro k y a ⟨w,hw,o⟩
    rcases (spec w).mp hw with old|⟨i,p,q,τ,l,v,b,sel,ct,has,row⟩
    · exact coord.1.ord.2 _ hδ _ ad k (head k y a ⟨w,old,o⟩)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := row.injective o
    exact coord.1.ord.2 _ hδ _ bd _ (indices i p q sel ct _ ⟨_,_,has⟩)

end WA0Beeper.Choice.SetForcing.Term
