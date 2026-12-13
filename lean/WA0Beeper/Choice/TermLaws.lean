import WA0Beeper.Choice.TermTest

/-!
# Restriction and transitivity of the term order

Restriction to Vσ keeps exactly the rows at coordinates below σ.
Comparisons therefore restrict to earlier stages. Transitivity needs
an internal induction, since the conditions testing a row can themselves
be conditional.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Cumulative
open SetArithmetic (Holds)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j) {σ τ δ p q r i y a : V}
local notation "H" => ofModel h
local notation "Reg" => WA0Beeper.Choice.Regular H

theorem valid_iff (reg : Reg σ) :
    Valid h σ p ↔ m p ((ofModel h).level σ) ∧ Raw H p ∧
      ∀ τ, m τ σ → Coordinate H τ → ∀ r, Below h τ r (cut h p τ) →
        ∀ i y, Active h p τ r i y → ∀ z, Active h p τ r i z → y = z := by
  rw [Valid,equation h reg]
  exact ⟨fun e => ⟨e.1,e.2.2.1,fun t ht c u hu k x => (e.2.2.2 t ht c u hu k x).1⟩,
    fun e => ⟨e.1,e.1,e.2.1,fun t ht c u hu k x => ⟨e.2.2 t ht c u hu k x,id⟩⟩⟩

theorem below_iff (reg : Reg σ) :
    Below h σ p q ↔ Valid h σ p ∧ m q ((ofModel h).level σ) ∧
      ∀ τ, m τ σ → Coordinate H τ → ∀ r, Below h τ r (cut h p τ) →
        ∀ i y, Active h q τ r i y → Active h p τ r i y := by
  rw [equation h reg,valid_iff h reg]
  exact ⟨fun e => ⟨⟨e.1,e.2.2.1,fun t ht c u hu k x => (e.2.2.2 t ht c u hu k x).1⟩,
    e.2.1,fun t ht c u hu k x => (e.2.2.2 t ht c u hu k x).2⟩,
    fun e => ⟨e.1.1,e.2.1,e.1.2.1,fun t ht c u hu k x =>
      ⟨e.1.2.2 t ht c u hu k x,e.2.2 t ht c u hu k x⟩⟩⟩

theorem empty_valid (reg : Reg σ) (empty : Empty m p) : Valid h σ p := by
  have low : m p ((ofModel h).level σ) := (ofModel h).subset_level reg.nonempty.choose_spec
    fun w hw => (empty w hw).elim
  have raw : Raw H p := by
    refine ⟨fun w hw => (empty w hw).elim,fun t rt => ⟨_,rt.nonempty.choose_spec,
      fun w hw => (empty w hw).elim⟩,fun t ct => ⟨_,ct.1.nonempty.choose_spec,?_⟩⟩
    rintro _ _ _ ⟨w,hw,_⟩
    exact (empty w hw).elim
  apply (valid_iff h reg).mpr
  refine ⟨low,raw,?_⟩
  rintro _ _ _ _ _ _ _ ⟨_,⟨w,hw,_⟩,_⟩
  exact (empty w hw).elim

theorem has_lt (reg : Reg σ) (low : m p ((ofModel h).level σ)) (coord : Coordinate H τ)
    (row : Has m p τ i y a) : m τ σ := by
  obtain ⟨w,hw,e⟩ := row
  have rank := reg.rank_lt h (e.down ((ofModel h).down low hw)).1
  rwa [coord.1.rank_eq h] at rank

theorem active_cut (reg : Reg σ) (raw : Raw H p) (lt : m τ σ) :
    Active h (cut h p σ) τ r i y ↔ Active h p τ r i y := by
  constructor
  · rintro ⟨a,⟨w,hw,e⟩,ha⟩
    exact ⟨a,⟨w,((cut_spec h ..).mp hw).1,e⟩,ha⟩
  rintro ⟨a,⟨w,hw,e⟩,ha⟩
  obtain ⟨c,hi,hy,la⟩ := raw.typed ⟨w,hw,e⟩
  have small : m τ ((ofModel h).level σ) := ((ofModel h).level_spec ..).mpr
    (by rwa [reg.rank_eq h,c.1.rank_eq h])
  exact ⟨a,⟨w,(cut_spec h ..).mpr ⟨hw,e.low h reg small ((ofModel h).down small hi)
    ((ofModel h).level_mono lt hy) ((ofModel h).level_mono lt la)⟩,e⟩,ha⟩

theorem valid_cut (reg : Reg δ) (early : Reg σ) (lt : m σ δ)
    (hp : Valid h δ p) : Valid h σ (cut h p σ) := by
  obtain ⟨_,raw,ok⟩ := (valid_iff h reg).mp hp
  apply (valid_iff h early).mpr
  refine ⟨raw.bounded early (fun w => (cut_spec h ..).mp),
    raw.subset (fun w hw => ((cut_spec h ..).mp hw).1),?_⟩
  intro t ht c u hu k x hx z hz
  rw [cut_cut h c.1 early ht] at hu
  exact ok t (reg.ord.1 _ lt _ ht) c u hu k x ((active_cut h early raw ht).mp hx)
    z ((active_cut h early raw ht).mp hz)

theorem below_cut (reg : Reg δ) (early : Reg σ) (lt : m σ δ)
    (pq : Below h δ p q) (hq : Valid h δ q) : Below h σ (cut h p σ) (cut h q σ) := by
  obtain ⟨hp,_,keep⟩ := (below_iff h reg).mp pq
  have raw := ((valid_iff h reg).mp hp).2.1
  have raw' := ((valid_iff h reg).mp hq).2.1
  refine (below_iff h early).mpr ⟨valid_cut h reg early lt hp,
    ((valid_iff h early).mp (valid_cut h reg early lt hq)).1,?_⟩
  intro t ht c u hu k x hx
  rw [cut_cut h c.1 early ht] at hu
  exact (active_cut h early raw ht).mpr (keep t (reg.ord.1 _ lt _ ht) c u hu k x
    ((active_cut h early raw' ht).mp hx))

/-- The rightmost antecedent need not itself be a condition. -/
theorem trans (reg : Reg σ) (pq : Below h σ p q) (hq : Valid h σ q)
    (qr : Below h σ q r) : Below h σ p r := by
  let T (s : V) := Reg s → ∀ u v w, Below h s u v → Valid h s v →
    Below h s v w → Below h s u w
  let f := (test h).relF (n := 4) 3
  let φ : HF.Formula 1 := .imp (regularF H 0) (.all (.all (.all
    (.imp (f 2 1) (.imp (f 1 1) (.imp (f 1 0) (f 2 0)))))))
  have spec (s) : Holds m φ (Fin.cases s Fin.elim0) ↔ T s := by
    simp only [φ,f,eval_imp,eval_regular,eval_all,StageTest.rel_spec]
    rfl
  suffices ∀ s, T s from this σ reg p q r pq hq qr
  apply epsilonInduction h φ Fin.elim0 T spec
  intro s ih rs u v w uv hv vw
  obtain ⟨hu,_,a⟩ := (below_iff h rs).mp uv
  obtain ⟨_,lw,b⟩ := (below_iff h rs).mp vw
  refine (below_iff h rs).mpr ⟨hu,lw,?_⟩
  intro t ht c z zu k x hx
  have zv := ih t ht c.1 _ _ _ zu (valid_cut h rs c.1 ht hu) (below_cut h rs c.1 ht uv hv)
  exact a _ ht c _ zu k x (b _ ht c _ zv k x hx)

theorem active_mono (reg : Reg τ) (qr : Below h τ q r) (hr : Valid h τ r)
    (old : Active h p τ r i y) : Active h p τ q i y := by
  obtain ⟨a,ha,ra⟩ := old
  exact ⟨a,ha,trans h reg qr hr ra⟩

theorem active_join :
    Active h (joinSet h p q) τ r i y ↔ Active h p τ r i y ∨ Active h q τ r i y := by
  constructor
  · rintro ⟨a,⟨w,hw,e⟩,ra⟩
    exact ((join_spec h p q w).mp hw).imp (fun x => ⟨a,⟨w,x,e⟩,ra⟩)
      (fun x => ⟨a,⟨w,x,e⟩,ra⟩)
  · rintro (⟨a,⟨w,hw,e⟩,ra⟩|⟨a,⟨w,hw,e⟩,ra⟩)
    · exact ⟨a,⟨w,(join_spec h p q w).mpr (.inl hw),e⟩,ra⟩
    · exact ⟨a,⟨w,(join_spec h p q w).mpr (.inr hw),e⟩,ra⟩

theorem below_join (reg : Reg σ) (lp : m p ((ofModel h).level σ))
    (lq : m q ((ofModel h).level σ)) :
    Below h σ r (joinSet h p q) ↔ Below h σ r p ∧ Below h σ r q := by
  rw [below_iff h reg,below_iff h reg,below_iff h reg]
  constructor
  · rintro ⟨hr,_,keep⟩
    exact ⟨⟨hr,lp,fun t ht c u hu k x hx => keep t ht c u hu k x
      ((active_join h).mpr (.inl hx))⟩,⟨hr,lq,fun t ht c u hu k x hx =>
      keep t ht c u hu k x ((active_join h).mpr (.inr hx))⟩⟩
  · rintro ⟨⟨hr,_,a⟩,_,_,b⟩
    exact ⟨hr,reg.union_low h lp lq (fun w => (join_spec h p q w).mp),fun t ht c u hu k x hx =>
      ((active_join h).mp hx).elim (a t ht c u hu k x) (b t ht c u hu k x)⟩

end WA0Beeper.Choice.SetForcing.Term
