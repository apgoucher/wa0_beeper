import WA0Beeper.Choice.TermHead
import WA0Beeper.Choice.TermBound
import WA0Beeper.Choice.TermProjection
import WA0Beeper.Choice.TermMixSupport
import WA0Beeper.Choice.DirectedHead

/-!
# The master condition in the term order

The mixture consists of an initial condition u together with the rows
of all potential selections, guarded by the conditions selecting them.
To check two triggered rows at τ, pass through a generic containing
their common trigger. The projected generic selects both contributors
and a third condition below both. Its restriction to τ belongs to the
generic by the bound lemma. Extend the generic through that third
condition. The two original contributions now have a common extension,
so they agree at the index in question.
-/

namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Projection
open Cumulative (ofModel)
variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
  {δ c τ u z X f i y y' r : V}
local notation "Reg" => WA0Beeper.Choice.Regular (ofModel h)

private theorem small (reg : Reg c) (p) (hp : (order h c reg).Valid p) :
    m p ((ofModel h).level c) :=
  ((valid_iff h reg).mp ((valid h reg _).mp hp)).1

private theorem raw (reg : Reg c) (p) (hp : (order h c reg).Valid p) :
    Raw (ofModel h) p :=
  ((valid_iff h reg).mp ((valid h reg _).mp hp)).2.1

private theorem generic_agree (reg : Reg δ) (coord : Coordinate (ofModel h) τ) (lt : m τ δ)
    (K : (order h δ reg).Generic) {p q}
    (hp : K.holds p) (hq : K.holds q) (vr : Valid h τ r) (hr : K.holds r)
    (ay : Active h p τ r i y) (az : Active h q τ r i y') : y = y' := by
  let Q := order h δ reg
  obtain ⟨w,hw,wp,wq⟩ := K.directed hp hq
  obtain ⟨s,hs,sw,sr⟩ := K.directed hw hr
  have vs := (valid h reg s).mp (K.valid hs)
  have early := valid_cut h reg coord.1 lt vs
  have lower := (tag h reg coord.1 lt vr vs).mp ((below h reg _ _).mp sr).1
  have carry {b v} (hb : K.holds b) (wb : Q.Below w b) (a : Active h b τ r i v) :
      Active h s τ (cut h s τ) i v := by
    have sb := ((below h reg _ _).mp (Q.lower (K.valid hb) sw wb)).1
    exact ((below_iff h reg).mp sb).2.2 τ lt coord _ early i v (active_mono h coord.1 lower vr a)
  exact ((valid_iff h reg).mp vs).2.2 τ lt coord _ early i y (carry hp wp ay) y' (carry hq wq az)

private theorem selected {P Q : Order m} {k p q : V} {G : P.Generic}
    (ch : Chosen P Q X f k p q) (hp : G.holds p) : Selected G X f q :=
  ⟨k,p,_,ch.1,hp,ch.2.2.2.choose_spec⟩

private theorem holds {P Q : Order m} (π : Projection P Q) {G : P.Generic} {K : Q.Generic}
    (agree : ∀ p, G.holds p → K.holds p) {p q}
    (hp : K.holds p) (vq : Q.Valid q) (e : π.Extends G p q) : K.holds q := by
  obtain ⟨d,hd,le⟩ := e
  obtain ⟨t,ht,tp,td⟩ := K.directed hp (agree d hd)
  exact K.upward ht vq (le t tp td)

variable (lc : LimitStage (ofModel h) c) (reg : WA0Beeper.Choice.Regular (ofModel h) δ) (lt : m c δ)
private def DirectedAt (A : (order h c lc.toRegular).Generic) (X f : V) :=
  (∀ q, Selected A X f q → (projection h reg lc.toRegular lt).ActiveCond A q) ∧
  (∀ q t, Selected A X f q → Selected A X f t →
    ∃ b, Selected A X f b ∧ (projection h reg lc.toRegular lt).Extends A b q ∧ (projection h reg lc.toRegular lt).Extends A b t)

variable (spec : ∀ w, m w z ↔ m w u ∨ Mixed h (order h c lc.toRegular) (order h δ reg) c X f w)
  (rz : Raw (ofModel h) z)
  (vu : Valid h c u)
  (directed : ∀ A : (order h c lc.toRegular).Generic, A.holds u → DirectedAt h lc reg lt A X f)

include spec rz

private theorem selected_cut (coord : Coordinate (ofModel h) τ) (ct : m c τ)
    (td : m τ δ) (G : (order h τ coord.1).Generic)
    (hr : G.holds r) (rr : Below h τ r (cut h z τ))
    {b} (pick : Selected ((projection h coord.1 lc.toRegular ct).project h G) X f b)
    (live : (projection h reg lc.toRegular lt).ActiveCond ((projection h coord.1 lc.toRegular ct).project h G) b) :
    G.holds (cut h b τ) := by
  let T := order h τ coord.1
  let ρ := projection h coord.1 lc.toRegular ct
  let A := ρ.project h G
  obtain ⟨k,p,w,hk,hp,o,ev⟩ := pick
  have vp := A.valid hp
  have head := (projection h reg lc.toRegular lt).valid live.1
  have pg := (ρ.project_iff h G vp).mp hp
  have bg := (ρ.project_iff h G head).mp live.2
  obtain ⟨s,hs,sr,sp⟩ := G.directed hr pg
  obtain ⟨t,ht,ts,tb⟩ := G.directed hs bg
  have tr := ((below h coord.1 _ _).mp (T.lower (G.valid hr) ts sr)).1
  have tp := ((below h coord.1 _ _).mp (T.lower (G.valid pg) ts sp)).1
  have rv := (valid h coord.1 _).mp (G.valid hr)
  have le := boundAt h (i := k) lc coord.1 ct spec rz (raw h reg _ live.1)
    (small h lc.toRegular _ vp) ⟨hk,vp,live.1,w,o,ev⟩
    (trans h coord.1 tr rv rr) tp ((below h coord.1 _ _).mp tb).1
  have v := valid_cut h reg coord.1 td ((valid h reg _).mp live.1)
  exact G.upward ht ((valid h coord.1 _).mpr v) ((below h coord.1 _ _).mpr ⟨le,v⟩)

variable [Countable V]
include vu directed

private theorem later_agree (coord : Coordinate (ofModel h) τ) (ct : m c τ)
    (td : m τ δ) (rr : Below h τ r (cut h z τ))
    (a : Active h z τ r i y) (b : Active h z τ r i y') : y = y' := by
  let P := order h c lc.toRegular
  let Q := order h δ reg
  let T := order h τ coord.1
  let π := projection h reg lc.toRegular lt
  let ρ := projection h coord.1 lc.toRegular ct
  let ψ := projection h reg coord.1 td
  have vr := ((below_iff h coord.1).mp rr).1
  have lu := ((valid_iff h lc.toRegular).mp vu).1
  obtain ⟨G,hr⟩ := T.generic_below ((valid h coord.1 _).mpr vr)
  let A := ρ.project h G
  have inA {p} (vp : P.Valid p) (rp : Below h τ r p) : A.holds p :=
    (ρ.project_iff h G vp).mpr (G.upward hr (ρ.tag vp (G.valid hr)).1
      ((below h coord.1 _ _).mpr ⟨rp,incl h coord.1 lc.toRegular ct ((valid h lc.toRegular p).mp vp)⟩))
  have ru : Below h τ r u := by
    apply weaken_target h coord.1 rr ((ofModel h).level_mono ct lu)
    intro w hw
    exact (cut_spec h ..).mpr ⟨(spec w).mpr (.inl hw),
      (ofModel h).level_mono ct ((ofModel h).down lu hw)⟩
  obtain ⟨live,pair⟩ := directed A (inA ((valid h lc.toRegular _).mpr vu) ru)
  have source {x} (e : Active h z τ r i x) :
      ∃ q, Selected A X f q ∧ Active h q τ r i x := by
    obtain ⟨k,p,q,ch,rp,fire⟩ := trigger h lc spec lu (small h lc.toRegular)
      (raw h reg) coord ct e
    exact ⟨q,selected ch (inA ch.2.1 rp),fire⟩
  obtain ⟨v,hv,ev⟩ := source a
  obtain ⟨w,hw,ew⟩ := source b
  obtain ⟨d,hd,dv,dw⟩ := pair _ _ hv hw
  have gd := selected_cut h lc reg lt spec rz coord ct td G hr rr hd (live d hd)
  obtain ⟨K,agree,kd⟩ := ψ.generic_over h G (live d hd).1 gd
  have carries (p) (hp : A.holds p) : K.holds p :=
    (agree p (ρ.tag (A.valid hp) (G.valid hr)).1).mpr ((ρ.project_iff h G (A.valid hp)).mp hp)
  exact generic_agree h reg coord td K (holds π carries kd (live v hv).1 dv)
    (holds π carries kd (live w hw).1 dw) vr ((agree _ (G.valid hr)).mpr hr) ev ew

private theorem mix_valid (low : m z ((ofModel h).level δ)) : Valid h δ z := by
  refine (valid_iff h reg).mpr ⟨low,rz,?_⟩
  intro t ht coord s le k x a y b
  rcases IsOrdinal.compare h coord.1.ord lc.ord with tc|eq|ct
  · exact early_agree h lc spec rz vu coord tc le a b
  · exact (coord.2 (eq.symm ▸ lc)).elim
  · exact later_agree h lc reg lt spec rz vu directed coord ct ht le a b

omit vu directed spec rz in
/-- A single term condition bounds every member selected by the
prescribed generic, in the order of the quotient. -/
theorem mixes : (projection h reg lc.toRegular lt).Mixes ((ofModel h).level c) := by
  intro X hx f fn A live directed
  let P := order h c lc.toRegular
  let Q := order h δ reg
  let π := projection h reg lc.toRegular lt
  let H := ofModel h
  obtain ⟨u,hu,uniform⟩ := π.directedHead h X f A live directed
  have vu := (valid h lc.toRegular _).mp (A.valid hu)
  obtain ⟨lu,ru,_⟩ := (valid_iff h lc.toRegular).mp vu
  obtain ⟨z,spec⟩ := mix_exists h P Q c X f u
  have rz := mix_raw h P Q lc hx fn (small h lc.toRegular) (raw h reg) ru spec
  have carrier : m P.carrier (H.level δ) :=
    H.subset_level lt (small h lc.toRegular)
  have lz := mix_low h reg carrier (H.level_mono lt lu) (H.level_mono lt hx)
    (small h reg) fn spec
  have vz := mix_valid h lc reg lt spec rz vu uniform lz
  refine ⟨z,⟨(valid h reg z).mpr vz,?_⟩,?_⟩
  · change A.holds (cut h z c)
    rwa [head h lc spec lu]
  intro q hq
  obtain ⟨vq,aq⟩ := live q hq
  obtain ⟨k,p,w,hk,hp,o,ev⟩ := hq
  have ch : Chosen P Q X f k p q := ⟨hk,A.valid hp,vq,w,o,ev⟩
  obtain ⟨d,hd,dp,dh⟩ := A.directed hp aq
  refine ⟨d,hd,?_⟩
  intro t tz td
  have proj := (π.tag (A.valid hd) tz.1).2.mp td
  have keep {a} (ha : A.holds a) (da : P.Below d a) : Below h δ t a :=
    ((below h reg t a).mp ((π.tag (A.valid ha) tz.1).2.mpr
      (P.lower (A.valid ha) proj da))).1
  have tz' := ((below h reg _ _).mp tz).1
  have le := boundAt h lc reg lt spec rz (raw h reg q vq)
    (small h lc.toRegular p (A.valid hp)) ch
    (r := t) (by rwa [cut_low h reg lz]) (keep hp dp) (keep aq dh)
  rw [cut_low h reg (small h reg _ vq)] at le
  exact (below h reg t q).mpr ⟨le,(valid h reg q).mp vq⟩

end WA0Beeper.Choice.SetForcing.Term
