import WA0Beeper.Choice.RankNames

/-!
# Subsets of a rank in a later extension

Only the immediate children of a single name need to be considered.
Their ground ranks are bounded strictly below the stage. A bounded
relation recording which children belong to the desired subset becomes
a new name by replacing each condition d with its singleton tag {d}.
-/

namespace WA0Beeper.Choice.SetForcing.RankNames
open LaverWA0 HereditaryModel VonNeumannArithmetic
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)
open SetArithmetic (Holds two)
open Extension (Obj val)

variable {V : Type} {m : V → V → Prop} {j : V → V} {G : Ground m j} {ρ : V}

/-- Both coordinates of every pair in x lie in the level indexed by rank(x). -/
theorem bounded_entries {s : Index G ρ} {x : V} (hx : m x s.val.level) :
    ∃ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < s.val ∧
      ∀ u d, Entry m x u d → m u β.level ∧ m d β.level := by
  let H := Cumulative.ofModel G.theory
  let β : Ordinal G.theory H := ⟨H.rank x,H.ordinal ((H.level_spec ..).mp hx)⟩
  have tr {u v} (hu : m u β.level) (hv : m v u) : m v β.level :=
    (H.level_spec ..).mpr (H.trans (H.lower hv) ((H.level_spec ..).mp hu))
  refine ⟨β,(s.val.low x).mp hx,?_⟩
  rintro u d ⟨w,⟨_,t,_,ht,hw⟩,wx⟩
  have small := tr ((β.low w).mpr (H.lower wx)) ((hw t).mpr (.inr rfl))
  exact ⟨tr small ((ht u).mpr (.inl rfl)),tr small ((ht d).mpr (.inr rfl))⟩

variable (P : Index G ρ → Order m) (δ s : Index G ρ)

/-- Tag a bounded ground relation. Discard anything outside a common
bound on the ranks of the resulting pairs. -/
theorem tagged (L : V) {W : V} (hw : m W s.val.level) :
    ∃ a, m a (names P s) ∧ ∀ x c, Entry m a x c ↔
      ∃ d, Doubleton m d d c ∧ m x (names P s) ∧ (P s).Valid d ∧ m x L ∧ Entry m W x d := by
  obtain ⟨α,lt,low⟩ := bounded_entries (s := s) hw
  obtain ⟨β,ab,bs⟩ := Ground.StageSystem.limit s α lt
  obtain ⟨γ,bc,cs⟩ := Ground.StageSystem.limit s β bs
  obtain ⟨ε,ce,es⟩ := Ground.StageSystem.limit s γ cs
  obtain ⟨_,bound⟩ := Extension.bounds G.theory (P s) (names P s)
  let φ : HF.Formula 4 := andF (.mem 1 2) (VonNeumannArithmetic.entry 3 1 0)
  obtain ⟨b,_,entries⟩ := Extension.build G.theory bound φ (two L W)
    (fun d x => m x L ∧ Entry m W x d) (by
      intro d x
      rw [show φ = andF (.mem 1 2) (VonNeumannArithmetic.entry 3 1 0) from rfl,
        eval_and,eval_mem,eval_entry]
      rfl)
  obtain ⟨a,ha⟩ := G.theory.separation (n := 1) (.mem 0 1) (fun _ => b) ε.level
  have cut (z : V) : m z a ↔ m z ε.level ∧ m z b := ha z
  have same (x c) : Entry m a x c ↔ Entry m b x c := by
    constructor
    · rintro ⟨w,ord,wa⟩
      exact ⟨w,ord,((cut w).mp wa).2⟩
    · intro e
      obtain ⟨d,hd,_,_,_,ed⟩ := (entries x c).mp e
      obtain ⟨lx,ld⟩ := low x d ed
      have xb := Ordinal.mono ab.le lx
      obtain ⟨w,ord,wb⟩ := e
      refine ⟨w,ord,(cut w).mpr ⟨?_,wb⟩⟩
      obtain ⟨u,v,hu,hv,hw⟩ := ord
      exact pair ce (pair bc xb xb hu) (pair bc xb (pair ab ld ld hd) hv) hw
  refine ⟨a,intro_name P (subset es fun z hz => ((cut z).mp hz).1) ?_,
    fun x c => (same x c).trans (entries x c)⟩
  intro x c e
  obtain ⟨d,hd,hx,hp,_⟩ := (entries x c).mp ((same x c).mp e)
  refine ⟨hx,fun p tag => ?_⟩
  have eq : p = d := ((hd p).mp ((tag p).mpr (.inl rfl))).elim id id
  exact eq.symm ▸ hp

theorem subsets (F : (P δ).Generic)
    (bounded : ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < s.val →
      ∀ y : V, ∃ W : V, m W s.val.level ∧ ∀ x, m x β.level →
        (Extension.mem G.theory F (val G.theory F x) (val G.theory F y) ↔
          ∃ d, (P s).Valid d ∧ F.holds d ∧ Entry m W x d))
    {x y : Obj G.theory F}
    (hx : Extension.mem G.theory F x (val G.theory F (Listing.name G.theory (names P s))))
    (sub : ∀ z, Extension.mem G.theory F z y → Extension.mem G.theory F z x) :
    Extension.mem G.theory F y (val G.theory F (Listing.name G.theory (names P s))) := by
  obtain ⟨u,hu,rfl⟩ := (Listing.value G.theory F _ x).mp hx
  obtain ⟨v,rfl⟩ := Extension.rep G.theory F y
  obtain ⟨β,lt,low⟩ := bounded_entries (s := s) ((mem P s u).mp hu).1
  obtain ⟨W,hw,iff⟩ := bounded β lt v
  obtain ⟨a,ha,entries⟩ := tagged P s β.level hw
  refine (Listing.value G.theory F _ _).mpr ⟨a,ha,Extension.extensional G.theory F ?_⟩
  intro z
  rw [Extension.mem_iff_active G.theory F z a]
  constructor
  · rintro ⟨q,hq,t,⟨c,e,tag⟩,rfl⟩
    obtain ⟨d,hd,_,valid,ht,ed⟩ := (entries t c).mp e
    have dc := (hd d).mpr (.inl rfl)
    rcases tag with empty|⟨p,hp,vp,qp⟩
    · exact (empty d dc).elim
    · have eq : d = p := ((hp d).mp dc).elim id id
      subst p
      exact (iff t ht).mpr ⟨d,valid,F.upward hq vp qp,ed⟩
  · intro hz
    obtain ⟨_,_,t,⟨c,e,_⟩,rfl⟩ := (Extension.mem_iff_active G.theory F z u).mp (sub z hz)
    have ht := (low t c e).1
    obtain ⟨d,valid,hd,ed⟩ := (iff t ht).mp hz
    obtain ⟨k,hk⟩ := Theory.Omega.doubleton G.theory d d
    exact ⟨d,hd,t,⟨k,(entries t k).mpr ⟨d,hk,(clean P s u hu t c e).1,valid,ht,ed⟩,
      .inr ⟨d,hk,F.valid hd,(P δ).self (F.valid hd)⟩⟩,rfl⟩

end WA0Beeper.Choice.SetForcing.RankNames
