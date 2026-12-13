import WA0Beeper.Choice.Predense
import WA0Beeper.Choice.BoundedNames

/-!
# Recording decisions in an earlier rank

For each candidate child x the deciding conditions in the earlier
order are dense. A common bound on predense subfamilies lets the
projected generic meet those decisions at bounded rank. Store just the
positive answers. This is the ground relation needed to name a subset.
-/

namespace WA0Beeper.Choice.SetForcing.RankNames
open LaverWA0 HereditaryModel VonNeumannArithmetic
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)
open SetArithmetic (Holds rename holds_rename)
open Extension (Obj val)
open Certificate (belowF)

variable {V : Type} {m : V → V → Prop} {j : V → V} {G : Ground m j} {ρ : V}

def Positive (Q : Order m) (p y x d : V) : Prop :=
  ∀ r, Q.Below r p → Q.Below r d → atomic.Member Q r x y

def Negative (Q : Order m) (p y x d : V) : Prop :=
  ∀ r, Q.Below r p → Q.Below r d → ¬atomic.Member Q r x y

/-- Record either all decisions or just the positive decisions for
children in X and conditions in B. -/
theorem records (h : SatisfiesZFWA0 m j) (X B : V) (Q : Order m) (p y : V) (all : Bool) :
    ∃ R, (∀ w, m w R → ∃ x d, m x X ∧ m d B ∧ Ordered m x d w) ∧
      ∀ x d, Entry m R x d ↔ m x X ∧ m d B ∧
        (if all then Positive Q p y x d ∨ Negative Q p y x d else Positive Q p y x d) := by
  obtain ⟨c,tr,hx,hb,_⟩ := Certificate.hull h X B B
  obtain ⟨b,_,_,pairs⟩ := Certificate.doublePower h c tr
  -- The innermost slots are [r,x,d,w,X,B,y,p,carrier,relation].
  let η : Fin 6 → V := Fin.cases X (Atomic.five B y p Q.carrier Q.relation)
  let atom : HF.Formula 10 := rename (Atomic.five 0 1 6 8 9) atomic.member
  let test (a : HF.Formula 10) : HF.Formula 9 :=
    .all (.imp (belowF 0 7 8 9) (.imp (belowF 0 2 8 9) a))
  let ans := if all then orF (test atom) (test (.imp atom .bot)) else test atom
  let φ : HF.Formula 7 := ex (ex (andF (.mem 0 3) (andF (.mem 1 4) (andF (ordered 0 1 2) ans))))
  obtain ⟨R,hR⟩ := h.separation φ η b
  have spec (w) : m w R ↔ m w b ∧ ∃ d x, m x X ∧ m d B ∧ Ordered m x d w ∧
      (if all then Positive Q p y x d ∨ Negative Q p y x d else Positive Q p y x d) := by
    apply (hR w).trans
    change (m w b ∧ Holds m φ _) ↔ _
    cases all <;> simp only [φ,ans,test,atom,Bool.false_eq_true,if_false,if_true,
      eval_ex,eval_and,eval_mem,eval_ordered,eval_or,eval_all,eval_imp,belowF,eval_entry,
      holds_rename,Atomic.mapFive] <;> rfl
  refine ⟨R,?_,?_⟩
  · intro w hw
    obtain ⟨_,d,x,u,v,o,_⟩ := (spec w).mp hw
    exact ⟨x,d,u,v,o⟩
  · intro x d
    constructor
    · rintro ⟨w,o,hw⟩
      obtain ⟨_,e,z,u,v,o',k⟩ := (spec w).mp hw
      obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective o o'
      exact ⟨u,v,k⟩
    · rintro ⟨u,v,k⟩
      obtain ⟨w,o,wb⟩ := pairs x d (tr _ hx _ u) (tr _ hb _ v)
      exact ⟨w,o,(spec w).mpr ⟨wb,d,x,u,v,o,k⟩⟩

/-- A generic meets a predense set of conditions given by a row of R
restricted to B. Meet its downward closure and then go upwards. -/
theorem hit (h : SatisfiesZFWA0 m j) {Q : Order m} (F : Q.Generic) (R x B : V)
    (predense : ∀ p, Q.Valid p → ∃ d, m d B ∧ Q.Valid d ∧ Entry m R x d ∧
      ∃ r, Q.Below r p ∧ Q.Below r d) :
    ∃ d, m d B ∧ Q.Valid d ∧ Entry m R x d ∧ F.holds d := by
  let η := Atomic.five B Q.carrier R x Q.relation
  let φ : HF.Formula 6 := ex (andF (.mem 0 2) (andF (.mem 0 3)
    (andF (VonNeumannArithmetic.entry 4 5 0) (VonNeumannArithmetic.entry 6 1 0))))
  let D (r : V) := ∃ d, m d B ∧ Q.Valid d ∧ Entry m R x d ∧ Entry m Q.relation r d
  have spec (r) : Holds m φ (Fin.cases r η) ↔ D r := by
    simp only [φ,eval_ex,eval_and,eval_mem,eval_entry]
    rfl
  obtain ⟨r,hr,d,bd,vd,ed,rd⟩ := F.meet_formula h φ η D spec (by
    intro p hp
    obtain ⟨d,bd,vd,ed,r,rp,rd⟩ := predense p hp
    exact ⟨r,rp,d,bd,vd,ed,rd.2⟩)
  exact ⟨d,bd,vd,ed,F.upward hr vd ⟨F.valid hr,rd⟩⟩

/-- A set of pairs from two bounded levels belongs to the limit rank. -/
theorem pairs_low (s : Index G ρ) {α β : Ordinal G.theory (Cumulative.ofModel G.theory)}
    (ha : α < s.val) (hb : β < s.val) {R : V}
    (rows : ∀ w, m w R → ∃ x d, m x α.level ∧ m d β.level ∧ Ordered m x d w) :
    m R s.val.level := by
  obtain ⟨γ,u,v⟩ := Ground.StageSystem.limit s (max α β) (max_lt ha hb)
  obtain ⟨ε,k,l⟩ := Ground.StageSystem.limit s γ v
  refine subset l fun w hw => ?_
  obtain ⟨x,d,hx,hd,a,b,sa,sb,sw⟩ := rows w hw
  have lx := Ordinal.mono (le_max_left α β) hx
  have ld := Ordinal.mono (le_max_right α β) hd
  exact pair k (pair u lx lx sa) (pair u lx ld sb) sw

variable (P : Index G ρ → Order m) (δ s : Index G ρ) (F : (P δ).Generic)

abbrev BoundedPredense : Prop :=
  (P s).BoundedPredense (Cumulative.ofModel G.theory) s.val.val

def Decides : Prop :=
  ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < s.val →
    ∀ y : V, ∃ p, F.holds p ∧ ∀ x, m x β.level → ∀ u, (P s).Valid u →
      ∃ d, (P s).Below d u ∧ (Positive (P δ) p y x d ∨ Negative (P δ) p y x d)

/-- For a whole bounded level, one condition p in the later generic
makes decisions by earlier conditions dense. A common rank bound for
predense subsets of these rows suffices to record their true answers. -/
theorem bounded_truth (bounded : BoundedPredense P s) (π : Projection (P s) (P δ))
    (decide : Decides P δ s F) (β : Ordinal G.theory (Cumulative.ofModel G.theory))
    (lt : β < s.val) (y : V) :
    ∃ W, m W s.val.level ∧ ∀ x, m x β.level →
      (Extension.mem G.theory F (val G.theory F x) (val G.theory F y) ↔
        ∃ d, (P s).Valid d ∧ F.holds d ∧ Entry m W x d) := by
  obtain ⟨p,hp,dense⟩ := decide β lt y
  obtain ⟨R,_,hR⟩ := records G.theory β.level (P s).carrier (P δ) p y true
  let H := Cumulative.ofModel G.theory
  have small : m β.level s.val.level := by
    apply (s.val.low _).mpr
    rw [Ordinal.level,H.rank_level,β.fixed]
    exact lt
  obtain ⟨a,ha,rows⟩ := bounded β.level small R (by
    intro x hx u hu
    obtain ⟨d,du,ans⟩ := dense x hx u hu
    exact ⟨d,du,(hR x d).mpr ⟨hx,du.1,ans⟩⟩)
  let α : Ordinal G.theory H := ⟨a,H.ordinal (x := s.val.val) (by rwa [s.val.fixed])⟩
  obtain ⟨W,clean,hW⟩ := records G.theory β.level α.level (P δ) p y false
  refine ⟨W,pairs_low s lt (show α < s.val from ha) clean,fun x hx => ?_⟩
  have L := Extension.laws G.theory (P δ)
  apply (L.obj_mem F x y).trans
  constructor
  · rintro ⟨q,hq,yes⟩
    obtain ⟨d,low,vd,ed,hitd⟩ := hit G.theory (π.project G.theory F) R x α.level (rows x hx)
    have hd := (π.project_iff G.theory F vd).mp hitd
    have ans : Positive (P δ) p y x d ∨ Negative (P δ) p y x d := ((hR x d).mp ed).2.2
    refine ⟨d,vd,hd,(hW x d).mpr ⟨hx,low,ans.resolve_right ?_⟩⟩
    intro no
    obtain ⟨t,ht,tp,td⟩ := F.directed hp hd
    obtain ⟨r,_,rt,rq⟩ := F.directed ht hq
    exact no r ((P δ).lower (F.valid hp) rt tp) ((P δ).lower (F.valid hd) rt td)
      (L.mem_mono x y (F.valid hq) rq yes)
  · rintro ⟨d,_,hd,ed⟩
    have yes : Positive (P δ) p y x d := ((hW x d).mp ed).2.2
    obtain ⟨r,hr,rp,rd⟩ := F.directed hp hd
    exact ⟨r,hr,yes r rp rd⟩

theorem subsets_of_decisions (bounded : BoundedPredense P s) (π : Projection (P s) (P δ))
    (decide : Decides P δ s F) {x y : Obj G.theory F}
    (hx : Extension.mem G.theory F x (val G.theory F (Listing.name G.theory (names P s))))
    (sub : ∀ z, Extension.mem G.theory F z y → Extension.mem G.theory F z x) :
    Extension.mem G.theory F y (val G.theory F (Listing.name G.theory (names P s))) :=
  subsets P δ s F (bounded_truth P δ s F bounded π decide) hx sub

end WA0Beeper.Choice.SetForcing.RankNames
