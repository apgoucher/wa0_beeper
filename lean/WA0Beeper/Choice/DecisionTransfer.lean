import WA0Beeper.Choice.DependentLift
import WA0Beeper.Choice.Decisions

/-!
# Transfer of dependent choice and uniform decisions

Dependent choice below a checked ordinal holds in every generic
extension exactly when every condition forces the bounded statement.
This form of the hypothesis transfers to the next order by elementarity.

For decisions we first work in the projected generic. If it meets each
row of a ground relation, one condition makes every row predense below it.
After strengthening the later condition to lie below this witness,
incompatible early conditions decide vacuously.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename three)
open Extension CheckName

variable {V : Type} {m : V → V → Prop} {j : V → V} {P Q : Order m}

namespace Order

private def dcBelow : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (rename (fun _ => 0) dcFormula))

private theorem dcBelow_spec (h : SatisfiesZFWA0 m j) (A : P.Generic) (κ : V) :
    Holds (mem h A) dcBelow (fun _ => checkedSet h A κ) ↔
      ∀ k, m k κ → DC (mem h A) (checkedSet h A k) := by
  let C := (atomic_equations h P).checkMap h A
  have spec : Holds (mem h A) dcBelow (fun _ => checkedSet h A κ) ↔
      ∀ y, mem h A y (C.send κ) → DC (mem h A) y := by
    rw [dcBelow,eval_all]
    apply forall_congr'
    intro y
    rw [eval_imp,eval_mem,holds_rename]
    exact imp_congr Iff.rfl (eval_dc _ _)
  apply spec.trans
  constructor
  · exact fun all k hk => all (C.send k) (C.forward trivial hk)
  · intro all y hy
    obtain ⟨k,hk,rfl⟩ := (C.members (x := κ) trivial y).mp hy
    exact all k hk

private def allForce (φ : HF.Formula 1) : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (atomic.translate φ 0 1 2 Atomic.slots))

private theorem allForce_spec [Countable V] (h : SatisfiesZFWA0 m j)
    (P : Order m) (φ : HF.Formula 1) (t : V) :
    Holds m (allForce φ) (Atomic.args P (fun _ => t)) ↔
      ∀ A : P.Generic, Holds (mem h A) φ (fun _ => val h A t) := by
  let L := laws h P
  have spec : Holds m (allForce φ) (Atomic.args P (fun _ => t)) ↔
      ∀ p, P.Valid p → atomic.Forces P φ (fun _ => t) p := by
    rw [allForce,eval_all]
    apply forall_congr'
    intro p
    rw [eval_imp,eval_mem,atomic.ground_spec]
    rfl
  apply spec.trans
  constructor
  · intro forces A
    obtain ⟨p,hp⟩ := A.nonempty
    exact (L.truth A h φ (fun _ => t)).mpr ⟨p,hp,forces p (A.valid hp)⟩
  · intro all p hp
    by_contra fail
    obtain ⟨q,le,no⟩ := L.stronger_negation φ _ hp fail
    obtain ⟨A,hq⟩ := P.generic_below le.1
    exact (L.truth A h (.imp φ .bot) (fun _ => t)).mpr ⟨q,hq,no⟩ (all A)

/-- The universal assertion covers all lengths below j κ, even ones
outside the pointwise image of the old lengths. -/
theorem dc_transfer [Countable V] {κ : V} (h : SatisfiesZFWA0 m j)
    (hc : j P.carrier = Q.carrier) (hr : j P.relation = Q.relation)
    (all : ∀ A : P.Generic, ∀ k, m k κ → DC (mem h A) (checkedSet h A k)) :
    ∀ F : Q.Generic, ∀ k, m k (j κ) → DC (mem h F) (checkedSet h F k) := by
  have forced := (allForce_spec h P dcBelow (check h κ)).mpr
    fun A => (dcBelow_spec h A κ).mpr (all A)
  have e := (h.elementary _ _).mp forced
  have eq : j ∘ Atomic.args P (fun _ : Fin 1 => check h κ) =
      Atomic.args Q (fun _ : Fin 1 => check h (j κ)) :=
    funext (Fin.cases hc fun i => Fin.cases hr (fun _ => CheckName.shift h κ) i)
  rw [eq] at e
  exact fun F => (dcBelow_spec h F _).mp ((allForce_spec h Q _ _).mp e F)


open Certificate (belowF)

private def Touches (P : Order m) (R x q : V) :=
  ∃ e, Entry m R x e ∧ P.Valid e ∧ ∃ d, P.Below d q ∧ P.Below d e

private def touchF {n} (x q c l r : Fin n) : HF.Formula n :=
  ex (andF (entry r.succ x.succ 0) (andF (.mem 0 c.succ)
    (ex (andF (belowF 0 q.succ.succ c.succ.succ l.succ.succ)
      (belowF 0 1 c.succ.succ l.succ.succ)))))

/-- A condition in the generic witnesses simultaneous predensity of
all the rows, even if there is no ground choice function for the hits. -/
theorem Generic.predense_rows (A : P.Generic) (h : SatisfiesZFWA0 m j) (X R : V)
    (hits : ∀ x, m x X → ∃ e, A.holds e ∧ Entry m R x e) :
    ∃ u, A.holds u ∧ ∀ x, m x X → ∀ q, P.Below q u →
      ∃ e, Entry m R x e ∧ P.Valid e ∧ ∃ d, P.Below d q ∧ P.Below d e := by
  let η : Fin 4 → V := Fin.cases X (three R P.carrier P.relation)
  -- [u,X,R,carrier,relation]. The first clause binds x and q, the second just x.
  let φ : HF.Formula 5 := orF
    (.all (.imp (.mem 0 2) (.all (.imp (belowF 0 2 5 6) (touchF 1 0 5 6 4)))))
    (ex (andF (.mem 0 2) (.imp (touchF 0 1 4 5 3) .bot)))
  let D (u : V) := (∀ x, m x X → ∀ q, P.Below q u → Touches P R x q) ∨
    ∃ x, m x X ∧ ¬Touches P R x u
  have spec (u) : Holds m φ (Fin.cases u η) ↔ D u := by
    simp only [φ,eval_or,eval_ex,eval_all,eval_imp,eval_and,eval_mem,eval_entry,touchF,belowF]
    rfl
  have dense : P.Dense D := by
    intro p hp
    by_cases good : ∀ x, m x X → ∀ q, P.Below q p → Touches P R x q
    · exact ⟨p,P.self hp,.inl good⟩
    obtain ⟨x,hx,q,qp,no⟩ : ∃ x, m x X ∧ ∃ q, P.Below q p ∧ ¬Touches P R x q := by
      simpa using good
    exact ⟨q,qp,.inr ⟨x,hx,no⟩⟩
  obtain ⟨u,hu,yes|⟨x,hx,no⟩⟩ := A.meet_formula h φ η D spec dense
  · exact ⟨u,hu,yes⟩
  obtain ⟨e,he,hit⟩ := hits x hx
  obtain ⟨d,_,du,de⟩ := A.directed hu he
  exact (no ⟨e,hit,A.valid he,d,du,de⟩).elim

end Order

namespace RankNames
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)

variable {G : Ground m j} {ρ : V}

/-- Decisions witnessed separately at members of the projected generic
suffice for the dense decisions used to build bounded names. -/
theorem decides_of_pointwise (P : Index G ρ → Order m) (δ s : Index G ρ)
    (F : (P δ).Generic) (π : Projection (P s) (P δ))
    (weak : ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < s.val →
      ∀ y : V, ∃ p, F.holds p ∧ ∀ x, m x β.level →
        ∃ d, (π.project G.theory F).holds d ∧
          (Positive (P δ) p y x d ∨ Negative (P δ) p y x d)) :
    Decides P δ s F := by
  intro β lt y
  let A := π.project G.theory F
  obtain ⟨p,hp,point⟩ := weak β lt y
  obtain ⟨R,_,hR⟩ := records G.theory β.level (P s).carrier (P δ) p y true
  obtain ⟨u,hu,rows⟩ := A.predense_rows G.theory β.level R (by
    intro x hx
    obtain ⟨e,he,ans⟩ := point x hx
    exact ⟨e,he,(hR x e).mpr ⟨hx,A.valid he,ans⟩⟩)
  have hit := (π.project_iff G.theory F (A.valid hu)).mp hu
  obtain ⟨p',hp',le,pu⟩ := F.directed hp hit
  have down {r} (rp : (P δ).Below r p') : (P s).Below (π.map r) u :=
    (π.tag (A.valid hu) rp.1).2.mp ((P δ).lower (F.valid hit) rp pu)
  refine ⟨p',hp',fun x hx v hv => ?_⟩
  by_cases compatible : ∃ q, (P s).Below q u ∧ (P s).Below q v
  · obtain ⟨q,qu,qv⟩ := compatible
    obtain ⟨e,hit,ve,d,dq,de⟩ := rows x hx q qu
    have ans : Positive (P δ) p y x e ∨ Negative (P δ) p y x e := ((hR x e).mp hit).2.2
    have below {r} (rd : (P δ).Below r d) : (P δ).Below r e :=
      (π.tag ve rd.1).2.mpr ((P s).lower ve ((π.tag de.1 rd.1).2.mp rd) de)
    refine ⟨d,(P s).lower hv dq qv,?_⟩
    exact ans.imp
      (fun yes r rp rd => yes r ((P δ).lower (F.valid hp) rp le) (below rd))
      (fun no r rp rd => no r ((P δ).lower (F.valid hp) rp le) (below rd))
  · exact ⟨v,(P s).self hv,.inl fun r rp rv =>
      (compatible ⟨π.map r,down rp,(π.tag hv rv.1).2.mp rv⟩).elim⟩

end RankNames
end WA0Beeper.Choice.SetForcing
