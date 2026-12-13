import WA0Beeper.Choice.TermLaws

/-!
# The term order as a ground set

At a regular stage σ, the conditions and all ordered pairs of conditions
lie in Vσ. Separation gives the carrier and the graph of the order.
Their definitions have σ as their only parameter, so both commute with j.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds two rename holds_rename)
open Cumulative (ofModel)

variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
  {σ : V}
local notation "Reg" => WA0Beeper.Choice.Regular (ofModel h)

private theorem conditions (reg : Reg σ) : ∃ C, ∀ p, m p C ↔ Valid h σ p := by
  obtain ⟨C,mem⟩ := h.separation (n := 1) ((test h).relF 1 0 0) (fun _ => σ)
    ((ofModel h).level σ)
  refine ⟨C,fun p => (mem p).trans ?_⟩
  apply (and_congr Iff.rfl ((test h).rel_spec 1 0 0 (two p σ))).trans
  exact ⟨And.right,fun v => ⟨((valid_iff h reg).mp v).1,v⟩⟩

private def edgeF : HF.Formula 2 :=
  ex (ex (andF (ordered 1 0 2) (andF ((test h).relF 3 1 0) ((test h).relF 3 0 0))))

private theorem edge_spec (σ w : V) :
    Holds m (edgeF h) (two w σ) ↔ ∃ p q, Ordered m p q w ∧ Below h σ p q ∧ Valid h σ q := by
  simp only [edgeF,eval_ex,eval_and,eval_ordered,StageTest.rel_spec]
  rfl

private theorem edges (reg : Reg σ) : ∃ E, ∀ w, m w E ↔
    ∃ p q, Ordered m p q w ∧ Below h σ p q ∧ Valid h σ q := by
  obtain ⟨E,mem⟩ := h.separation (edgeF h) (fun _ => σ) ((ofModel h).level σ)
  refine ⟨E,fun w => (mem w).trans ((and_congr Iff.rfl (edge_spec h σ w)).trans ?_)⟩
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨p,q,o,pq,hq⟩ := e
  have hp := ((below_iff h reg).mp pq).1
  exact reg.ordered_low h ((valid_iff h reg).mp hp).1 ((valid_iff h reg).mp hq).1 o

private theorem edge (reg : Reg σ) (p q : V) :
    Entry m (edges h reg).choose p q ↔ Below h σ p q ∧ Valid h σ q := by
  constructor
  · rintro ⟨w,o,hw⟩
    obtain ⟨p',q',o',e⟩ := ((edges h reg).choose_spec w).mp hw
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact e
  · intro e
    obtain ⟨w,o⟩ := Theory.Sets.orderedPair h p q
    exact ⟨w,o,((edges h reg).choose_spec w).mpr ⟨p,q,o,e⟩⟩

include h in
private theorem move (φ : HF.Formula 2) (σ a b : V)
    (left : ∀ x, m x a ↔ Holds m φ (two x σ))
    (right : ∀ x, m x b ↔ Holds m φ (two x (j σ))) : j a = b := by
  let q := rename (two (0 : Fin 3) 2) φ
  let p : HF.Formula 2 := .all (andF (.imp (.mem 0 1) q) (.imp q (.mem 0 1)))
  have spec (ρ : Fin 2 → V) : Holds m p ρ ↔
      ∀ x, m x (ρ 0) ↔ Holds m φ (two x (ρ 1)) := by
    simp only [p,q,eval_all,eval_and,eval_imp,eval_mem,holds_rename]
    apply forall_congr'
    intro x
    have eq : Fin.cases x ρ ∘ two (0 : Fin 3) 2 = two x (ρ 1) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [eq]
    exact ⟨fun u => ⟨u.1,u.2⟩,fun u => ⟨u.mp,u.mpr⟩⟩
  have result := (spec _).mp ((h.elementary p (two a σ)).mp ((spec _).mpr left))
  exact (PureZFCore.sentence_spec ..).mp (h.core .extensionality)
    _ trivial _ trivial fun x _ => (result x).trans (right x).symm

def order (σ : V) (reg : Reg σ) : Order m where
  carrier := (conditions h reg).choose
  relation := (edges h reg).choose
  nonempty := ⟨_,((conditions h reg).choose_spec _).mpr (empty_valid h reg (omegaOfZF h).empty)⟩
  refl := by
    intro p hp
    have v := ((conditions h reg).choose_spec p).mp hp
    exact (edge h reg p p).mpr ⟨v,v⟩
  trans := by
    intro p q r _ _ _ e d
    obtain ⟨pq,hq⟩ := (edge h reg p q).mp e
    obtain ⟨qr,hr⟩ := (edge h reg q r).mp d
    exact (edge h reg p r).mpr ⟨trans h reg pq hq qr,hr⟩

theorem valid (reg : Reg σ) (p : V) : (order h σ reg).Valid p ↔ Valid h σ p :=
  (conditions h reg).choose_spec p

theorem below (reg : Reg σ) (p q : V) :
    (order h σ reg).Below p q ↔ Below h σ p q ∧ Valid h σ q := by
  change ((order h σ reg).Valid p ∧ Entry m (edges h reg).choose p q) ↔ _
  rw [valid h reg,edge h reg]
  exact ⟨And.right,fun e => ⟨((below_iff h reg).mp e.1).1,e⟩⟩

theorem shift (reg : Reg σ) (next : Reg (j σ)) :
    j (order h σ reg).carrier = (order h (j σ) next).carrier ∧
    j (order h σ reg).relation = (order h (j σ) next).relation := by
  constructor
  · apply move h ((test h).relF 1 0 0) σ
    · exact fun p => (valid h reg p).trans ((test h).rel_spec 1 0 0 (two p σ)).symm
    · exact fun p => (valid h next p).trans ((test h).rel_spec 1 0 0 (two p (j σ))).symm
  · apply move h (edgeF h) σ
    · exact fun w => ((edges h reg).choose_spec w).trans (edge_spec h σ w).symm
    · exact fun w => ((edges h next).choose_spec w).trans (edge_spec h (j σ) w).symm

end WA0Beeper.Choice.SetForcing.Term
