import WA0Beeper.Choice.AtomicConstruction
import WA0Beeper.Choice.RegularStage

/-!
# Simultaneous bounds at a regular stage

A small family of bounded sets of indices has one bound below the stage.
Choose the least possible bound for each member by Foundation, and apply
regularity to the resulting graph. This proof works equally for bounds
on indices and for bounds on ranks, and uses no choice in the model.
-/

namespace WA0Beeper.Choice.Regular
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V} {H : Hierarchy m} {σ X : V}
  (reg : Regular H σ) (h : SatisfiesZFWA0 m j)

include reg h

/-- Even for an abstract hierarchy, the rank of an ordinal is itself. -/
theorem rank_eq : H.rank σ = σ := by
  have tr (a) : TransitiveSet m (H.rank a) := by
    intro x hx y hy
    have e := H.ordinal hx
    have l : m y (H.rank x) := by rwa [e]
    rw [← H.ordinal l]
    apply H.trans (H.lower hy)
    rwa [e]
  have ord : IsOrdinal m (H.rank σ) := by
    refine ⟨tr _,fun x hx => ?_⟩
    rw [← H.ordinal hx]
    exact tr x
  rcases IsOrdinal.compare h reg.ord ord with lt|eq|gt
  · exact H.ordinal lt
  · exact eq.symm
  · obtain ⟨s,hs⟩ := Omega.doubleton h σ σ
    have e := H.ordinal (H.lower ((hs σ).mpr (Or.inl rfl)))
    have bad := H.lower gt
    rw [e] at bad
    exact ((omegaOfZF h).asymmetric _ _ bad bad).elim

variable (hx : m X (H.level σ)) {n : Nat} (φ : HF.Formula (n+2)) (ξ : Fin n → V)
  (R : V → V → Prop) (spec : ∀ d w, Holds m φ (Fin.cases d (Fin.cases w ξ)) ↔ R d w)
include hx spec

/-- Collection below σ for witnesses that can be taken in σ. The graph
is functional because we select the least witness, even when the original
relation is many-valued. -/
theorem collect (exists_witness : ∀ d, m d X → ∃ i, m i σ ∧ R d i) :
    ∃ β, m β σ ∧ ∀ d, m d X → ∃ i, m i β ∧ R d i := by
  let least (d i) := m i σ ∧ R d i ∧ ∀ u, m u i → ¬R d u
  have find (d) (hd : m d X) : ∃ i, least d i := by
    let swap : Fin (n+2) → Fin (n+2) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
    obtain ⟨b,hb⟩ := h.separation (rename swap φ) (Fin.cases d ξ) σ
    have mem (i) : m i b ↔ m i σ ∧ R d i := by
      have e : Fin.cases i (Fin.cases d ξ) ∘ swap = Fin.cases d (Fin.cases i ξ) :=
        funext (Fin.cases rfl fun k => Fin.cases rfl (fun _ => rfl) k)
      apply (hb i).trans
      apply and_congr Iff.rfl
      exact (holds_rename ..).trans (e.symm ▸ spec d i)
    obtain ⟨i,hi,ri⟩ := exists_witness d hd
    obtain ⟨w,_,hw,min⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
      b trivial ⟨i,trivial,(mem i).mpr ⟨hi,ri⟩⟩
    obtain ⟨ws,rw⟩ := (mem w).mp hw
    exact ⟨w,ws,rw,fun u uw ru => min _ trivial ((mem _).mpr ⟨reg.ord.1 _ ws u uw,ru⟩) uw⟩
  obtain ⟨t,tr,xt,st,_⟩ := SetForcing.Certificate.hull h X σ σ
  obtain ⟨b,_,_,pairs⟩ := SetForcing.Certificate.doublePower h t tr
  -- The slots for a candidate are [i,d,p,σ,parameters], with u added
  -- at the front to test for smaller witnesses.
  let atI : Fin (n+2) → Fin (n+4) :=
    Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ.succ))
  let atU : Fin (n+2) → Fin (n+5) :=
    Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ))
  let p : HF.Formula (n+2) := ex (ex (andF (ordered 1 0 2) (andF (.mem 0 3)
    (andF (rename atI φ) (.all (.imp (.mem 0 1) (.imp (rename atU φ) .bot)))))))
  obtain ⟨g,hg⟩ := h.separation p (Fin.cases σ ξ) b
  have mem (w) : m w g ↔ m w b ∧ ∃ d i, Ordered m d i w ∧ least d i := by
    apply (hg w).trans
    apply and_congr Iff.rfl
    simp only [p,eval_ex,eval_and,eval_ordered,eval_mem,eval_all,eval_imp,holds_rename]
    apply exists_congr
    intro d
    apply exists_congr
    intro i
    have a : Fin.cases i (Fin.cases d (Fin.cases w (Fin.cases σ ξ))) ∘ atI =
        Fin.cases d (Fin.cases i ξ) :=
      funext (Fin.cases rfl fun k => Fin.cases rfl (fun _ => rfl) k)
    have e (u) : Fin.cases u (Fin.cases i (Fin.cases d (Fin.cases w (Fin.cases σ ξ)))) ∘ atU =
        Fin.cases d (Fin.cases u ξ) :=
      funext (Fin.cases rfl fun k => Fin.cases rfl (fun _ => rfl) k)
    simp only [a,e,spec]
    rfl
  have read (d i) (di : Entry m g d i) : least d i := by
    obtain ⟨w,o,hw⟩ := di
    obtain ⟨_,x,y,f,min⟩ := (mem w).mp hw
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o f
    exact min
  have fn : Functional m g := by
    intro d i u ei eu
    obtain ⟨hi,ri,mi⟩ := read _ _ ei
    obtain ⟨hu,ru,mu⟩ := read _ _ eu
    rcases IsOrdinal.compare h (reg.ord.descend hi) (reg.ord.descend hu) with lt|eq|gt
    · exact (mu _ lt ri).elim
    · exact eq
    · exact (mi _ gt ru).elim
  have low := (H.level_spec _ _).mp hx
  have eq := H.ordinal low
  rw [reg.rank_eq h] at low
  obtain ⟨β,hβ,lim⟩ := reg.bound (H.rank X) low g fn
  refine ⟨β,hβ,?_⟩
  intro d hd
  obtain ⟨i,hi,ri,mi⟩ := find d hd
  obtain ⟨w,o,hw⟩ := pairs d i (tr _ xt _ hd) (tr _ st _ hi)
  refine ⟨i,lim d i ?_ hi ⟨w,o,(mem w).mpr ⟨hw,d,i,o,hi,ri,mi⟩⟩,ri⟩
  rw [H.level_spec,eq]
  exact H.lower hd

private theorem uniform (T : V → V → Prop) (p : HF.Formula 2)
    (test : ∀ w β, Holds m p (two w β) ↔ T w β)
    (mono : ∀ w i β, m i β → m β σ → T w i → T w β)
    (bounded : ∀ d, m d X → ∃ β, m β σ ∧ ∀ w, R d w → T w β) :
    ∃ β, m β σ ∧ ∀ d, m d X → ∀ w, R d w → T w β := by
  let vars : Fin (n+2) → Fin (n+3) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))
  let q : HF.Formula (n+2) := .all (.imp (rename vars φ) (rename (two 0 2) p))
  obtain ⟨β,hβ,lim⟩ := reg.collect h hx q ξ (fun d i => ∀ w, R d w → T w i) (by
    intro d i
    simp only [q,eval_all,eval_imp,holds_rename]
    apply forall_congr'
    intro w
    have a : Fin.cases w (Fin.cases d (Fin.cases i ξ)) ∘ vars = Fin.cases d (Fin.cases w ξ) :=
      funext (Fin.cases rfl fun k => Fin.cases rfl (fun _ => rfl) k)
    have b : Fin.cases w (Fin.cases d (Fin.cases i ξ)) ∘ two (0 : Fin (n+3)) 2 = two w i :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [a,b,spec,test]) bounded
  refine ⟨β,hβ,?_⟩
  intro d hd w hw
  obtain ⟨i,hi,low⟩ := lim d hd
  exact mono w i β hi hβ (low w hw)

/-- One bound on all the ordinals occurring in the family. -/
theorem union_ordinal (bounded : ∀ d, m d X → ∃ β, m β σ ∧ ∀ i, R d i → m i β) :
    ∃ β, m β σ ∧ ∀ d, m d X → ∀ i, R d i → m i β :=
  uniform reg h hx φ ξ R spec m (.mem 0 1) (fun _ _ => Iff.rfl)
    (fun w i β hi hβ => reg.ord.2 β hβ i hi w) bounded

/-- One rank segment contains all the objects occurring in the family. -/
theorem union_rank (bounded : ∀ d, m d X → ∃ β, m β σ ∧ ∀ w, R d w → m w (H.level β)) :
    ∃ β, m β σ ∧ ∀ d, m d X → ∀ w, R d w → m w (H.level β) := by
  let p : HF.Formula 2 := ex (andF (rename (two 0 2) H.level_def.choose) (.mem 1 0))
  refine uniform reg h hx φ ξ R spec (fun w i => m w (H.level i)) p ?_ ?_ bounded
  · intro w i
    have e (u : V) : Fin.cases u (two w i) ∘ two (0 : Fin 3) 2 = two u i :=
      funext (Fin.cases rfl fun _ => rfl)
    simp only [p,eval_ex,eval_and,holds_rename,e,H.level_def.choose_spec,eval_mem,exists_eq_left]
    rfl
  · intro w i β hi _ low
    exact (H.level_spec _ _).mpr (H.trans ((H.level_spec _ _).mp low) (H.lower hi))

end WA0Beeper.Choice.Regular
