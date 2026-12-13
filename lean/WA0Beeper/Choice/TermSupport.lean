import WA0Beeper.Choice.LimitStage
import WA0Beeper.Choice.TermRows

/-!
# Supports for term conditions

A raw condition is a set of typed rows, bounded in rank below every
regular stage and using a bounded set of indices at each coordinate.
These two bounds are preserved by taking subsets and finite unions.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Term
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory
open SetArithmetic (Holds rename holds_rename two)
variable {V : Type} {m : V → V → Prop} {j : V → V} {H : Hierarchy m}
  {p q u w σ i y a θ : V} (h : SatisfiesZFWA0 m j)

def Raw (H : Hierarchy m) (p : V) : Prop :=
  (∀ w, m w p → ∃ σ i y a, Row m w σ i y a ∧ Coordinate H σ ∧
    m i σ ∧ m y (H.level σ) ∧ m a (H.level σ)) ∧
  (∀ θ, WA0Beeper.Choice.Regular H θ → ∃ β, m β θ ∧ ∀ w, m w p → m w (H.level θ) →
    m w (H.level β)) ∧
  (∀ σ, Coordinate H σ → ∃ β, m β σ ∧ ∀ i y a, Has m p σ i y a → m i β)

def inLevelF (H : Hierarchy m) {n} (x θ : Fin n) : HF.Formula n :=
  ex (andF (rename (two 0 θ.succ) H.level_def.choose) (.mem x.succ 0))

theorem eval_inLevel (H : Hierarchy m) {n} (x θ : Fin n) (η : Fin n → V) :
    Holds m (inLevelF H x θ) η ↔ m (η x) (H.level (η θ)) := by
  have eq (a : V) : Fin.cases a η ∘ two 0 θ.succ = two a (η θ) :=
    funext (Fin.cases rfl fun _ => rfl)
  simp only [inLevelF,eval_ex,eval_and,holds_rename,eq,H.level_def.choose_spec,
    eval_mem,Fin.cases_succ,Fin.cases_zero,exists_eq_left]

def coordinateF (H : Hierarchy m) {n} (σ : Fin n) : HF.Formula n :=
  rename (fun _ => σ) (coordinateFormula H)

theorem eval_coordinate (H : Hierarchy m) {n} (σ : Fin n) (η : Fin n → V) :
    Holds m (coordinateF H σ) η ↔ Coordinate H (η σ) :=
  (holds_rename ..).trans (coordinate_spec H (η σ))

def regularF (H : Hierarchy m) {n} (σ : Fin n) : HF.Formula n :=
  rename (fun _ => σ) (regularFormula H)

theorem eval_regular (H : Hierarchy m) {n} (σ : Fin n) (η : Fin n → V) :
    Holds m (regularF H σ) η ↔ WA0Beeper.Choice.Regular H (η σ) :=
  (holds_rename ..).trans (regular_spec H (η σ))

def rawF (H : Hierarchy m) : HF.Formula 1 :=
  let typed : HF.Formula 6 := andF (rowF 4 3 2 1 0) (andF (coordinateF H 3)
    (andF (.mem 2 3) (andF (inLevelF H 1 3) (inLevelF H 0 3))))
  let rank : HF.Formula 4 := .imp (.mem 0 3) (.imp (inLevelF H 0 2) (inLevelF H 0 1))
  let index : HF.Formula 6 := .imp (hasF 5 4 2 1 0) (.mem 2 3)
  andF (.all (.imp (.mem 0 1) (ex (ex (ex (ex typed)))))) (andF
    (.all (.imp (regularF H 0) (ex (andF (.mem 0 1) (.all rank)))))
    (.all (.imp (coordinateF H 0) (ex (andF (.mem 0 1) (.all (.all (.all index))))))))

theorem raw_spec (H : Hierarchy m) (p : V) :
    Holds m (rawF H) (fun _ => p) ↔ Raw H p := by
  simp only [rawF,eval_and,eval_all,eval_imp,eval_mem,eval_ex,eval_row,eval_coordinate,
    eval_inLevel,eval_regular,eval_has]
  rfl

theorem Raw.subset (hp : Raw H p) (sub : ∀ w, m w q → m w p) : Raw H q := by
  refine ⟨fun w hw => hp.1 w (sub w hw),?_,?_⟩
  · intro θ reg
    obtain ⟨β,lt,low⟩ := hp.2.1 θ reg
    exact ⟨β,lt,fun w hw => low w (sub w hw)⟩
  · intro σ coord
    obtain ⟨β,lt,low⟩ := hp.2.2 σ coord
    exact ⟨β,lt,fun i y a ⟨w,hw,o⟩ => low i y a ⟨w,sub w hw,o⟩⟩

theorem Raw.typed (hp : Raw H p) (row : Has m p σ i y a) :
    Coordinate H σ ∧ m i σ ∧ m y (H.level σ) ∧ m a (H.level σ) := by
  obtain ⟨w,hw,e⟩ := row
  obtain ⟨_,_,_,_,o,k⟩ := hp.1 _ hw
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e.injective o
  exact k

theorem Raw.bounded (hp : Raw H p) (reg : WA0Beeper.Choice.Regular H θ)
    (sub : ∀ w, m w q → m w p ∧ m w (H.level θ)) : m q (H.level θ) := by
  obtain ⟨β,lt,low⟩ := hp.2.1 θ reg
  exact H.subset_level lt fun w hw => low w (sub w hw).1 (sub w hw).2

include h

theorem common {β γ} (reg : WA0Beeper.Choice.Regular H θ) (hb : m β θ) (hg : m γ θ) :
    ∃ δ, m δ θ ∧ m β δ ∧ m γ δ := by
  rcases IsOrdinal.compare h (reg.ord.descend hb) (reg.ord.descend hg) with lt|rfl|gt
  · obtain ⟨δ,k,d⟩ := reg.limit _ hg
    exact ⟨δ,d,reg.ord.2 _ d _ k _ lt,k⟩
  · obtain ⟨δ,k,d⟩ := reg.limit _ hb
    exact ⟨δ,d,k,k⟩
  · obtain ⟨δ,k,d⟩ := reg.limit _ hb
    exact ⟨δ,d,k,reg.ord.2 _ d _ k _ gt⟩

theorem Raw.union (hp : Raw H p) (hq : Raw H q) (eq : ∀ z, m z u ↔ m z p ∨ m z q) :
    Raw H u := by
  refine ⟨fun z hz => ((eq z).mp hz).elim (hp.1 z) (hq.1 z),?_,?_⟩
  · intro θ reg
    obtain ⟨β,hb,low⟩ := hp.2.1 θ reg
    obtain ⟨γ,hg,low'⟩ := hq.2.1 θ reg
    obtain ⟨δ,hd,bd,gd⟩ := common h reg hb hg
    refine ⟨δ,hd,fun z hz small => ?_⟩
    rcases (eq z).mp hz with l|r
    · exact H.level_mono bd (low z l small)
    · exact H.level_mono gd (low' z r small)
  · intro σ coord
    obtain ⟨β,hb,low⟩ := hp.2.2 σ coord
    obtain ⟨γ,hg,low'⟩ := hq.2.2 σ coord
    obtain ⟨δ,hd,bd,gd⟩ := common h coord.1 hb hg
    refine ⟨δ,hd,?_⟩
    rintro i y a ⟨w,hw,o⟩
    rcases (eq w).mp hw with l|r
    · exact coord.1.ord.2 _ hd _ bd i (low i y a ⟨w,l,o⟩)
    · exact coord.1.ord.2 _ hd _ gd i (low' i y a ⟨w,r,o⟩)

theorem Raw.singleton (row : Row m w σ i y a) (coord : Coordinate H σ)
    (hi : m i σ) (hy : m y (H.level σ)) (ha : m a (H.level σ))
    (one : ∀ z, m z q → z = w) : Raw H q := by
  refine ⟨fun z hz => ⟨σ,i,y,a,(one z hz).symm ▸ row,coord,hi,hy,ha⟩,?_,?_⟩
  · intro θ reg
    by_cases low : m w (H.level θ)
    · obtain ⟨β,hb,b⟩ := reg.level_bound h low
      exact ⟨β,hb,fun z hz _ => (one z hz).symm ▸ b⟩
    · obtain ⟨β,hb⟩ := reg.nonempty
      exact ⟨β,hb,fun z hz e => (low (one z hz ▸ e)).elim⟩
  · intro τ k
    by_cases eq : σ = τ
    · subst τ
      obtain ⟨β,b,hb⟩ := coord.1.limit _ hi
      refine ⟨β,hb,?_⟩
      rintro j z u ⟨t,ht,e⟩
      obtain rfl := one t ht
      exact (row.injective e).2.1 ▸ b
    · obtain ⟨β,hb⟩ := k.1.nonempty
      refine ⟨β,hb,?_⟩
      rintro j z u ⟨t,ht,e⟩
      obtain rfl := one t ht
      exact (eq (row.injective e).1).elim

theorem Raw.insert (hp : Raw H p) (row : Row m w σ i y a) (coord : Coordinate H σ)
    (hi : m i σ) (hy : m y (H.level σ)) (ha : m a (H.level σ))
    (eq : ∀ z, m z q ↔ m z p ∨ z = w) : Raw H q := by
  obtain ⟨t,ht⟩ := Omega.doubleton h w w
  have raw : Raw H t := Raw.singleton h row coord hi hy ha (fun z hz => ((ht z).mp hz).elim id id)
  exact hp.union h raw fun z => (eq z).trans (or_congr Iff.rfl (by rw [ht,or_self]))

/-- The index bound itself is fresh. At this index we can insert a
row with any given value and an empty antecedent. -/
theorem Raw.fresh {ε} (hp : Raw H p) (coord : Coordinate H σ)
    (hy : m y (H.level σ)) (he : Empty m ε) :
    ∃ i w, m i σ ∧ Row m w σ i y ε ∧ (∀ z a, ¬Has m p σ i z a) ∧
      ∀ q, (∀ z, m z q ↔ m z p ∨ z = w) → Raw H q := by
  obtain ⟨i,hi,low⟩ := hp.2.2 σ coord
  obtain ⟨w,row⟩ := row_exists h σ i y ε
  have small : m ε (H.level σ) :=
    (H.level_spec ..).mpr (H.subset (fun z hz => (he z hz).elim) ((H.level_spec ..).mp hy))
  refine ⟨i,w,hi,row,?_,fun _ => hp.insert h row coord hi hy small⟩
  intro z a e
  have bad := low i z a e
  exact (omegaOfZF h).asymmetric _ _ bad bad

end WA0Beeper.Choice.SetForcing.Term
