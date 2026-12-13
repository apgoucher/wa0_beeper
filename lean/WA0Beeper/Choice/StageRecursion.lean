import WA0Beeper.Choice.AtomicConstruction
import WA0Beeper.Choice.Cumulative

/-!
# Definable recursion for stage relations

At ordinal α we define a relation on Vα. The defining test can inspect
the relations on earlier levels. A history is a single ground set of
triples (β,x,y). Any two histories agree by Foundation at a first
disagreement. Thus a history for α can be obtained by Separation from
a bound on triples, without choosing a history for each β below α.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Certificate
open SetArithmetic (Holds three)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- The recursive test, its formula and its dependence on prior levels. -/
structure StageTest (H : Hierarchy m) where
  step : (V → V → V → Prop) → V → V → V → Prop
  formula : ∀ {n}, Fin n → Fin n → Fin n → Fin n → HF.Formula n
  spec : ∀ {n} (g α x y : Fin n) (ξ : Fin n → V),
    Holds m (formula g α x y) ξ ↔ step (Triple m (ξ g)) (ξ α) (ξ x) (ξ y)
  small : ∀ R α x y, step R α x y → m x (H.level α) ∧ m y (H.level α)
  congr : ∀ (R T : V → V → V → Prop) α, (∀ β, m β α → ∀ x y, R β x y ↔ T β x y) →
    ∀ x y, step R α x y ↔ step T α x y

namespace StageTest
variable {H : Hierarchy m} (S : StageTest H) (h : SatisfiesZFWA0 m j)

private def Hist (g α : V) : Prop :=
  ∀ β, m β α → ∀ x y, Triple m g β x y ↔ S.step (Triple m g) β x y

private def history {n} (g α : Fin n) : HF.Formula n :=
  let t := tripleF g.succ.succ.succ 2 1 0
  let u := S.formula g.succ.succ.succ 2 1 0
  .all (.imp (.mem 0 α.succ) (.all (.all (andF (.imp t u) (.imp u t)))))

private theorem history_spec {n} (g α : Fin n) (ξ : Fin n → V) :
    Holds m (S.history g α) ξ ↔ S.Hist (ξ g) (ξ α) := by
  simp only [history,eval_all,eval_imp,eval_mem,eval_and,triple_spec,S.spec,
    Fin.cases_succ,Fin.cases_zero]
  apply forall_congr'
  intro β
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  exact ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.mp,a.mpr⟩⟩

def rel (α x y : V) : Prop := ∃ g, S.Hist g α ∧ S.step (Triple m g) α x y

def relF {n} (α x y : Fin n) : HF.Formula n :=
  ex (andF (S.history 0 α.succ) (S.formula 0 α.succ x.succ y.succ))

theorem rel_spec {n} (α x y : Fin n) (ξ : Fin n → V) :
    Holds m (S.relF α x y) ξ ↔ S.rel (ξ α) (ξ x) (ξ y) := by
  simp only [relF,eval_ex,eval_and,S.history_spec,S.spec,Fin.cases_zero,Fin.cases_succ]
  rfl

include h

private theorem agree {g f α : V} (ord : IsOrdinal m α) (a : S.Hist g α) (b : S.Hist f α) :
    ∀ β, m β α → ∀ x y, Triple m g β x y ↔ Triple m f β x y := by
  let t : HF.Formula 5 := tripleF 3 2 1 0
  let u : HF.Formula 5 := tripleF 4 2 1 0
  let φ : HF.Formula 3 := .imp (.all (.all (andF (.imp t u) (.imp u t)))) .bot
  obtain ⟨d,hd⟩ := h.separation φ (SetArithmetic.two g f) α
  let same (β) := ∀ x y, Triple m g β x y ↔ Triple m f β x y
  have cut (β) : m β d ↔ m β α ∧ ¬same β := by
    apply (hd β).trans
    change (m β α ∧ Holds m φ _) ↔ _
    simp only [φ,t,u,eval_imp,eval_all,eval_and,triple_spec]
    apply and_congr Iff.rfl
    apply imp_congr _ Iff.rfl
    apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    exact ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩
  intro β hβ
  by_contra bad
  obtain ⟨γ,_,hg,least⟩ := (PureZFCore.sentence_spec ..).mp (h.core .foundation)
    d trivial ⟨β,trivial,(cut _).mpr ⟨hβ,bad⟩⟩
  obtain ⟨lt,no⟩ := (cut _).mp hg
  have prev (δ) (e : m δ γ) : same δ := Classical.byContradiction fun fail =>
    least δ trivial ((cut δ).mpr ⟨ord.1 _ lt _ e,fail⟩) e
  exact no fun x y => (a γ lt x y).trans
    ((S.congr _ _ γ prev x y).trans (b γ lt x y).symm)

private theorem earlier {α g} (ord : IsOrdinal m α) (hist : S.Hist g α) :
    ∀ β, m β α → ∀ x y, Triple m g β x y ↔ S.rel β x y := by
  intro β lt x y
  have small : S.Hist g β := fun γ e => hist γ (ord.1 _ lt _ e)
  rw [hist β lt]
  refine ⟨fun e => ⟨g,small,e⟩,?_⟩
  rintro ⟨f,hf,step⟩
  exact (S.congr _ _ β (S.agree h (ord.descend lt) small hf) x y).mpr step

private theorem triples (α : V) :
    ∃ g, ∀ β, m β α → ∀ x y, Triple m g β x y ↔ S.rel β x y := by
  obtain ⟨a,tr,hα,ha,_⟩ := hull h α (H.level α) α
  obtain ⟨b,tb,inc,pair⟩ := doublePower h a tr
  obtain ⟨c,_,_,out⟩ := doublePower h b tb
  -- The slots are β, x, y, (x,y), row.
  let φ : HF.Formula 1 := ex (ex (ex (ex (andF (ordered 1 2 3)
    (andF (ordered 0 3 4) (S.relF 0 1 2))))))
  obtain ⟨g,hg⟩ := h.separation φ Fin.elim0 c
  have spec (w) : m w g ↔ m w c ∧ ∃ v y x β, Ordered m x y v ∧ Ordered m β v w ∧ S.rel β x y := by
    apply (hg w).trans
    change (m w c ∧ Holds m φ _) ↔ _
    simp only [φ,eval_ex,eval_and,eval_ordered,S.rel_spec]
    rfl
  refine ⟨g,fun β lt x y => ⟨?_,?_⟩⟩
  · rintro ⟨v,o,w,t,hw⟩
    obtain ⟨_,_,_,_,_,o',t',yes⟩ := (spec w).mp hw
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective t t'
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact yes
  · intro eq
    obtain ⟨f,hf,yes⟩ := eq
    obtain ⟨hx,hy⟩ := S.small _ _ _ _ yes
    have low (z) (hz : m z (H.level β)) : m z a :=
      tr _ ha _ ((H.level_spec ..).mpr (H.trans ((H.level_spec ..).mp hz) (H.lower lt)))
    obtain ⟨v,o,hv⟩ := pair x y (low _ hx) (low _ hy)
    obtain ⟨w,t,hw⟩ := out β v (inc _ (tr _ hα _ lt)) hv
    exact ⟨v,o,w,t,(spec w).mpr ⟨hw,v,y,x,β,o,t,f,hf,yes⟩⟩

private theorem exists_hist : ∀ α, IsOrdinal m α → ∃ g, S.Hist g α := by
  let φ : HF.Formula 1 := .imp (ordinalFormula 0) (ex (S.history 0 1))
  apply epsilonInduction h φ Fin.elim0
  · intro α
    simp only [φ,eval_imp,eval_ordinal,eval_ex,S.history_spec]
    rfl
  intro α ih ord
  obtain ⟨g,eq⟩ := S.triples h α
  refine ⟨g,fun β lt x y => ?_⟩
  obtain ⟨f,hf⟩ := ih β lt (ord.descend lt)
  have prev (γ) (u : m γ β) (w z) : Triple m g γ w z ↔ Triple m f γ w z :=
    (eq γ (ord.1 _ lt _ u) w z).trans (S.earlier h (ord.descend lt) hf _ u w z).symm
  rw [eq β lt,S.congr _ _ β prev]
  refine ⟨?_,fun e => ⟨f,hf,e⟩⟩
  rintro ⟨t,ht,e⟩
  exact (S.congr _ _ β (S.agree h (ord.descend lt) ht hf) x y).mp e

theorem equation {α} (ord : IsOrdinal m α) (x y : V) :
    S.rel α x y ↔ S.step S.rel α x y := by
  constructor
  · rintro ⟨g,hg,step⟩
    exact (S.congr _ _ α (S.earlier h ord hg) x y).mp step
  · intro step
    obtain ⟨g,hg⟩ := S.exists_hist h α ord
    exact ⟨g,hg,(S.congr _ _ α (S.earlier h ord hg) x y).mpr step⟩

end StageTest
end WA0Beeper.Choice.SetForcing
