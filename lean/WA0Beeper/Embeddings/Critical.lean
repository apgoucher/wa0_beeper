import WA0Beeper.Embeddings.Basic

/-! Inflation and the least moved rank, using only pure Separation on graphs. -/

noncomputable section
namespace WA0Beeper.DoughertyJech.Embeddings
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)
open WA0Beeper.Theory (omegaOfZF)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m}

namespace Map
variable (a : Map h H)

theorem inflationary (α : Ordinal h H) : α ≤ a.act α := by
  apply le_of_not_gt
  intro bad
  let p : HF.Formula 2 := ex (andF (VonNeumannArithmetic.entry 2 1 0) (.mem 0 1))
  obtain ⟨d,hd⟩ := h.separation p (fun _ => a.graph α) α.val
  have spec (x : V) : m x d ↔ m x α.val ∧ m (a.fn x) x := by
    apply (hd x).trans
    apply and_congr_right
    intro low
    have fx := H.ordinal (x := α.val) (by rwa [α.fixed])
    have inside : m x α.level := (α.low _).mpr (by rwa [fx])
    change Holds m p (two x (a.graph α)) ↔ _
    simp only [p,eval_ex,eval_and,eval_entry,eval_mem]
    change (∃ y, Entry m (a.graph α) x y ∧ m y x) ↔ _
    simp only [(a.spec α).lookup,inside,true_and,exists_eq_left']
  have step (x : V) (down : m (a.fn x) x) := (a.member (a.fn x) x).mp down
  have small : m (a.fn α.val) α.val := bad
  obtain ⟨x,_,hx,minimal⟩ :=
    ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)) d trivial
      ⟨_,trivial,(spec _).mpr ⟨small,step _ small⟩⟩
  obtain ⟨lt,down⟩ := (spec _).mp hx
  have fx := H.ordinal (x := α.val) (by rwa [α.fixed])
  have fa : H.rank (a.fn x) = a.fn x := by rw [a.commute H.rank_def,fx]
  have low : m (a.fn x) α.val := by
    rw [← fa,← α.fixed]
    exact H.trans (y := x) (by rwa [fa,fx]) (by rwa [fx,α.fixed])
  exact minimal _ trivial ((spec _).mpr ⟨low,step _ down⟩) down

theorem critical : ∃ α : Ordinal h H, a.act α ≠ α ∧ ∀ x, m x α.level → a.fn x = x := by
  obtain ⟨u,hu⟩ := a.moves
  obtain ⟨β,hub⟩ := Ordinal.above h H u
  let p : HF.Formula 2 := .imp (VonNeumannArithmetic.entry 1 0 0) .bot
  obtain ⟨d,hd⟩ := h.separation p (fun _ => a.graph β) β.level
  have spec (x : V) : m x d ↔ m x β.level ∧ a.fn x ≠ x := by
    apply (hd x).trans
    apply and_congr_right
    intro low
    change ¬Holds m (VonNeumannArithmetic.entry 1 0 0) (two x (a.graph β)) ↔ _
    rw [eval_entry]
    change ¬ Entry m (a.graph β) x x ↔ _
    rw [(a.spec β).lookup,and_iff_right low]
  obtain ⟨x,hx,minimal⟩ := H.least h d ⟨u,(spec u).mpr ⟨hub,hu⟩⟩
  obtain ⟨lt,ne⟩ := (spec _).mp hx
  have lower := (H.level_spec ..).mp lt
  let α : Ordinal h H := ⟨H.rank x,H.ordinal lower⟩
  have fixed (y) (hy : m (H.rank y) (H.rank x)) : a.fn y = y :=
    Classical.byContradiction fun bad => minimal y
      ((spec y).mpr ⟨(H.level_spec ..).mpr (H.trans hy lower),bad⟩) hy
  refine ⟨α,?_,fun y hy => fixed y ((α.low _).mp hy)⟩
  intro eq
  have e : H.rank (a.fn x) = H.rank x :=
    (a.commute H.rank_def x).trans (congrArg Ordinal.val eq)
  apply ne
  apply ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    _ trivial _ trivial
  intro y _
  constructor
  · intro hy
    have l := H.lower hy
    rw [e] at l
    exact (a.member ..).mpr (by rwa [fixed y l])
  · intro hy
    have t := (a.member ..).mp hy
    rwa [fixed y (H.lower hy)] at t

def cr : Ordinal h H := a.critical.choose

theorem moves_cr : a.act a.cr ≠ a.cr := a.critical.choose_spec.1

theorem fixes (x : V) (hx : m x a.cr.level) : a.fn x = x :=
  a.critical.choose_spec.2 x hx

end Map
end WA0Beeper.DoughertyJech.Embeddings
