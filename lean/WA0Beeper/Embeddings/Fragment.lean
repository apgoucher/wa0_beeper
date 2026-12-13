import WA0Beeper.Embeddings.Partial

/-!
# A finite list of tests for the partial maps

Besides the formulas in PartialMap itself, we need membership and the
defining formulas for rank and level. These ensure that ordinal names
map to ordinal names, that their levels are carried along, and that the
action on ordinals is inflationary even in externally ill-founded models.
-/

noncomputable section
set_option autoImplicit false

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}

abbrev Fragment := List (Σ n : Nat, HF.Formula n)

def Respects (m : V → V → Prop) (U : V) (fn : V → V) (L : Fragment) : Prop :=
  ∀ {n} (φ : HF.Formula n), (⟨n,φ⟩ : Σ n, HF.Formula n) ∈ L → Preserves m U fn φ

def partialFragment (h : SatisfiesZFWA0 m j) (H : Hierarchy m) : Fragment :=
  [⟨2,.mem 0 1⟩,⟨2,H.rank_def.choose⟩,⟨2,H.level_def.choose⟩,⟨1,symbols.zero⟩,
   ⟨3,((realization h H).atoms h).application⟩,⟨4,((realization h H).atoms h).chartFormula⟩,
   ⟨3,trim⟩,⟨3,interF⟩,⟨2,identityF⟩,⟨2,fixesF⟩]

private theorem respects_cons {U : V} {fn : V → V} {L : Fragment} {n : Nat}
    {p : HF.Formula n} (r : Respects m U fn (⟨n,p⟩ :: L)) :
    Preserves m U fn p ∧ Respects m U fn L :=
  ⟨r _ List.mem_cons_self,fun q hq => r q (List.mem_cons_of_mem _ hq)⟩

private theorem preserves_two {U : V} {fn : V → V} {p : HF.Formula 2}
    (r : Preserves m U fn p) {x y : V} (hx : m x U) (hy : m y U) :
    Holds m p (two x y) → Holds m p (two (fn x) (fn y)) := by
  have e : fn ∘ two x y = two (fn x) (fn y) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [← e]
  exact r (two x y) (Fin.cases hx fun _ => hy)

/-- If the image of x belongs to x, the same holds for its image.
The set of all such x in U would contradict Foundation. -/
private theorem no_decrease (h : SatisfiesZFWA0 m j) (U g : V) (fn : V → V)
    (tr : ∀ {x y}, m y U → m x y → m x U)
    (graph : ∀ x, m x U → ∀ y, Entry m g x y ↔ fn x = y)
    (mem : Preserves m U fn (.mem (0 : Fin 2) 1)) :
    ∀ x, m x U → ¬ m (fn x) x := by
  let p : HF.Formula 2 := ex (andF (VonNeumannArithmetic.entry 2 1 0) (.mem 0 1))
  obtain ⟨d,hd⟩ := h.separation p (fun _ => g) U
  have spec (x : V) : m x d ↔ m x U ∧ m (fn x) x := by
    apply (hd _).trans
    apply and_congr_right
    intro hx
    change Holds m p (two x g) ↔ _
    simp only [p,eval_ex,eval_and,eval_entry,eval_mem]
    change (∃ y, Entry m g x y ∧ m y x) ↔ _
    simp only [graph x hx,exists_eq_left']
  intro x hx bad
  obtain ⟨a,_,ha,minimal⟩ :=
    ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)) d trivial
      ⟨_,trivial,(spec _).mpr ⟨hx,bad⟩⟩
  obtain ⟨low,down⟩ := (spec _).mp ha
  have inside := tr low down
  have lower : m (fn (fn a)) (fn a) := preserves_two mem inside low down
  exact minimal _ trivial ((spec _).mpr ⟨inside,lower⟩) down

/-- Restrict the finite preservation laws on a transitive set to any
level belonging to that set. Only inputs in the level matter, so the
underlying function can be retained unchanged. -/
theorem extendPartial (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (α : Ordinal h H)
    (U g : V) (fn : V → V) (inside : m α.level U)
    (tr : ∀ {x y}, m y U → m x y → m x U)
    (graph : ∀ x, m x U → ∀ y, Entry m g x y ↔ fn x = y)
    (respect : Respects m U fn (partialFragment h H)) :
    ∃ P : PartialMap h H α, P.fn = fn := by
  obtain ⟨mem,q⟩ := respects_cons respect
  obtain ⟨rank,q⟩ := respects_cons q
  obtain ⟨lev,q⟩ := respects_cons q
  obtain ⟨empty,q⟩ := respects_cons q
  obtain ⟨app,q⟩ := respects_cons q
  obtain ⟨chart,q⟩ := respects_cons q
  obtain ⟨trimmed,q⟩ := respects_cons q
  obtain ⟨inter,q⟩ := respects_cons q
  obtain ⟨identity,q⟩ := respects_cons q
  obtain ⟨fixes,_⟩ := respects_cons q
  have low (δ : Ordinal h H) (lt : δ < α) := tr inside ((δ.name α).mpr lt)
  have ordinal (δ : Ordinal h H) (lt : δ < α) : H.rank (fn δ.val) = fn δ.val :=
    ((H.rank_def.choose_spec ..).mp (preserves_two rank (low δ lt) (low δ lt)
      ((H.rank_def.choose_spec ..).mpr δ.fixed.symm))).symm
  let act (δ : Ordinal h H) : Ordinal h H := if lt : δ < α then
    ⟨fn δ.val,ordinal δ lt⟩ else δ
  have name (δ : Ordinal h H) (lt : δ < α) : fn δ.val = (act δ).val := by
    simp only [act,dif_pos lt]
  have transfer {n : Nat} {p : HF.Formula n} (r : Preserves m U fn p) :
      Preserves m α.level fn p := fun ρ l => r ρ fun i => tr inside (l i)
  refine ⟨⟨fn,act,name,?_,?_,transfer empty,transfer app,transfer chart,
    transfer trimmed,transfer inter,transfer identity,transfer fixes⟩,rfl⟩
  · intro δ lt
    apply le_of_not_gt
    change ¬ m (act δ).val δ.val
    rw [← name δ lt]
    exact no_decrease h U g fn tr graph mem _ (low δ lt)
  · intro δ lt
    have small : m δ.level U := tr inside (((realization h H).level_mem δ α).mpr lt)
    have eq := (H.level_def.choose_spec ..).mp (preserves_two lev small (low δ lt)
      ((H.level_def.choose_spec ..).mpr rfl))
    exact eq.trans (congrArg H.level (name δ lt))

end WA0Beeper.DoughertyJech.Embeddings
