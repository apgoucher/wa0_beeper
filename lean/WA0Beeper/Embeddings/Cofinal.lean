import WA0Beeper.Embeddings.Basic

/-!
# A minimum among lengths realized arbitrarily high

In an externally ill-founded model, a smaller ordinal at each successive
stage need not be a contradiction. Instead minimize a *uniform bound*
on lengths attained at arbitrarily high stages. Separation and Foundation
give the minimum. Collection bounds all the stages witnessing failure
of smaller bounds, so eventually no smaller length can occur.

Only the relation between stage and length must be definable in the
pure language. The height needed to perform one step can be chosen
externally and may depend on j.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two rename holds_rename)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V} (h : SatisfiesZFWA0 m j)
  (H : Hierarchy m) {n : Nat} (p : HF.Formula (n+2)) (ρ : Fin n → V)
  {P : Ordinal h H → Ordinal h H → Prop}
  (spec : ∀ α β : Ordinal h H, Holds m p (Fin.cases β.val (Fin.cases α.val ρ)) ↔ P α β)

namespace Cofinal

private def marker {k} (q : HF.Formula 2) (i : Fin k) : HF.Formula k :=
  rename (two i i) q

private theorem marker_spec {k} (i : Fin k) (σ : Fin k → V) :
    Holds m (marker H.rank_def.choose i) σ ↔ H.rank (σ i) = σ i := by
  have e : σ ∘ two i i = two (σ i) (σ i) := funext (Fin.cases rfl fun _ => rfl)
  rw [marker,holds_rename,e,H.rank_def.choose_spec,eq_comm]

private def above (P : Ordinal h H → Ordinal h H → Prop) (α γ : Ordinal h H) : Prop :=
  ∃ δ β, α ≤ δ ∧ β ≤ γ ∧ P δ β

/-- Slots 0 and 1 initially hold the lower bound on stage and the upper
bound on length. The two new witnesses are the actual stage and length. -/
private def test (q : HF.Formula 2) (p : HF.Formula (n+2)) : HF.Formula (n+2) :=
  let s : Fin (n+2) → Fin (n+4) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  ex <| ex <| andF (marker q 1) <| andF (orF (.mem 2 1) (.eq 2 1)) <|
    andF (orF (.mem 0 3) (.eq 0 3)) (rename s p)

private theorem member {α : Ordinal h H} {x : V} (hx : m x α.val ∨ x = α.val) :
    H.rank x = x := by
  rcases hx with hx | rfl
  · exact H.ordinal (x := α.val) (by rwa [α.fixed])
  · exact α.fixed

private theorem le_spec (α β : Ordinal h H) :
    (m α.val β.val ∨ α.val = β.val) ↔ α ≤ β :=
  or_congr Iff.rfl ⟨Ordinal.ext,congrArg Ordinal.val⟩

include spec

private theorem test_spec (α γ : Ordinal h H) :
    Holds m (test H.rank_def.choose p) (Fin.cases α.val (Fin.cases γ.val ρ)) ↔
      above h H P α γ := by
  simp only [test,eval_ex,eval_and,marker_spec,eval_or,eval_mem,eval_eq,holds_rename]
  let s : Fin (n+2) → Fin (n+4) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  have eq (x y : V) : (Fin.cases y (Fin.cases x (Fin.cases α.val (Fin.cases γ.val ρ))) :
      Fin (n+4) → V) ∘ s = Fin.cases y (Fin.cases x ρ) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  change (∃ x y, H.rank x = x ∧ (m α.val x ∨ α.val = x) ∧
    (m y γ.val ∨ y = γ.val) ∧ Holds m p ((Fin.cases y (Fin.cases x
      (Fin.cases α.val (Fin.cases γ.val ρ))) : Fin (n+4) → V) ∘ s)) ↔ _
  simp only [eq]
  constructor
  · rintro ⟨x,y,hx,high,low,hp⟩
    let δ : Ordinal h H := ⟨x,hx⟩
    let β : Ordinal h H := ⟨y,member h H low⟩
    exact ⟨δ,β,(le_spec h H ..).mp high,(le_spec h H ..).mp low,(spec δ β).mp hp⟩
  · rintro ⟨δ,β,high,low,hp⟩
    exact ⟨δ.val,β.val,δ.fixed,(le_spec h H ..).mpr high,(le_spec h H ..).mpr low,
      (spec δ β).mpr hp⟩

private def frequent (q : HF.Formula 2) (p : HF.Formula (n+2)) : HF.Formula (n+1) :=
  .all (.imp (marker q 0) (test q p))

private theorem frequent_spec (γ : Ordinal h H) :
    Holds m (frequent H.rank_def.choose p) (Fin.cases γ.val ρ) ↔
      ∀ α, above h H P α γ := by
  simp only [frequent,eval_all,eval_imp,marker_spec]
  constructor
  · exact fun f α => (test_spec h H p ρ spec α γ).mp (f α.val α.fixed)
  · exact fun f x hx => (test_spec h H p ρ spec ⟨x,hx⟩ γ).mpr (f _)

private def failure (q : HF.Formula 2) (p : HF.Formula (n+2)) : HF.Formula (n+2) :=
  andF (marker q 0) (.imp (test q p) .bot)

private theorem failure_spec (x : V) (γ : Ordinal h H) :
    Holds m (failure H.rank_def.choose p) (Fin.cases x (Fin.cases γ.val ρ)) ↔
      ∃ α, x = α.val ∧ ¬ above h H P α γ := by
  rw [failure,eval_and,marker_spec,eval_imp]
  constructor
  · rintro ⟨hx,notest⟩
    exact ⟨⟨x,hx⟩,rfl,fun a => notest ((test_spec h H p ρ spec ⟨x,hx⟩ γ).mpr a)⟩
  · rintro ⟨α,rfl,fail⟩
    exact ⟨α.fixed,fun t => fail ((test_spec h H p ρ spec α γ).mp t)⟩

/-- First minimize the bound, without insisting on exact realization. -/
private theorem least {initial : Ordinal h H} (base : ∀ α, above h H P α initial) :
    ∃ γ, (∀ α, above h H P α γ) ∧ ∀ β, β < γ → ¬ ∀ α, above h H P α β := by
  by_cases smaller : ∃ β, β < initial ∧ ∀ α, above h H P α β
  · obtain ⟨s,hs⟩ := h.separation (frequent H.rank_def.choose p) ρ initial.val
    have mem (β : Ordinal h H) : m β.val s ↔ β < initial ∧ ∀ α, above h H P α β :=
      (hs β.val).trans (and_congr Iff.rfl (frequent_spec h H p ρ spec β))
    obtain ⟨β,lt,b⟩ := smaller
    obtain ⟨x,_,hx,least⟩ := ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation))
      s trivial ⟨_,trivial,(mem β).mpr ⟨lt,b⟩⟩
    let γ : Ordinal h H := ⟨x,member h H (α := initial) (.inl ((hs x).mp hx).1)⟩
    obtain ⟨lg,fr⟩ := (mem γ).mp hx
    exact ⟨γ,fr,fun δ l f => least δ.val trivial ((mem δ).mpr ⟨lt_trans l lg,f⟩) l⟩
  · exact ⟨initial,base,fun β lt b => smaller ⟨β,lt,b⟩⟩

/-- Collect a stage witnessing failure for each smaller bound. One rank
above the collecting set then bounds all those stages. -/
private theorem eventual (γ : Ordinal h H)
    (minimal : ∀ β, β < γ → ¬ ∀ α, above h H P α β) :
    ∃ τ, ∀ α, τ ≤ α → ∀ β, β < γ → ¬ P α β := by
  obtain ⟨s,hs⟩ := h.collection (failure H.rank_def.choose p) γ.val ρ (by
    intro x hx
    let β : Ordinal h H := ⟨x,member h H (α := γ) (.inl hx)⟩
    obtain ⟨δ,bad⟩ := not_forall.mp (minimal β hx)
    exact ⟨δ.val,(failure_spec h H p ρ spec δ.val β).mpr ⟨δ,rfl,bad⟩⟩)
  obtain ⟨τ,high⟩ := Ordinal.above h H s
  refine ⟨τ,?_⟩
  intro α ge β lt hp
  obtain ⟨x,hx,test⟩ := hs β.val lt
  obtain ⟨δ,rfl,bad⟩ := (failure_spec h H p ρ spec x β).mp test
  have low : δ < τ := (δ.name τ).mp
    ((H.level_spec ..).mpr (H.trans (H.lower hx) ((H.level_spec ..).mp high)))
  exact bad ⟨α,β,le_trans low.le ge,le_rfl,hp⟩

end Cofinal

include spec

/-- A bounded family of possible lengths at every high stage has a
least recurrent length. At every sufficiently high stage, no smaller
length occurs. This argument uses no external well-foundedness. -/
theorem cofinal_minimum (start : Ordinal h H)
    (total : ∃ γ, ∀ α, start ≤ α → ∃ β, β ≤ γ ∧ P α β) :
    ∃ γ τ, (∀ α, ∃ α', α ≤ α' ∧ P α' γ) ∧ ∀ α, τ ≤ α → ∀ β, β < γ → ¬ P α β := by
  obtain ⟨initial,base⟩ := total
  obtain ⟨γ,frequent,minimal⟩ := Cofinal.least h H p ρ spec (initial := initial) (by
    intro α
    obtain ⟨β,le,hp⟩ := base (max α start) (le_max_right ..)
    exact ⟨_,β,le_max_left ..,le,hp⟩)
  obtain ⟨τ,low⟩ := Cofinal.eventual h H p ρ spec γ minimal
  refine ⟨γ,τ,?_,low⟩
  intro α
  obtain ⟨α',β,high,le,hp⟩ := frequent (max α τ)
  have eq := le.eq_or_lt.resolve_right fun l => low α' (le_trans (le_max_right ..) high) β l hp
  exact ⟨α',le_trans (le_max_left ..) high,eq ▸ hp⟩

/-- A taller realization cannot always give a shorter length at the
current stage. In particular step may be the original embedding on
ordinals. No definability of step in the pure language is required. -/
theorem no_cofinal_descent (start : Ordinal h H)
    (total : ∃ γ, ∀ α, start ≤ α → ∃ β, β ≤ γ ∧ P α β)
    (down : ∀ α δ β, start ≤ α → α ≤ δ → P δ β → P α β)
    (step : Ordinal h H → Ordinal h H)
    (high : ∀ α, start ≤ α → start ≤ step α)
    (drop : ∀ α β, start ≤ α → P (step α) β → ∃ ξ, ξ < β ∧ P α ξ) : False := by
  obtain ⟨γ,τ,fr,low⟩ := cofinal_minimum h H p ρ spec start total
  let α := max start τ
  have ge : start ≤ α := le_max_left ..
  obtain ⟨δ,le,hp⟩ := fr (step α)
  obtain ⟨ξ,lt,hξ⟩ := drop α γ ge (down _ _ _ (high α ge) le hp)
  exact low α (le_max_right ..) ξ lt hξ

end WA0Beeper.DoughertyJech.Embeddings
