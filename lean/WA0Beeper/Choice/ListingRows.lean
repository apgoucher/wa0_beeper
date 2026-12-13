import WA0Beeper.Choice.DependentLift

/-!
# Enumerations obtained from a generic relation

A condition r can assign x to index i. If compatible conditions agree
and the conditions assigning each x are dense, the corresponding checked
pairs in the extension form a partial enumeration covering the checked X.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName Theory
open SetArithmetic (Holds rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}

theorem listingRows (Q : Order m) (h : SatisfiesZFWA0 m j) (F : Q.Generic)
    (σ X : V) (D : V → V → V → Prop) {n} (φ : HF.Formula (n+3)) (ξ : Fin n → V)
    (spec : ∀ r i y, Holds m φ (Fin.cases r (Fin.cases i (Fin.cases y ξ))) ↔ D r i y)
    (dense : ∀ y, m y X → Q.Dense (fun r => ∃ i, m i σ ∧ D r i y))
    (agree : ∀ r t u i x y, Q.Valid r → Q.Valid t → Q.Below u r → Q.Below u t →
      m i σ → m x X → m y X → D r i x → D t i y → x = y) :
    ∃ f, Functional (mem h F) f ∧ ∀ x, m x X →
      ∃ d, mem h F d (checkedSet h F σ) ∧ Entry (mem h F) f d (checkedSet h F x) := by
  -- A ground bound for the checked names of all pairs in σ × X.
  obtain ⟨a,tr,hσ,hX,_⟩ := Certificate.hull h σ X X
  obtain ⟨b,_,_,pairs⟩ := Certificate.doublePower h a tr
  obtain ⟨c,hc⟩ := h.collection (n := 0) (formula h 1 0) b Fin.elim0
    (fun w _ => ⟨check h w,(formula_spec h _ _ _).mpr rfl⟩)
  obtain ⟨_,bound⟩ := bounds h Q c
  -- Innermost slots [w,i,y,r,check(w),σ,X,parameters].
  let slots : Fin (n+3) → Fin (n+7) := Fin.cases 3 (Fin.cases 1
    (Fin.cases 2 (fun i => i.succ.succ.succ.succ.succ.succ.succ)))
  let ψ : HF.Formula (n+4) := ex (ex (ex (andF (.mem 1 5) (andF (.mem 2 6)
    (andF (ordered 1 2 0) (andF (formula h 0 4) (rename slots φ)))))))
  let R (r v : V) := ∃ y i w, m i σ ∧ m y X ∧ Ordered m i y w ∧ v = check h w ∧ D r i y
  let η : Fin (n+2) → V := Fin.cases σ (Fin.cases X ξ)
  obtain ⟨f,_,hf⟩ := realize h F bound ψ η R (by
    intro r v
    have eq (w i y) :
        Fin.cases w (Fin.cases i (Fin.cases y (Fin.cases r (Fin.cases v η)))) ∘ slots =
        Fin.cases r (Fin.cases i (Fin.cases y ξ)) :=
      funext (Fin.cases rfl fun a => Fin.cases rfl (fun b => Fin.cases rfl (fun _ => rfl) b) a)
    simp only [ψ,eval_ex,eval_and,eval_mem,eval_ordered,formula_spec,holds_rename,eq,spec]
    rfl)
  let C := (atomic_equations h Q).checkMap h F
  have pair {i y w} (o : Ordered m i y w) :
      Ordered (mem h F) (C.send i) (C.send y) (C.send w) := by
    obtain ⟨s,t,hs,ht,hw⟩ := o
    exact ⟨_,_,C.doubleton trivial hs,C.doubleton trivial ht,C.doubleton trivial hw⟩
  have read {d z} (e : Entry (mem h F) (val h F f) d z) :
      ∃ r i y, F.holds r ∧ m i σ ∧ m y X ∧ D r i y ∧ C.send i = d ∧ C.send y = z := by
    obtain ⟨t,ot,ht⟩ := e
    obtain ⟨r,hr,v,_,⟨y,i,w,hi,hy,o,rfl,k⟩,rfl⟩ := (hf t).mp ht
    exact ⟨r,i,y,hr,hi,hy,k,Omega.ordered_injective (pair o) ot⟩
  refine ⟨val h F f,?_,?_⟩
  · intro d x y ex ey
    obtain ⟨r,i,u,hr,hi,hu,dx,rfl,rfl⟩ := read ex
    obtain ⟨t,k,v,ht,_,hv,dy,eq,rfl⟩ := read ey
    obtain rfl := C.inj trivial trivial eq
    obtain ⟨s,_,sr,st⟩ := F.directed hr ht
    exact congrArg C.send (agree _ _ _ _ _ _ (F.valid hr) (F.valid ht) sr st hi hu hv dx dy)
  · intro y hy
    -- A member of the generic assigns y somewhere, by density.
    let rows : Fin (n+3) → Fin (n+4) := Fin.cases 1 (Fin.cases 0
      (Fin.cases 3 (fun i => i.succ.succ.succ.succ)))
    let θ : HF.Formula (n+3) := ex (andF (.mem 0 2) (rename rows φ))
    obtain ⟨r,hr,i,hi,ans⟩ := F.meet_formula h θ (Fin.cases σ (Fin.cases y ξ)) _ (by
      intro r
      have eq (i) : Fin.cases i (Fin.cases r (Fin.cases σ (Fin.cases y ξ))) ∘ rows =
          Fin.cases r (Fin.cases i (Fin.cases y ξ)) :=
        funext (Fin.cases rfl fun a => Fin.cases rfl (fun b => Fin.cases rfl (fun _ => rfl) b) a)
      simp only [θ,eval_ex,eval_and,eval_mem,holds_rename,eq,spec]
      rfl) (dense y hy)
    obtain ⟨w,o,hw⟩ := pairs i y (tr σ hσ _ hi) (tr X hX _ hy)
    obtain ⟨v,hv,e⟩ := hc w hw
    have eq : v = check h w := (formula_spec h _ _ _).mp e
    exact ⟨C.send i,C.forward trivial hi,C.send w,pair o,
      (hf _).mpr ⟨r,hr,v,hv,⟨y,i,w,hi,hy,o,eq,ans⟩,congrArg _ eq⟩⟩

end WA0Beeper.Choice.SetForcing
