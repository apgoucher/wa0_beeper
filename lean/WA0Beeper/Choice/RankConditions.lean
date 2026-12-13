import WA0Beeper.Choice.ReflectedRank
import WA0Beeper.Choice.Represented

/-!
# Rank laws in a represented forcing

The list of names for a rank is closed under children. Thus its values
are transitive in every later extension. Earlier levels occur as elements
by construction. Ordinary Separation in the ambient generic extension,
applied to the relativized formula, gives Separation in any of these
levels closed under subsets.
-/

namespace WA0Beeper.Choice.SetForcing.Represented
open LaverWA0 HereditaryModel CutoffReflection Extension
open SetArithmetic (Holds)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {S : Type} [Preorder S] {h : SatisfiesZFWA0 m j} {I : Iteration S}
  (B : Represented h I)

/-- Subset closure is needed only along the critical sequence. -/
structure RankConditions : Prop where
  subsets : ∀ {δ} (G : (I.Q δ).Generic) {s}, (∃ i : ℕ, I.j^[i] I.κ = s) → s < δ → ∀ {x y}, (B.world G).rank s x →
    (∀ z, (B.world G).mem z y → (B.world G).mem z x) → (B.world G).rank s y

variable {δ s : S} (G : (I.Q δ).Generic)

theorem transitive (u : s < δ) {x y} (hx : (B.world G).rank s x) (hy : (B.world G).mem y x) :
    (B.world G).rank s y := by
  obtain ⟨t,ht,rfl⟩ := (Listing.value h (B.filter G) (B.names s) x).mp hx
  obtain ⟨_,_,w,hw,e⟩ := (mem_iff_active h (B.filter G) y t).mp hy
  exact (Listing.value h (B.filter G) (B.names s) y).mpr
    ⟨w,(B.early u).down ht hw.choose_spec.1,e⟩

theorem level_mem {t} (u : s < t) : (B.world G).rank t ((B.world G).level s) :=
  (Listing.value h (B.filter G) (B.names t) _).mpr ⟨_,B.level u,rfl⟩

theorem irreflexive (x : (B.world G).V) : ¬(B.world G).mem x x := by
  intro hx
  obtain ⟨a,ha⟩ := pairing h (B.filter G) x x
  have xa := (ha x).mpr (Or.inl rfl)
  obtain ⟨y,hy,min⟩ := foundation h (B.filter G) a ⟨x,xa⟩
  have e : y = x := ((ha y).mp hy).elim id id
  exact min x xa (e.symm ▸ hx)

private theorem relative_separation {P : Order m} (H : P.Generic) (D : Obj h H) {r}
    (p : HF.Formula (r+1)) (ρ : Fin r → Obj h H) (x : Obj h H) :
    ∃ b, ∀ y, mem h H y b ↔ mem h H y x ∧
      Eval Eq (mem h H) (fun v => mem h H v D) p (Fin.cases y ρ) := by
  let slots : Fin (r+1) → Fin (r+2) := Fin.cases 0 (fun i => i.succ.succ)
  obtain ⟨b,hb⟩ := separation h H (Relativize.rel p 1 slots) (Fin.cases D ρ) x
  refine ⟨b,fun y => (hb y).trans (and_congr Iff.rfl ?_)⟩
  have step := Relativize.rel_spec (D := fun _ => True) (mem := mem h H) p 1 slots
    (Fin.cases y (Fin.cases D ρ)) (fun _ _ => trivial)
  have e : Fin.cases y (Fin.cases D ρ) ∘ slots = Fin.cases y ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e] at step
  exact step

theorem reflected (L : B.RankConditions) (e : (B.world G).Reflects I s δ) :
    ReflectedRank (B.world G).mem ((B.world G).level s) ((B.world G).level e.choose) :=
  ⟨B.level_mem G e.choose_spec.1,
    B.transitive G (lt_trans e.choose_spec.1 e.choose_spec.2.1),
    B.transitive G e.choose_spec.2.1,
    L.subsets G ⟨_,e.choose_spec.2.2.1.choose_spec.1⟩ (lt_trans e.choose_spec.1 e.choose_spec.2.1),
    L.subsets G ⟨_,e.choose_spec.2.2.1.choose_spec.2⟩ e.choose_spec.2.1,e.choose_spec.2.2.2⟩

theorem rankLaws (L : B.RankConditions) : RankAxioms B.forcing := by
  intro δ H
  refine {
    level_mem := fun u _ => B.level_mem H u
    irreflexive := fun _ => B.irreflexive H _
    transitive := fun u => B.transitive H u
    subsets := fun u => (B.reflected H L u).sub
    core := fun u => (B.reflected H L u).core (modelsZF h (B.filter H))
    collection := fun u => (B.reflected H L u).collection
    separation := ?_
  }
  · intro s u r p ρ _ x hx
    obtain ⟨b,hb⟩ := relative_separation (h := h) (B.filter H) ((B.world H).level s) p ρ x
    exact ⟨b,(B.reflected H L u).sub hx (fun z hz => ((hb z).mp hz).1),hb⟩

end WA0Beeper.Choice.SetForcing.Represented
