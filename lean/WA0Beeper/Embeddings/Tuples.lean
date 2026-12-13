import WA0Beeper.Embeddings.Basic

/-!
# Elementarity on a set of tuples

For a fixed pure formula φ, the assertion that a graph g preserves φ
on its domain is itself first order. We quantify each pair of coordinates
of the input and output tuples together.
-/

namespace WA0Beeper.DoughertyJech.Embeddings.Map

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename)
open WA0Beeper.Choice (Hierarchy)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {h : SatisfiesZFWA0 m j} {H : Hierarchy m}

private def TupleFormula (m : V → V → Prop) {n}
    (P : V → (Fin n → V) → (Fin n → V) → Prop) :=
  ∀ k (g : Fin k) (s t : Fin n → Fin k), ∃ q : HF.Formula k, ∀ ρ,
    Holds m q ρ ↔ P (ρ g) (ρ ∘ s) (ρ ∘ t)

private theorem bind {n} {P : V → (Fin (n+1) → V) → (Fin (n+1) → V) → Prop}
    (p : TupleFormula m P) :
    TupleFormula m (fun g (u v : Fin n → V) => ∀ x y, Entry m g x y →
      P g (Fin.cases x u) (Fin.cases y v)) := by
  intro k g s t
  let s' : Fin (n+1) → Fin (k+2) := Fin.cases 1 (fun i => (s i).succ.succ)
  let t' : Fin (n+1) → Fin (k+2) := Fin.cases 0 (fun i => (t i).succ.succ)
  obtain ⟨q,hq⟩ := p _ g.succ.succ s' t'
  refine ⟨.all (.all (.imp (VonNeumannArithmetic.entry g.succ.succ 1 0) q)),fun ρ => ?_⟩
  simp only [eval_all,eval_imp,eval_entry,hq]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  let η : Fin (k+2) → V := Fin.cases y (Fin.cases x ρ)
  have hs : η ∘ s' = Fin.cases x (ρ ∘ s) := funext (Fin.cases rfl fun _ => rfl)
  have ht : η ∘ t' = Fin.cases y (ρ ∘ t) := funext (Fin.cases rfl fun _ => rfl)
  rw [hs,ht]
  rfl

private theorem quantify {n} {P : V → (Fin n → V) → (Fin n → V) → Prop}
    (p : TupleFormula m P) :
    ∃ q : HF.Formula 1, ∀ g, Holds m q (fun _ => g) ↔
      ∀ (ρ η : Fin n → V), (∀ i, Entry m g (ρ i) (η i)) → P g ρ η := by
  induction n with
  | zero =>
    obtain ⟨q,hq⟩ := p _ (0 : Fin 1) Fin.elim0 Fin.elim0
    refine ⟨q,fun g => (hq _).trans ?_⟩
    constructor
    · intro base ρ η _
      exact (Subsingleton.elim _ ρ : (fun _ => g) ∘ (Fin.elim0 : Fin 0 → Fin 1) = ρ) ▸
        (Subsingleton.elim _ η : (fun _ => g) ∘ (Fin.elim0 : Fin 0 → Fin 1) = η) ▸ base
    · exact fun f => f _ _ (fun i => i.elim0)
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (bind p)
    refine ⟨q,fun g => (hq g).trans ?_⟩
    constructor
    · intro f ρ η entries
      have r := f (ρ ∘ Fin.succ) (η ∘ Fin.succ) (fun i => entries i.succ)
        (ρ 0) (η 0) (entries 0)
      have eq (v : Fin (n+1) → V) : Fin.cases (v 0) (v ∘ Fin.succ) = v :=
        funext (Fin.cases rfl fun _ => rfl)
      rwa [eq,eq] at r
    · intro f ρ η entries x y e
      exact f _ _ (Fin.cases e entries)

/-- Transfer preservation of φ from g to its image, including at
arguments of the image graph outside the range of the embedding. -/
theorem transfer_entries (a : Map h H) (g : V) {n} (φ : HF.Formula n)
    (e : ∀ (ρ η : Fin n → V), (∀ i, Entry m g (ρ i) (η i)) → (Holds m φ ρ ↔ Holds m φ η)) :
    ∀ (ρ η : Fin n → V), (∀ i, Entry m (a.fn g) (ρ i) (η i)) → (Holds m φ ρ ↔ Holds m φ η) := by
  have defn : TupleFormula m (fun _ ρ η => Holds m φ ρ ↔ Holds m φ η) := by
    intro k _ s t
    let u := rename s φ
    let v := rename t φ
    refine ⟨andF (.imp u v) (.imp v u),fun ρ => ?_⟩
    simp only [eval_and,eval_imp,u,v,holds_rename]
    exact ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.mp,t.mpr⟩⟩
  obtain ⟨q,hq⟩ := quantify defn
  exact (hq (a.fn g)).mp ((a.elem q (fun _ => g)).mp ((hq g).mpr e))

end WA0Beeper.DoughertyJech.Embeddings.Map
