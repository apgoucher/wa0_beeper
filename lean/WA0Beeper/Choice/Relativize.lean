import WA0Beeper.Theory.SetTheory

/-!
# Moving elementary substructures along an embedding

Relativize a pure formula to a set A, then express agreement of A and B
on that formula by quantifying the parameter tuple over A. This transports
elementarity of the inclusion A ⊆ B one formula at a time, without assuming
a satisfaction predicate for nonstandard formula codes.
-/

namespace WA0Beeper.Choice.Relativize
open LaverWA0 CutoffReflection
open HF (Formula)

variable {V : Type} {m n : ℕ} {mem : V → V → Prop} {D E : V → Prop}

def rel {r} : Formula r → {m : ℕ} → Fin m → (Fin r → Fin m) → Formula m
  | .bot, _, _, _ => .bot
  | .eq i j, _, _, vs => .eq (vs i) (vs j)
  | .mem i j, _, _, vs => .mem (vs i) (vs j)
  | .imp p q, _, c, vs => .imp (rel p c vs) (rel q c vs)
  | .all p, _, c, vs => .all (.imp (.mem 0 c.succ)
      (rel p c.succ (Fin.cases 0 (Fin.succ ∘ vs))))

theorem rel_spec (p : Formula n) (c : Fin m) (vs : Fin n → Fin m) (η : Fin m → V)
    (inside : ∀ x, mem x (η c) → D x) :
    Eval Eq mem D (rel p c vs) η ↔ Eval Eq mem (fun x => mem x (η c)) p (η ∘ vs) := by
  induction p generalizing m with
  | bot | eq | mem => rfl
  | imp p q ih jh => exact imp_congr (ih c vs η inside) (jh c vs η inside)
  | all p ih =>
    change (∀ x, D x → mem x (η c) → _) ↔ ∀ x, mem x (η c) → _
    apply forall_congr'
    intro x
    have e : Fin.cases x η ∘ Fin.cases 0 (Fin.succ ∘ vs) = Fin.cases x (η ∘ vs) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have step := ih c.succ (Fin.cases 0 (Fin.succ ∘ vs)) (Fin.cases x η) (by exact inside)
    rw [e] at step
    exact ⟨fun h hx => step.mp (h (inside x hx) hx), fun h _ hx => step.mpr (h hx)⟩

-- Store the parameter tuple first, followed by the original variables.
def old : (n : ℕ) → Fin m → Fin (m+n)
  | 0, c => c
  | n+1, c => (old n c).succ

def slots (m : ℕ) : (n : ℕ) → Fin n → Fin (m+n)
  | 0 => Fin.elim0
  | n+1 => Fin.cases 0 (Fin.succ ∘ slots m n)

def push (η : Fin m → V) : (n : ℕ) → (Fin n → V) → Fin (m+n) → V
  | 0, _ => η
  | n+1, ρ => Fin.cases (ρ 0) (push η n (ρ ∘ Fin.succ))

theorem push_old (η : Fin m → V) (ρ : Fin n → V) (c : Fin m) :
    push η n ρ (old n c) = η c := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (ρ ∘ Fin.succ)

theorem push_slots (η : Fin m → V) (ρ : Fin n → V) :
    push η n ρ ∘ slots m n = ρ := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun (ih (ρ ∘ Fin.succ)) j) i

def guarded (c : Fin m) : (n : ℕ) → Formula (m+n) → Formula m
  | 0, p => p
  | n+1, p => guarded c n (.all (.imp (.mem 0 (old n c).succ) p))

theorem guarded_spec (c : Fin m) (p : Formula (m+n)) (η : Fin m → V)
    (inside : ∀ x, mem x (η c) → D x) :
    Eval Eq mem D (guarded c n p) η ↔
      ∀ ρ : Fin n → V, (∀ i, mem (ρ i) (η c)) → Eval Eq mem D p (push η n ρ) := by
  induction n with
  | zero => exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => i.elim0)⟩
  | succ n ih =>
    rw [guarded, ih]
    simp only [Eval, Fin.cases_zero, Fin.cases_succ, push_old]
    constructor
    · intro h ρ fits
      exact h (ρ ∘ Fin.succ) (fun i => fits i.succ) (ρ 0) (inside _ (fits 0)) (fits 0)
    · intro h ρ fits x _ hx
      exact h (Fin.cases x ρ) (Fin.cases hx fits)

def both (p q : Formula m) : Formula m :=
  .imp (.imp (.imp p q) (.imp (.imp q p) .bot)) .bot

theorem both_spec (p q : Formula m) (η : Fin m → V) :
    Eval Eq mem D (both p q) η ↔ (Eval Eq mem D p η ↔ Eval Eq mem D q η) := by
  simp only [both, Eval]
  tauto

private def agreement (p : Formula n) : Formula 2 :=
  guarded 0 n (both (rel p (old n 0) (slots 2 n)) (rel p (old n 1) (slots 2 n)))

/-- The membership structures on the elements of A and B agree on p for
every tuple of parameters in A. -/
def Agree (mem : V → V → Prop) (A B : V) (p : Formula n) :=
  ∀ ρ : Fin n → V, (∀ i, mem (ρ i) A) →
    (Eval Eq mem (fun x => mem x A) p ρ ↔ Eval Eq mem (fun x => mem x B) p ρ)

private theorem agreement_spec (p : Formula n) (η : Fin 2 → V)
    (inside : ∀ i x, mem x (η i) → D x) :
    Eval Eq mem D (agreement p) η ↔ Agree mem (η 0) (η 1) p := by
  rw [agreement, guarded_spec _ _ _ (inside 0)]
  apply forall_congr'
  intro ρ
  apply imp_congr_right
  intro _
  have b (i : Fin 2) : ∀ x, mem x (push η n ρ (old n i)) → D x := by
    rw [push_old]
    exact inside i
  rw [both_spec, rel_spec _ _ _ _ (b 0), rel_spec _ _ _ _ (b 1), push_slots, push_old, push_old]

variable {j : V → V}
  (elementary : ∀ {r} (p : Formula r) (ρ : Fin r → V), (∀ i, D (ρ i)) →
    (Eval Eq mem D p ρ ↔ Eval Eq mem E p (j ∘ ρ)))
  (transD : ∀ {x y}, D x → mem y x → D y)
  (transE : ∀ {x y}, E x → mem y x → E y)
  (into : ∀ x, D x → E (j x))

include elementary transD transE into

/-- Restrict an elementary map to any set in its domain. -/
theorem restrict {A : V} (ha : D A) (p : Formula n) (ρ : Fin n → V)
    (inside : ∀ i, mem (ρ i) A) :
    Eval Eq mem (fun x => mem x A) p ρ ↔ Eval Eq mem (fun x => mem x (j A)) p (j ∘ ρ) := by
  let η : Fin (n+1) → V := Fin.cases A ρ
  have fits : ∀ i, D (η i) := Fin.cases ha (fun i => transD ha (inside i))
  have step := elementary (rel p 0 Fin.succ) η fits
  rw [rel_spec (mem := mem) (D := D) p 0 Fin.succ η (fun _ => transD ha),
    rel_spec (mem := mem) (D := E) p 0 Fin.succ (j ∘ η) (fun _ => transE (into _ ha))] at step
  exact step

/-- An elementary inclusion between sets transports along an elementary
map, including agreement on tuples outside the pointwise image. -/
theorem shift {A B : V} (ha : D A) (hb : D B) {p : Formula n} (h : Agree mem A B p) :
    Agree mem (j A) (j B) p := by
  let η (i : Fin 2) := if i = 0 then A else B
  have fits (i : Fin 2) : D (η i) := by unfold η; split <;> assumption
  have step := elementary (agreement p) η fits
  rw [agreement_spec (mem := mem) (D := D) p η (fun i _ => transD (fits i)),
    agreement_spec (mem := mem) (D := E) p (j ∘ η) (fun i _ => transE (into _ (fits i)))] at step
  exact step.mp h

end WA0Beeper.Choice.Relativize
