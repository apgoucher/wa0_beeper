import WA0Beeper.Choice.LiftGraph

/-!
# Bounded Separation for a partial lift

The lift has an internal graph on a set D and acts as the identity off D.
Translate a term into a pure formula for its value, and eliminate each
occurrence of the lift from a bounded formula. This only uses ordinary
Separation in the ambient extension.
-/

namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic Restriction
open SetArithmetic (Holds)

namespace GraphFormula
variable {V : Type} {m : V → V → Prop} {f : V → V} {D g : V}
  (graph : ∀ x y, Entry m g x y ↔ m x D ∧ y = f x)
  (outside : ∀ x, ¬m x D → f x = x)

private def cons {n} (x : V) (ρ : Fin n → V) : Fin (n+1) → V := Fin.cases x ρ

private def app {n} (d G x y : Fin n) : HF.Formula n :=
  orF (entry G x y) (andF (.imp (.mem x d) .bot) (.eq y x))

include graph outside in
private theorem app_spec {n} (d G x y : Fin n) (ρ : Fin n → V) (hd : ρ d = D) (hg : ρ G = g) :
    Holds m (app d G x y) ρ ↔ ρ y = f (ρ x) := by
  rw [app,eval_or,eval_entry,eval_and,eval_imp,eval_mem,eval_eq,hd,hg,graph]
  constructor
  · rintro (⟨_,e⟩|⟨no,e⟩)
    · exact e
    · exact e.trans (outside _ no).symm
  · intro e
    by_cases a : m (ρ x) D
    · exact Or.inl ⟨a,e⟩
    · exact Or.inr ⟨a,e.trans (outside _ a)⟩

private def slot : Term → Nat
  | .var k => k
  | .appJ t => slot t

private def term : Term → {n : Nat} → (Nat → Fin n) → Fin n → Fin n → Fin n → HF.Formula n
  | .var k, _, σ, _, _, y => .eq y (σ k)
  | .appJ t, _, σ, d, G, y =>
    ex (andF (term t (Fin.succ ∘ σ) d.succ G.succ 0) (app d.succ G.succ 0 y.succ))

include graph outside in
private theorem term_spec (t : Term) {n} (σ : Nat → Fin n) (d G y : Fin n) (ρ : Fin n → V)
    (hd : ρ d = D) (hg : ρ G = g) (env : Nat → V) (fits : ρ (σ (slot t)) = env (slot t)) :
    Holds m (term t σ d G y) ρ ↔ ρ y = t.eval f env := by
  induction t generalizing n with
  | var k =>
    change ρ (σ k) = env k at fits
    exact (eval_eq _ _ _ _).trans (by rw [fits]; rfl)
  | appJ t ih =>
    rw [term,eval_ex]
    have step (x : V) := ih (Fin.succ ∘ σ) d.succ G.succ 0 (cons x ρ) hd hg fits
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨a,b⟩ := (eval_and _ _ _ _).mp hx
      have e : x = t.eval f env := (step x).mp a
      have k : ρ y = f x := (app_spec graph outside d.succ G.succ 0 y.succ (cons x ρ) hd hg).mp b
      exact k.trans (congrArg f e)
    · intro e
      exact ⟨t.eval f env,(eval_and _ _ _ _).mpr ⟨(step _).mpr rfl,
        (app_spec graph outside d.succ G.succ 0 y.succ (cons (t.eval f env) ρ) hd hg).mpr e⟩⟩

private def bound : Bounded → Nat
  | .eq x y | .mem x y => max (slot x) (slot y)
  | .neg p => bound p
  | .conj p q | .disj p q => max (bound p) (bound q)
  | .exMem _ t p | .allMem _ t p => max (slot t) (bound p)

private def atom {n} (x y : Term) (σ : Nat → Fin n) (d G : Fin n)
    (φ : HF.Formula (n+2)) : HF.Formula n :=
  ex (andF (term x (Fin.succ ∘ σ) d.succ G.succ 0)
    (ex (andF (term y (Fin.succ ∘ Fin.succ ∘ σ) d.succ.succ G.succ.succ 0) φ)))

private def body : Bounded → {n : Nat} → (Nat → Fin n) → Fin n → Fin n → HF.Formula n
  | .eq x y, _, σ, d, G => atom x y σ d G (.eq 1 0)
  | .mem x y, _, σ, d, G => atom x y σ d G (.mem 1 0)
  | .neg p, _, σ, d, G => .imp (body p σ d G) .bot
  | .conj p q, _, σ, d, G => andF (body p σ d G) (body q σ d G)
  | .disj p q, _, σ, d, G => orF (body p σ d G) (body q σ d G)
  | .exMem k t p, _, σ, d, G =>
    ex (andF (term t (Fin.succ ∘ σ) d.succ G.succ 0)
      (ex (andF (.mem 0 1) (body p (assign (Fin.succ ∘ Fin.succ ∘ σ) k 0) d.succ.succ G.succ.succ))))
  | .allMem k t p, _, σ, d, G =>
    ex (andF (term t (Fin.succ ∘ σ) d.succ G.succ 0)
      (.all (.imp (.mem 0 1) (body p (assign (Fin.succ ∘ Fin.succ ∘ σ) k 0) d.succ.succ G.succ.succ))))

include graph outside

private theorem let_term {n} (t : Term) (σ : Nat → Fin n) (d G : Fin n)
    (ρ : Fin n → V) (hd : ρ d = D) (hg : ρ G = g) (env : Nat → V)
    (fits : ρ (σ (slot t)) = env (slot t)) (φ : HF.Formula (n+1)) :
    Holds m (ex (andF (term t (Fin.succ ∘ σ) d.succ G.succ 0) φ)) ρ ↔
      Holds m φ (Fin.cases (t.eval f env) ρ) := by
  rw [eval_ex]
  have step (x : V) := term_spec graph outside t (Fin.succ ∘ σ) d.succ G.succ 0
    (cons x ρ) hd hg env fits
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,b⟩ := (eval_and _ _ _ _).mp hx
    have e : x = t.eval f env := (step x).mp a
    rwa [← e]
  · exact fun e => ⟨_,(eval_and _ _ _ _).mpr ⟨(step _).mpr rfl,e⟩⟩

private theorem atom_spec {n} (x y : Term) (σ : Nat → Fin n) (d G : Fin n)
    (ρ : Fin n → V) (hd : ρ d = D) (hg : ρ G = g) (env : Nat → V)
    (fits : ∀ i, i ≤ max (slot x) (slot y) → ρ (σ i) = env i) (φ : HF.Formula (n+2)) :
    Holds m (atom x y σ d G φ) ρ ↔
      Holds m φ (cons (y.eval f env) (cons (x.eval f env) ρ)) := by
  apply (let_term graph outside x σ d G ρ hd hg env (fits _ (Nat.le_max_left _ _)) _).trans
  exact let_term graph outside y (Fin.succ ∘ σ) d.succ G.succ (cons (x.eval f env) ρ)
    hd hg env (fits _ (Nat.le_max_right _ _)) φ

private theorem body_spec (p : Bounded) {n} (σ : Nat → Fin n) (d G : Fin n)
    (ρ : Fin n → V) (hd : ρ d = D) (hg : ρ G = g) (env : Nat → V)
    (fits : ∀ i, i ≤ bound p → ρ (σ i) = env i) :
    Holds m (body p σ d G) ρ ↔ p.Holds m f env := by
  induction p generalizing n env with
  | eq x y => exact atom_spec graph outside x y σ d G ρ hd hg env fits (.eq 1 0)
  | mem x y => exact atom_spec graph outside x y σ d G ρ hd hg env fits (.mem 1 0)
  | neg p ih => exact not_congr (ih σ d G ρ hd hg env fits)
  | conj p q ih jh =>
    rw [body,eval_and]
    exact and_congr (ih σ d G ρ hd hg env (fun _ hi => fits _ (le_trans hi (Nat.le_max_left _ _))))
      (jh σ d G ρ hd hg env (fun _ hi => fits _ (le_trans hi (Nat.le_max_right _ _))))
  | disj p q ih jh =>
    rw [body,eval_or]
    exact or_congr (ih σ d G ρ hd hg env (fun _ hi => fits _ (le_trans hi (Nat.le_max_left _ _))))
      (jh σ d G ρ hd hg env (fun _ hi => fits _ (le_trans hi (Nat.le_max_right _ _))))
  | exMem k t p ih | allMem k t p ih =>
    have fit (v : V) (i : Nat) (hi : i ≤ bound p) :
        cons v (cons (t.eval f env) ρ) (assign (Fin.succ ∘ Fin.succ ∘ σ) k 0 i) =
        assign env k v i := by
      unfold assign
      split
      · rfl
      · exact fits i (le_trans hi (Nat.le_max_right _ _))
    have step (v : V) := ih (assign (Fin.succ ∘ Fin.succ ∘ σ) k 0)
      d.succ.succ G.succ.succ (cons v (cons (t.eval f env) ρ)) hd hg (assign env k v) (fit v)
    rw [body,let_term graph outside t σ d G ρ hd hg env (fits _ (Nat.le_max_left _ _))]
    first
    | rw [eval_ex]
      apply exists_congr
      intro v
      rw [eval_and]
      exact and_congr Iff.rfl (step v)
    | rw [eval_all]
      apply forall_congr'
      intro v
      exact imp_congr Iff.rfl (step v)

theorem separation (sep : ∀ {n} (φ : HF.Formula (n+1)) (ρ : Fin n → V) (a : V),
      ∃ b, ∀ x, m x b ↔ m x a ∧ Holds m φ (Fin.cases x ρ)) :
    BoundedSeparation m f := by
  intro p env a
  let ρ := cons D (cons g (fun i : Fin (bound p + 1) => env i.val))
  let σ (i : Nat) : Fin (bound p + 4) :=
    if i = 0 then 0 else if hi : i ≤ bound p then (⟨i,Nat.lt_succ_of_le hi⟩ :
      Fin (bound p + 1)).succ.succ.succ else 0
  obtain ⟨b,hb⟩ := sep (body p σ 1 2) ρ a
  refine ⟨b,fun x => (hb x).trans (and_congr Iff.rfl ?_)⟩
  apply body_spec graph outside p σ 1 2 (cons x ρ) rfl rfl
  intro i hi
  by_cases e : i = 0
  · subst i
    rfl
  · simp only [σ,assign,if_neg e,dif_pos hi]
    rfl

end GraphFormula

variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}
  (h : SatisfiesZFWA0 m j) (G : P.Generic)

/-- No choice of representatives in the extension is needed. -/
theorem bounded_of_names (S : V) (D : Obj h G) (f : Obj h G → Obj h G)
    (cover : ∀ x, mem h G x D → ∃ τ, m τ S ∧ val h G τ = x)
    (outside : ∀ x, ¬mem h G x D → f x = x)
    (action : ∀ τ, m τ S → f (val h G τ) = val h G (j τ)) :
    BoundedSeparation (mem h G) f := by
  obtain ⟨_,graph,_⟩ := graph_of_names h G S D f cover (fun τ e _ => action τ e)
  exact GraphFormula.separation graph outside (separation h G)

end WA0Beeper.Choice.SetForcing.Extension
