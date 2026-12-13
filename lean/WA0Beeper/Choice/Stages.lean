import WA0Beeper.Choice.CriticalOrdinal
import WA0Beeper.Embeddings.Restriction

/-!
# Finding stages in the ground model

A stage above ρ admits certified maps between ranks with that critical
point and arbitrarily high critical image. The condition is a single
pure formula, so it can be transferred to every critical iterate and
reflected into the gaps between them. Using the same graph test as in
the table proof avoids quantification over syntax codes in the model.
-/

noncomputable section
namespace WA0Beeper.Choice
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open Theory (IsOrdinal ordinalFormula eval_ordinal)
open DoughertyJech.Embeddings

variable {V : Type} {m : V → V → Prop} {j : V → V}

def Stage (H : Hierarchy m) (ρ κ : V) : Prop :=
  IsOrdinal m κ ∧ m ρ κ ∧ (∀ x, m x κ → ∃ y, m x y ∧ m y κ) ∧
    ∀ γ, IsOrdinal m γ → m κ γ →
    ∃ δ g y, IsOrdinal m δ ∧
      Holds m Relations.certificateFormula (three (H.level γ) (H.level δ) g) ∧
      Entry m g κ y ∧ m γ y ∧ ∀ x, m x κ → Entry m g x x

def stageFormula (H : Hierarchy m) : HF.Formula 2 :=
  -- The witness slots are [W, U, y, g, δ, γ, κ, ρ].
  let witness : HF.Formula 8 :=
    andF (ordinalFormula 4) <| andF (rename (two 1 5) H.level_def.choose) <|
    andF (rename (two 0 4) H.level_def.choose) <|
    andF (rename (three 1 0 3) Relations.certificateFormula) <|
    andF (VonNeumannArithmetic.entry 3 6 2) <| andF (.mem 5 2) (.all (.imp (.mem 0 7) (VonNeumannArithmetic.entry 4 0 0)))
  andF (ordinalFormula 0) <| andF (.mem 1 0) <|
    andF (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0) (.mem 0 2))))) <|
    .all (.imp (ordinalFormula 0) (.imp (.mem 1 0) (ex (ex (ex (ex (ex witness)))))))

theorem stage_spec (H : Hierarchy m) (ρ κ : V) :
    Holds m (stageFormula H) (two κ ρ) ↔ Stage H ρ κ := by
  have pair (f : Fin 8 → V) (x y) : f ∘ two x y = two (f x) (f y) :=
    funext (Fin.cases rfl fun _ => rfl)
  have triple (f : Fin 8 → V) (x y z) : f ∘ three x y z = three (f x) (f y) (f z) :=
    funext (Fin.cases rfl fun i => congrFun (pair f y z) i)
  simp only [stageFormula,eval_and,eval_ordinal,eval_mem,eval_all,eval_imp,eval_ex,eval_entry,
    holds_rename,pair,triple,H.level_def.choose_spec]
  constructor
  · rintro ⟨ord,lt,lim,step⟩
    refine ⟨ord,lt,lim,fun γ hγ high => ?_⟩
    obtain ⟨δ,g,y,U,W,hδ,e,d,rest⟩ := step γ hγ high
    change U = H.level γ at e
    change W = H.level δ at d
    subst U W
    exact ⟨δ,g,y,hδ,rest⟩
  · rintro ⟨ord,lt,lim,step⟩
    refine ⟨ord,lt,lim,fun γ hγ high => ?_⟩
    obtain ⟨δ,g,y,hδ,rest⟩ := step γ hγ high
    exact ⟨δ,g,y,H.level γ,H.level δ,hδ,rfl,rfl,rest⟩

namespace Ground
/-- An existential fact with parameters in the fixed part has a
witness there. The formula itself is evaluated in the whole ground. -/
theorem reflect_exists (G : Ground m j) {n} (p : HF.Formula (n+1))
    (η : Fin n → V) (low : ∀ i, m (η i) G.base)
    (e : ∃ a, Holds m p (Fin.cases a η)) :
    ∃ a, m a G.base ∧ Holds m p (Fin.cases a η) := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨k,inside⟩ := G.cover a
  let slots : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
  let q : HF.Formula (n+1) := ex (andF (.mem 0 1) (SetArithmetic.rename slots p))
  have spec (x : V) : Holds m q (Fin.cases x η) ↔ ∃ y, m y x ∧ Holds m p (Fin.cases y η) := by
    simp only [q,eval_ex,eval_and,eval_mem,SetArithmetic.holds_rename]
    apply exists_congr
    intro y
    have eq : Fin.cases y (Fin.cases x η) ∘ slots = Fin.cases y η :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [eq]
    rfl
  have step (x : V) : Holds m q (Fin.cases x η) ↔ Holds m q (Fin.cases (j x) η) := by
    have eq : j ∘ Fin.cases x η = Fin.cases (j x) η :=
      funext (Fin.cases rfl fun i => (G.fixed _).mpr (low i))
    rw [← eq]
    exact G.theory.elementary q _
  have same (t : Nat) : Holds m q (Fin.cases G.base η) ↔
      Holds m q (Fin.cases (j^[t] G.base) η) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (step _)
  exact (spec _).mp ((same k).mpr ((spec _).mpr ⟨a,inside,ha⟩))

/-- A uniform class of ordinals unbounded in the ground is cofinal
among the ordinals of each critical rank. For n = 1 this gives
stages between the critical point and its image. -/
theorem cofinal_stages (G : Ground m j) (stage : HF.Formula 2) {ρ} (low : m ρ G.base)
    {κ : V} (base : ∀ x, IsOrdinal m x → (m x G.base ↔ m x κ))
    (unbounded : ∀ x, IsOrdinal m x →
      ∃ y, IsOrdinal m y ∧ m x y ∧ Holds m stage (two y ρ)) (n : Nat) :
    ∀ x, m x (j^[n] κ) → IsOrdinal m x →
      ∃ y, m y (j^[n] κ) ∧ IsOrdinal m y ∧ m x y ∧ Holds m stage (two y ρ) := by
  let test : HF.Formula 3 := andF (Theory.ordinalFormula 0)
    (andF (.mem 1 0) (SetArithmetic.rename (two 0 2) stage))
  have spec (y x : V) : Holds m test (three y x ρ) ↔
      IsOrdinal m y ∧ m x y ∧ Holds m stage (two y ρ) := by
    simp only [test,eval_and,Theory.eval_ordinal,eval_mem,SetArithmetic.holds_rename]
    have e : three y x ρ ∘ two (0 : Fin 3) 2 = two y ρ := funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl
  let q : HF.Formula 2 := .all (.imp (.mem 0 1) (.imp (Theory.ordinalFormula 0)
    (ex (andF (.mem 0 2) (SetArithmetic.rename (three 0 1 3) test)))))
  have eval (b : V) : Holds m q (two b ρ) ↔ ∀ x, m x b → IsOrdinal m x →
      ∃ y, m y b ∧ Holds m test (three y x ρ) := by
    simp only [q,eval_all,eval_imp,eval_mem,Theory.eval_ordinal,eval_ex,eval_and,
      SetArithmetic.holds_rename]
    apply forall_congr'
    intro x
    apply imp_congr Iff.rfl
    apply imp_congr Iff.rfl
    apply exists_congr
    intro y
    have e : Fin.cases y (three x b ρ) ∘ three (0 : Fin 4) 1 3 = three y x ρ :=
      funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
    exact and_congr Iff.rfl (congrArg (Holds m test) e).to_iff
  have at_rank : Holds m q (two (j^[n] κ) ρ) := by
    induction n with
    | zero =>
      apply (eval _).mpr
      intro x hx ord
      obtain ⟨y,hy,ok⟩ := G.reflect_exists test (two x ρ)
        (Fin.cases ((base x ord).mpr hx) fun _ => low)
        ((exists_congr (fun y => spec y x)).mpr (unbounded x ord))
      exact ⟨y,(base y ((spec y x).mp ok).1).mp hy,ok⟩
    | succ n ih =>
      have eq : j ∘ two (j^[n] κ) ρ = two (j (j^[n] κ)) ρ :=
        funext (Fin.cases rfl fun _ => (G.fixed _).mpr low)
      rw [Function.iterate_succ_apply',← eq]
      exact (G.theory.elementary q _).mp ih
  intro x hx ord
  obtain ⟨y,hy,e⟩ := (eval _).mp at_rank x hx ord
  exact ⟨y,hy,(spec y x).mp e⟩

variable (G : Ground m j) {κ ρ : V}

include G in
theorem stage_image (H : Hierarchy m) (fixed : j ρ = ρ) (s : Stage H ρ κ) :
    Stage H ρ (j κ) := by
  have e : j ∘ two κ ρ = two (j κ) ρ := funext (Fin.cases rfl fun _ => fixed)
  rw [← stage_spec,← e]
  apply (G.theory.elementary ..).mp
  exact (stage_spec ..).mpr s

private theorem initialStage (ord : IsOrdinal m κ) (lt : m ρ κ)
    (move : m κ (j κ)) (fix : ∀ x, m x κ → j x = x)
    (cover : ∀ x, IsOrdinal m x → ∃ n : Nat, m x (j^[n] κ)) :
    Stage (Cumulative.ofModel G.theory) ρ κ := by
  let h := G.theory
  let H := Cumulative.ofModel h
  refine ⟨ord,lt,?_,?_⟩
  · intro x hx
    let p : HF.Formula 2 := ex (andF (.mem 1 0) (.mem 0 2))
    have spec (a b : V) : Holds m p (two a b) ↔ ∃ y, m a y ∧ m y b := by
      simp only [p,eval_ex,eval_and,eval_mem]
      rfl
    have eq : j ∘ two x κ = two x (j κ) := funext (Fin.cases (fix x hx) fun _ => rfl)
    have t := G.theory.elementary p (two x κ)
    rw [eq] at t
    exact (spec _ _).mp (t.mpr ((spec _ _).mpr ⟨κ,hx,move⟩))
  intro γ hγ high
  obtain ⟨n,hn⟩ := cover γ hγ
  have moved : j^[n] κ ≠ κ := fun e =>
    (Theory.omegaOfZF h).asymmetric _ _ high (e ▸ hn)
  obtain ⟨a,ha⟩ := G.iterateMap n ⟨κ,moved⟩
  have tr {x y} (hy : m y (H.level γ)) (hx : m x y) : m x (H.level γ) :=
    (H.level_spec ..).mpr (H.trans (H.lower hx) ((H.level_spec ..).mp hy))
  obtain ⟨g,cert,read⟩ := certGraph h H a (H.level γ) tr
  rw [← a.commute H.level_def] at cert
  have inside : m κ (H.level γ) := by
    have rk : ∀ z, IsOrdinal m z → z = H.rank z :=
      Cumulative.ordinal_rank h (Theory.structuralRecursion h (Cumulative.successorOp h))
    rw [H.level_spec,← rk κ ord,← rk γ hγ]
    exact high
  have target := (a.elem (ordinalFormula 0 : HF.Formula 1) (fun _ => γ)).mp
    ((eval_ordinal ..).mpr hγ)
  refine ⟨a.fn γ,g,a.fn κ,(eval_ordinal ..).mp target,cert,
    (read κ (fun _ => tr inside) _).mpr rfl,by rwa [ha],?_⟩
  intro x hx
  apply (read _ (fun _ => tr (tr inside hx)) _).mpr
  rw [ha]
  exact Function.iterate_fixed (fix _ hx) n


/-- The ordinal indexing the initial stage, its motion, and the supply
of intermediate stages required by the overlap construction. -/
structure StageSystem (G : Ground m j) (ρ κ : V) : Prop where
  initial : Stage (Cumulative.ofModel G.theory) ρ κ
  moves : m κ (j κ)
  base : ∀ x, IsOrdinal m x → (m x G.base ↔ m x κ)
  cofinal : ∀ n : Nat, ∀ x, m x (j^[n] κ) → IsOrdinal m x →
    ∃ y, m y (j^[n] κ) ∧ m x y ∧ Stage (Cumulative.ofModel G.theory) ρ y

/-- Critical iterates pass the test. As they are cofinal, the pure
statement that there is a later stage reflects below each iterate.
Taking n = 1 yields the intermediate stages between κ and j(κ). -/
theorem stages (hρ : IsOrdinal m ρ) (low : m ρ G.base) : ∃ κ, StageSystem G ρ κ := by
  let H := Cumulative.ofModel G.theory
  obtain ⟨κ,ord,move,fix,cover,base⟩ := G.criticalOrdinal
  have start := G.initialStage ord ((base ρ hρ).mp low) move fix cover
  have later (n : Nat) : Stage H ρ (j^[n] κ) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact G.stage_image H ((G.fixed _).mpr low) ih
  have unbounded (x : V) (hx : IsOrdinal m x) :
      ∃ y, IsOrdinal m y ∧ m x y ∧ Holds m (stageFormula H) (two y ρ) := by
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨_,(later i).1,hi,(stage_spec ..).mpr (later i)⟩
  refine ⟨κ,start,move,base,?_⟩
  intro n x hx xo
  obtain ⟨y,hy,_,xy,test⟩ := G.cofinal_stages (stageFormula H) low base unbounded n x hx xo
  exact ⟨y,hy,xy,(stage_spec ..).mp test⟩

end Ground
end WA0Beeper.Choice

