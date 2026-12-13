import WA0Beeper.Choice.GenericZF
import WA0Beeper.Choice.Relativize

/-!
# ZF at an elementary subrank

Let U ≺ W be transitive, subset-closed sets in the generic extension,
with U ∈ W. Every subset of U definable over W with parameters from U
belongs to U. Moreover U itself is an inductive set and a collection
bound in W. Reflecting these two existence statements gives Infinity
and Collection in U, without any regularity assumption.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 CutoffReflection VonNeumannArithmetic
open SetArithmetic (rename two)
open Relativize (Agree both both_spec)

variable {V : Type} {m : V → V → Prop} {U W : V}

structure ReflectedRank (m : V → V → Prop) (U W : V) : Prop where
  member : m U W
  tr : ∀ {x y}, m x U → m y x → m y U
  trW : ∀ {x y}, m x W → m y x → m y W
  sub : ∀ {x y}, m x U → (∀ z, m z y → m z x) → m y U
  subW : ∀ {x y}, m x W → (∀ z, m z y → m z x) → m y W
  agree : ∀ {n} (p : HF.Formula n), Agree m U W p

namespace ReflectedRank
variable {n : Nat} {D : V → Prop} (h : ReflectedRank m U W) (Z : ModelsZF m)

private theorem someIn (p : HF.Formula (n+1)) (ρ : Fin n → V) :
    Eval Eq m D (ex p) ρ ↔ ∃ x, D x ∧ Eval Eq m D p (Fin.cases x ρ) := by
  change (¬∀ x, D x → ¬Eval Eq m D p (Fin.cases x ρ)) ↔ _
  simp

private theorem conj (p q : HF.Formula n) (ρ : Fin n → V) :
    Eval Eq m D (andF p q) ρ ↔ Eval Eq m D p ρ ∧ Eval Eq m D q ρ := by
  change (¬(Eval Eq m D p ρ → ¬Eval Eq m D q ρ)) ↔ _
  tauto

private theorem disj (p q : HF.Formula n) (ρ : Fin n → V) :
    Eval Eq m D (orF p q) ρ ↔ Eval Eq m D p ρ ∨ Eval Eq m D q ρ := by
  change (¬Eval Eq m D p ρ → Eval Eq m D q ρ) ↔ _
  tauto

include h

/-- Witnesses to existential formulas over W can be taken in U. -/
private theorem witness (p : HF.Formula (n+1)) (ρ : Fin n → V) (fits : ∀ i, m (ρ i) U)
    (b : V) (hb : m b W) (e : Eval Eq m (fun t => m t W) p (Fin.cases b ρ)) :
    ∃ a, m a U ∧ Eval Eq m (fun t => m t W) p (Fin.cases a ρ) := by
  have g := h.agree (ex p) ρ fits
  rw [someIn,someIn] at g
  obtain ⟨a,ha,ea⟩ := g.mpr ⟨b,hb,e⟩
  exact ⟨a,ha,(h.agree p _ (Fin.cases ha fits)).mp ea⟩

/-- The set U collects all the required witnesses in W. -/
theorem collection (p : HF.Formula (n+2)) (ρ : Fin n → V) (fits : ∀ i, m (ρ i) U)
    (x : V) (hx : m x U)
    (total : ∀ y, m y x → ∃ z, m z U ∧ Eval Eq m (fun t => m t U) p (Fin.cases z (Fin.cases y ρ))) :
    ∃ b, m b U ∧ ∀ y, m y x → ∃ z, m z b ∧
      Eval Eq m (fun t => m t U) p (Fin.cases z (Fin.cases y ρ)) := by
  -- The inner slots are [z, y, b, x, parameters].
  let s : Fin (n+2) → Fin (n+4) := Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))
  let q : HF.Formula (n+1) := ex (.all (.imp (.mem 0 2)
    (ex (andF (.mem 0 2) (rename s p)))))
  have spec (A : V) : Eval Eq m (fun t => m t A) q (Fin.cases x ρ) ↔
      ∃ b, m b A ∧ ∀ y, m y A → m y x → ∃ z, m z A ∧ m z b ∧
        Eval Eq m (fun t => m t A) p (Fin.cases z (Fin.cases y ρ)) := by
    have eq (z y b : V) : Fin.cases z (Fin.cases y (Fin.cases b (Fin.cases x ρ))) ∘ s =
        Fin.cases z (Fin.cases y ρ) :=
      funext (Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i))
    simp only [q,someIn,Eval,conj,SetArithmetic.eval_rename,eq]
    rfl
  have step := h.agree q (Fin.cases x ρ) (Fin.cases hx fits)
  rw [spec,spec] at step
  have big : ∃ b, m b W ∧ ∀ y, m y W → m y x → ∃ z, m z W ∧ m z b ∧
      Eval Eq m (fun t => m t W) p (Fin.cases z (Fin.cases y ρ)) := by
    refine ⟨U,h.member,fun y _ hy => ?_⟩
    obtain ⟨z,hz,e⟩ := total y hy
    exact ⟨z,h.trW h.member hz,hz,(h.agree p _ (Fin.cases hz (Fin.cases (h.tr hx hy) fits))).mp e⟩
  obtain ⟨b,hb,all⟩ := step.mpr big
  refine ⟨b,hb,fun y hy => ?_⟩
  obtain ⟨z,_,hz,e⟩ := all y (h.tr hx hy) hy
  exact ⟨z,hz,e⟩

include Z

/-- A subset of U defined over W with parameters in U is an element of U.
First reflect existence, then use extensionality to identify the witness. -/
theorem definable (p : HF.Formula (n+1)) (ρ : Fin n → V) (fits : ∀ i, m (ρ i) U)
    (b : V) (sub : ∀ z, m z b → m z U)
    (spec : ∀ z, m z W → (m z b ↔ Eval Eq m (fun t => m t W) p (Fin.cases z ρ))) :
    m b U := by
  let s : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
  let q : HF.Formula (n+1) := .all (both (.mem 0 1) (rename s p))
  have eval (a) : Eval Eq m (fun t => m t W) q (Fin.cases a ρ) ↔
      ∀ z, m z W → (m z a ↔ Eval Eq m (fun t => m t W) p (Fin.cases z ρ)) := by
    have eq (z) : Fin.cases z (Fin.cases a ρ) ∘ s = Fin.cases z ρ :=
      funext (Fin.cases rfl fun _ => rfl)
    simp only [q,Eval,both_spec,SetArithmetic.eval_rename,eq]
    rfl
  obtain ⟨a,ha,ea⟩ := h.witness q ρ fits b (h.subW h.member sub) ((eval b).mpr spec)
  have eq : a = b := by
    apply Z.core .extensionality a trivial b trivial
    intro z _
    have step (hz : m z U) := ((eval a).mp ea z (h.trW h.member hz)).trans
      (spec z (h.trW h.member hz)).symm
    exact ⟨fun hz => (step (h.tr ha hz)).mp hz, fun hz => (step (sub z hz)).mpr hz⟩
  exact eq ▸ ha

/-- The empty set and the successor of each x ∈ U are definable subsets
of U. Thus U itself witnesses the axiom of Infinity in W. -/
private theorem infinity :
    Eval Eq m (fun t => m t U) (PureZFCore.sentence .infinity) Fin.elim0 := by
  apply (h.agree _ Fin.elim0 (fun i => i.elim0)).mpr
  apply (PureZFCore.sentence_spec ..).mpr
  obtain ⟨_,_,⟨z,_,_,hz⟩,_⟩ := Z.core .infinity
  have zi : m z U := by
    refine h.definable Z (.imp (.eq 0 0) .bot) Fin.elim0 (fun i => i.elim0) z
      (fun v hv => (hz v trivial hv).elim) ?_
    exact fun v _ => iff_of_false (hz v trivial) (fun bad => bad rfl)
  refine ⟨U,h.member,⟨z,h.trW h.member zi,zi,fun v _ => hz v trivial⟩,?_⟩
  intro x _ hx
  let p : HF.Formula 2 := orF (.mem 0 1) (.eq 0 1)
  obtain ⟨y,hy⟩ := Z.sep p (fun _ => x) U
  have spec (v) : m v y ↔ m v x ∨ v = x := by
    apply (hy v).trans
    rw [show p = orF (.mem 0 1) (.eq 0 1) from rfl,eval_or]
    exact ⟨And.right,fun e => ⟨e.elim (h.tr hx) (fun eq => eq.symm ▸ hx),e⟩⟩
  have yi := h.definable Z p (fun _ => x) (fun _ => hx) y (fun v hv => ((hy v).mp hv).1)
    (fun v _ => by unfold p; rw [disj]; exact spec v)
  exact ⟨y,h.trW h.member yi,yi,fun v _ => spec v⟩

theorem core (ax : PureZFCore.Axiom) :
    Eval Eq m (fun t => m t U) (PureZFCore.sentence ax) Fin.elim0 := by
  apply (PureZFCore.sentence_spec ..).mpr
  cases ax with
  | extensionality =>
    intro x hx y hy e
    exact Z.core .extensionality x trivial y trivial fun z _ =>
      ⟨fun hz => (e z (h.tr hx hz)).mp hz,fun hz => (e z (h.tr hy hz)).mpr hz⟩
  | foundation =>
    rintro x hx ⟨z,_,hz⟩
    obtain ⟨y,_,hy,min⟩ := Z.core .foundation x trivial ⟨z,trivial,hz⟩
    exact ⟨y,h.tr hx hy,hy,fun t _ => min t trivial⟩
  | infinity => exact (PureZFCore.sentence_spec ..).mp (h.infinity Z)
  | pairing =>
    intro x hx y hy
    obtain ⟨b,_,hb⟩ := Z.core .pairing x trivial y trivial
    refine ⟨b,?_,fun z _ => hb z trivial⟩
    apply h.definable Z (orF (.eq 0 1) (.eq 0 2)) (two x y) (Fin.cases hx fun _ => hy)
    · intro z hz
      rcases (hb z trivial).mp hz with rfl|rfl
      · exact hx
      · exact hy
    · intro z _
      rw [disj]
      exact hb z trivial
  | union =>
    intro x hx
    obtain ⟨b,_,hb⟩ := Z.core .union x trivial
    have spec (A : V) (ha : ∀ v, m v x → m v A) (z) :
        m z b ↔ ∃ v, m v A ∧ m v x ∧ m z v :=
      (hb z trivial).trans ⟨fun ⟨v,_,hv,hz⟩ => ⟨v,ha v hv,hv,hz⟩,
        fun ⟨v,_,hv,hz⟩ => ⟨v,trivial,hv,hz⟩⟩
    refine ⟨b,?_,fun z _ => spec U (fun _ => h.tr hx) z⟩
    apply h.definable Z (n := 1) (ex (andF (.mem 0 2) (.mem 1 0))) (fun _ => x) (fun _ => hx)
    · intro z hz
      obtain ⟨v,_,hv,hz⟩ := (hb z trivial).mp hz
      exact h.tr (h.tr hx hv) hz
    · intro z _
      simp only [someIn,conj]
      exact spec W (fun _ => h.trW (h.trW h.member hx)) z
  | powerSet =>
    intro x hx
    obtain ⟨b,_,hb⟩ := Z.core .powerSet x trivial
    have spec (A : V) (tr : ∀ {z t}, m z A → m t z → m t A) (z) (hz : m z A) :
        m z b ↔ ∀ t, m t A → m t z → m t x :=
      (hb z trivial).trans ⟨fun f t _ => f t trivial, fun f t _ ht => f t (tr hz ht) ht⟩
    refine ⟨b,?_,spec U h.tr⟩
    exact h.definable Z (n := 1) (.all (.imp (.mem 0 1) (.mem 0 2))) (fun _ => x) (fun _ => hx) b
      (fun z hz => h.sub hx (fun t => (hb z trivial).mp hz t trivial)) (spec W h.trW)

end ReflectedRank
end WA0Beeper.Choice.SetForcing
