import WA0Beeper.DoughertyJechInternal
import WA0Beeper.Theory.VonNeumannArithmetic

/-!
# Interpreting rank formulas in the pure language of sets

Ordinal variables are represented by their names. Set quantifiers range
over the whole model, and ordinal quantifiers are guarded by the predicate
recognizing ordinal names. Every formula reads only a finite part of the
two assignments. This is what allows us to use pure Separation with
parameters even though the assignments in the source syntax are infinite.
-/

namespace WA0Beeper.DoughertyJech.RankEmbeddings

open LaverWA0 HereditaryModel
open SetArithmetic (Holds rename holds_rename two three)
open VonNeumannArithmetic (ex andF eval_ex eval_and eval_imp eval_all eval_mem)

variable {E O : Type*} {V : Type} [LinearOrder O]

/-- The atomic data needed to interpret the two sorts. The ordinal
domain may be a proper class from the point of view of the model. -/
structure DefinableAtoms (F : RankEmbeddings E O V)
    (m : V → V → Prop) (pair : V → V → V) where
  ordinal : HF.Formula 1
  ordinal_spec : ∀ x, Holds m ordinal (fun _ => x) ↔ ∃ α, x = F.name α
  less_spec : ∀ α β, m (F.name α) (F.name β) ↔ α < β
  low : HF.Formula 2
  low_spec : ∀ x δ, Holds m low (two x (F.name δ)) ↔ F.inLevel δ x
  application : HF.Formula 3
  application_spec : ∀ g x y, Holds m application (three g x y) ↔ F.applies g x y
  pairing : HF.Formula 3
  pairing_spec : ∀ x y z, Holds m pairing (three x y z) ↔ pair x y = z

namespace DefinableAtoms

variable {F : RankEmbeddings E O V} {m : V → V → Prop} {pair : V → V → V}
  (D : F.DefinableAtoms m pair)

private def width : RankFormula → Nat
  | .low i j | .less i j => i+j+1
  | .app i j k | .appOrd i j k | .ordPair i j k => i+j+k+1
  | .appPair i j k l => i+j+k+l+1
  | .conj p q | .imp p q => max (width p) (width q)
  | .allV _ p | .allO _ p | .exV _ p | .exO _ p => width p

private abbrev Slots (n) := Nat → Fin n

private def liftSlots {n} (s : Slots n) : Slots (n+1) := Fin.succ ∘ s

private def bindSlot {n} (s : Slots n) (i : Nat) : Slots (n+1) :=
  Function.update (liftSlots s) i 0

private def compile : RankFormula → {n : Nat} → Slots n → Slots n → HF.Formula n
  | .low i j, _, s, t => rename (two (s i) (t j)) D.low
  | .less i j, _, _, t => .mem (t i) (t j)
  | .app i j k, _, s, _ => rename (three (s i) (s j) (s k)) D.application
  | .appOrd i j k, _, s, t => rename (three (s i) (s j) (t k)) D.application
  | .ordPair i j k, _, s, t => rename (three (s i) (t j) (t k)) D.application
  | .appPair i j k l, _, s, t =>
    ex (andF (rename (three (s j).succ (s k).succ 0) D.pairing)
      (rename (three (s i).succ 0 (t l).succ) D.application))
  | .conj p q, _, s, t => andF (compile p s t) (compile q s t)
  | .imp p q, _, s, t => .imp (compile p s t) (compile q s t)
  | .allV i p, _, s, t => .all (compile p (bindSlot s i) (liftSlots t))
  | .exV i p, _, s, t => ex (compile p (bindSlot s i) (liftSlots t))
  | .allO i p, _, s, t => .all (.imp (rename (fun _ => 0) D.ordinal)
      (compile p (liftSlots s) (bindSlot t i)))
  | .exO i p, _, s, t => ex (andF (rename (fun _ => 0) D.ordinal)
      (compile p (liftSlots s) (bindSlot t i)))

private theorem eval_two {n} (ρ : Fin n → V) (x y : Fin n) :
    ρ ∘ two x y = two (ρ x) (ρ y) :=
  funext (Fin.cases rfl fun _ => rfl)

private theorem eval_three {n} (ρ : Fin n → V) (x y z : Fin n) :
    ρ ∘ three x y z = three (ρ x) (ρ y) (ρ z) :=
  funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)

private theorem extend {n k} {ρ : Fin n → V} {s : Slots n} {v : Nat → V}
    (agree : ∀ x, x < k → ρ (s x) = v x) (a : V) (i : Nat) :
    ∀ x, x < k → Fin.cases a ρ (bindSlot s i x) = Function.update v i a x := by
  intro x hx
  by_cases e : x = i
  · subst x
    rw [bindSlot,Function.update_self,Function.update_self]
    rfl
  · rw [bindSlot,Function.update_of_ne e,Function.update_of_ne e]
    exact agree x hx

private theorem compile_spec (p : RankFormula) {n} (s t : Slots n)
    (ρ : Fin n → V) (v : Nat → V) (o : Nat → O)
    (hs : ∀ i, i < width p → ρ (s i) = v i)
    (ht : ∀ i, i < width p → ρ (t i) = F.name (o i)) :
    Holds m (D.compile p s t) ρ ↔ F.holds pair p v o := by
  induction p generalizing n ρ v o with
  | low i j =>
    simp only [width] at hs ht
    rw [compile,holds_rename,eval_two,hs i (by omega),ht j (by omega)]
    exact D.low_spec ..
  | less i j =>
    simp only [width] at ht
    rw [compile,eval_mem,ht i (by omega), ht j (by omega)]
    exact D.less_spec ..
  | app i j k =>
    simp only [width] at hs
    rw [compile,holds_rename,eval_three,hs i (by omega),hs j (by omega),hs k (by omega)]
    exact D.application_spec ..
  | appOrd i j k =>
    simp only [width] at hs ht
    rw [compile,holds_rename,eval_three,hs i (by omega),hs j (by omega),ht k (by omega)]
    exact D.application_spec ..
  | ordPair i j k =>
    simp only [width] at hs ht
    rw [compile,holds_rename,eval_three,hs i (by omega),ht j (by omega),ht k (by omega)]
    exact D.application_spec ..
  | appPair i j k l =>
    simp only [width] at hs ht
    simp only [compile,eval_ex,eval_and,holds_rename,eval_three,Fin.cases_zero,Fin.cases_succ,
      hs i (by omega),hs j (by omega),hs k (by omega),ht l (by omega),
      D.pairing_spec,D.application_spec,exists_eq_left',holds]
  | conj p q ih jh | imp p q ih jh =>
    simp only [width] at hs ht
    rw [compile,holds]
    first | rw [eval_and] | rw [eval_imp]
    first | apply and_congr | apply imp_congr
    · exact ih _ _ _ _ _ (fun i hi => hs i (by omega)) (fun i hi => ht i (by omega))
    · exact jh _ _ _ _ _ (fun i hi => hs i (by omega)) (fun i hi => ht i (by omega))
  | allV i p ih | exV i p ih =>
    rw [compile,holds]
    first | rw [eval_all]; apply forall_congr' | rw [eval_ex]; apply exists_congr
    intro a
    exact ih _ _ _ _ _ (extend hs a i) ht
  | allO i p ih | exO i p ih =>
    have step (α : O) : Holds m (D.compile p (liftSlots s) (bindSlot t i)) (Fin.cases (F.name α) ρ) ↔
        F.holds pair p v (Function.update o i α) := by
      refine ih (liftSlots s) (bindSlot t i) (Fin.cases (motive := fun _ => V) (F.name α) ρ) v _ (fun x hx => hs x hx) ?_
      intro x hx
      change _ = (F.name ∘ Function.update o i α) x
      rw [Function.comp_update]
      exact extend (v := F.name ∘ o) ht _ _ _ hx
    simp only [compile, holds, eval_all, eval_imp, eval_ex, eval_and, holds_rename]
    have dom (a : V) : Holds m D.ordinal (Fin.cases a ρ ∘ (fun _ => 0)) ↔ ∃ α, a = F.name α :=
      D.ordinal_spec a
    simp only [dom]
    first
    | exact ⟨fun h α => (step α).mp (h _ ⟨α,rfl⟩),
        fun h _ ⟨α,e⟩ => e.symm ▸ (step α).mpr (h α)⟩
    | constructor
      · rintro ⟨_,⟨α,rfl⟩,a⟩
        exact ⟨α,(step α).mp a⟩
      · rintro ⟨α,a⟩
        exact ⟨_,⟨α,rfl⟩,(step α).mpr a⟩

private theorem pack (k : Nat) (v : Nat → V) (o : Nat → O) :
    ∃ n, ∃ s t : Slots n, ∃ ρ : Fin n → V,
      (∀ i, i < k → ρ (s i) = v i) ∧ (∀ i, i < k → ρ (t i) = F.name (o i)) := by
  let env : Fin (k+k) → V := Fin.addCases (motive := fun _ => V)
    (fun i => v i) (fun i => F.name (o i))
  let s (i : Nat) : Fin (k+k+1) := if h : i < k then (Fin.castAdd k (⟨i,h⟩ : Fin k)).succ else 0
  let t (i : Nat) : Fin (k+k+1) := if h : i < k then (Fin.natAdd k (⟨i,h⟩ : Fin k)).succ else 0
  refine ⟨_,s,t,Fin.cases (v 0) env,?_,?_⟩
  · intro i hi
    simp only [s,dif_pos hi,Fin.cases_succ,env,Fin.addCases_left]
  · intro i hi
    simp only [t,dif_pos hi,Fin.cases_succ,env,Fin.addCases_right]

include D

/-- A parameter-free formula in the language of sets. Its four slots
are the restriction graph, chart, input level and bound on labels. -/
def chartFormula : HF.Formula 4 :=
  D.compile RankFormula.chart (fun i => if i = 0 then 0 else 1)
    (fun i => if i = 0 then 2 else 3)

theorem chart_spec (r c : V) (δ β : O) :
    Holds m D.chartFormula (Fin.cases r (three c (F.name δ) (F.name β))) ↔
      F.Chart pair r δ β c := by
  let v : Nat → V := fun i => if i = 0 then r else c
  let o : Nat → O := fun i => if i = 0 then δ else β
  apply (D.compile_spec RankFormula.chart _ _ _ v o ?_ ?_).trans
  · exact RankFormula.chart_spec F pair v o
  · intro i _
    by_cases e : i = 0 <;> simp only [v, e, if_true, if_false] <;> rfl
  · intro i _
    by_cases e : i = 0 <;> simp only [o, e, if_true, if_false] <;> rfl

/-- The variable ordinal is represented by the first slot of a single
pure formula. It also checks that its argument names an ordinal. -/
theorem predicate (p : RankFormula) (v : Nat → V) (o : Nat → O) :
    ∃ n, ∃ q : HF.Formula (n+1), ∃ ρ : Fin n → V, ∀ x,
      Holds m q (Fin.cases x ρ) ↔ ∃ α, x = F.name α ∧ F.holds pair p v (Function.update o 0 α) := by
  obtain ⟨n,s,t,ρ,hs,ht⟩ := pack (F := F) (width p) v o
  let body := D.compile p (liftSlots s) (bindSlot t 0)
  have spec (α : O) : Holds m body (Fin.cases (F.name α) ρ) ↔
      F.holds pair p v (Function.update o 0 α) := by
    apply D.compile_spec
    · exact fun i hi => hs i hi
    · intro i hi
      change _ = (F.name ∘ Function.update o 0 α) i
      rw [Function.comp_update]
      exact extend (v := F.name ∘ o) ht _ _ _ hi
  refine ⟨n,andF (rename (fun _ => 0) D.ordinal) body,ρ,fun x => ?_⟩
  rw [eval_and,holds_rename]
  change (Holds m D.ordinal (fun _ => x) ∧ _) ↔ _
  rw [D.ordinal_spec]
  constructor
  · rintro ⟨⟨α,rfl⟩,h⟩
    exact ⟨α,rfl,(spec α).mp h⟩
  · rintro ⟨α,rfl,h⟩
    exact ⟨⟨α,rfl⟩,(spec α).mpr h⟩

/-- Vary the first object and first ordinal simultaneously. This lets
Collection take images of an internal set of restriction graphs. -/
theorem binaryPredicate (p : RankFormula) (v : Nat → V) (o : Nat → O) :
    ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ x y,
      Holds m q (Fin.cases y (Fin.cases x ρ)) ↔
        ∃ α, y = F.name α ∧ F.holds pair p (Function.update v 0 x) (Function.update o 0 α) := by
  obtain ⟨n,s,t,ρ,hs,ht⟩ := pack (F := F) (width p) v o
  let body := D.compile p (liftSlots (bindSlot s 0)) (bindSlot (liftSlots t) 0)
  have spec (x : V) (α : O) : Holds m body (Fin.cases (F.name α) (Fin.cases x ρ)) ↔
      F.holds pair p (Function.update v 0 x) (Function.update o 0 α) := by
    apply D.compile_spec
    · intro i hi
      exact extend (v := v) hs x 0 i hi
    · intro i hi
      change _ = (F.name ∘ Function.update o 0 α) i
      rw [Function.comp_update]
      exact extend (v := F.name ∘ o) (s := liftSlots t) (ρ := Fin.cases (motive := fun _ => V) x ρ)
        (fun j hj => ht j hj) _ 0 i hi
  refine ⟨n,andF (rename (fun _ => 0) D.ordinal) body,ρ,fun x y => ?_⟩
  rw [eval_and,holds_rename]
  change (Holds m D.ordinal (fun _ => y) ∧ _) ↔ _
  rw [D.ordinal_spec]
  constructor
  · rintro ⟨⟨α,rfl⟩,h⟩
    exact ⟨α,rfl,(spec x α).mp h⟩
  · rintro ⟨α,rfl,h⟩
    exact ⟨⟨α,rfl⟩,(spec x α).mpr h⟩

/-- If α is any witness, it is enough to search among the members of
its name. Only this set is used in Separation and Foundation. -/
theorem hasMinima {j : V → V} (h : SatisfiesZFWA0 m j) : F.HasMinima pair := by
  rintro p v o ⟨α,hα⟩
  let P := fun β => F.holds pair p v (Function.update o 0 β)
  by_cases next : ∃ β, β < α ∧ P β
  · obtain ⟨n,q,ρ,spec⟩ := D.predicate p v o
    obtain ⟨b,hb⟩ := h.separation q ρ (F.name α)
    have mem (x : V) : m x b ↔ m x (F.name α) ∧ ∃ β, x = F.name β ∧ P β :=
      (hb x).trans (and_congr Iff.rfl (spec x))
    obtain ⟨β,hβ,pβ⟩ := next
    have ne : m (F.name β) b := (mem _).mpr ⟨(D.less_spec ..).mpr hβ,β,rfl,pβ⟩
    have foundation := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .foundation)
    obtain ⟨x,_,hx,least⟩ := foundation b trivial ⟨_,trivial,ne⟩
    obtain ⟨low,γ,rfl,pγ⟩ := (mem x).mp hx
    refine ⟨γ,pγ,fun δ pδ lt => ?_⟩
    have da := lt_trans lt ((D.less_spec ..).mp low)
    exact least _ trivial ((mem _).mpr ⟨(D.less_spec ..).mpr da,δ,rfl,pδ⟩) ((D.less_spec ..).mpr lt)
  · exact ⟨α,hα,fun β pβ lt => next ⟨β,lt,pβ⟩⟩

/-- Pure elementarity implies the two-sorted elementarity used in the
chart transfer argument. -/
theorem elementaryAt (a : E) (elem : ∀ {n} (φ : HF.Formula n) (ρ : Fin n → V),
    Holds m φ ρ → Holds m φ (F.map a ∘ ρ)) :
    ∀ p v o, F.holds pair p v o → F.holds pair p (F.map a ∘ v) (F.act a ∘ o) := by
  intro p v o h
  obtain ⟨n,s,t,ρ,hs,ht⟩ := pack (F := F) (width p) v o
  have e := elem _ _ ((D.compile_spec p s t ρ v o hs ht).mpr h)
  refine (D.compile_spec p s t (F.map a ∘ ρ) _ _ ?_ ?_).mp e
  · exact fun i hi => congrArg (F.map a) (hs i hi)
  · intro i hi
    exact (congrArg (F.map a) (ht i hi)).trans (F.ordinal a _)

theorem elementary (elem : ∀ a, ∀ {n} (φ : HF.Formula n) (ρ : Fin n → V),
    Holds m φ ρ → Holds m φ (F.map a ∘ ρ)) : F.Elementary pair :=
  fun a => D.elementaryAt a (elem a)

end DefinableAtoms
end WA0Beeper.DoughertyJech.RankEmbeddings
