import WA0Beeper.Theory.NumberCalibration

/-!
# Transport of the internal natural numbers

Only a small transitive part of the ground model has to be checked into
the first rank of the extension. It suffices to include ω and graphs for
addition and multiplication by each fixed argument. In particular, the
ground model need not be an element of the new rank, and its natural
numbers need not be standard.
-/

namespace WA0Beeper.Choice
open YesMetaZFC.Logic FirstOrder
open LaverWA0 VonNeumannArithmetic NumberCalibration
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

variable {A B : Type} {m : A → A → Prop} {r : B → B → Prop}

/-- An injective check-name map on a transitive part of the ground model,
with no new members in checked sets. Outside that part its values are unused. -/
structure Check (m : A → A → Prop) (r : B → B → Prop) where
  small : A → Prop
  down : ∀ {x y}, small x → m y x → small y
  send : A → B
  inj : ∀ {x y}, small x → small y → send x = send y → x = y
  members : ∀ {x}, small x → ∀ b, r b (send x) ↔ ∃ a, m a x ∧ send a = b

namespace Check
variable (C : Check m r)

theorem forward {x y} (hy : C.small y) (h : m x y) : r (C.send x) (C.send y) :=
  (C.members hy _).mpr ⟨x,h,rfl⟩

theorem reflect {x y} (hx : C.small x) (hy : C.small y) (h : r (C.send x) (C.send y)) :
    m x y := by
  obtain ⟨z,hz,h⟩ := (C.members hy _).mp h
  exact C.inj (C.down hy hz) hx h ▸ hz

theorem empty {x} (hx : C.small x) (h : Empty m x) : Empty r (C.send x) := by
  intro b hb
  obtain ⟨a,ha,_⟩ := (C.members hx b).mp hb
  exact h a ha

theorem succ {x y} (hx : C.small x) (hy : C.small y) (h : Succ m x y) :
    Succ r (C.send x) (C.send y) := by
  intro b
  rw [C.members hy, C.members hx]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases (h _).mp ha with old | rfl
    · exact Or.inl ⟨_,old,rfl⟩
    · exact Or.inr rfl
  · rintro (⟨a,ha,rfl⟩|rfl)
    · exact ⟨_,(h _).mpr (Or.inl ha),rfl⟩
    · exact ⟨_,(h _).mpr (Or.inr rfl),rfl⟩

theorem doubleton {x y p} (hp : C.small p) (h : Doubleton m x y p) :
    Doubleton r (C.send x) (C.send y) (C.send p) := by
  intro b
  rw [C.members hp]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ((h a).mp ha).imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨_,(h _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨_,(h _).mpr (Or.inr rfl),rfl⟩

theorem reflect_doubleton {x y p} (hx : C.small x) (hy : C.small y) (hp : C.small p)
    (h : Doubleton r (C.send x) (C.send y) (C.send p)) : Doubleton m x y p := by
  intro a
  constructor
  · intro ha
    exact ((h _).mp (C.forward hp ha)).imp (C.inj (C.down hp ha) hx) (C.inj (C.down hp ha) hy)
  · rintro (rfl|rfl)
    · exact C.reflect hx hp ((h _).mpr (Or.inl rfl))
    · exact C.reflect hy hp ((h _).mpr (Or.inr rfl))

theorem entry_map {g x y} (hg : C.small g) (h : Entry m g x y) :
    Entry r (C.send g) (C.send x) (C.send y) := by
  obtain ⟨p,⟨s,t,hs,ht,hp⟩,hpg⟩ := h
  have sm := C.down hg hpg
  exact ⟨_,⟨_,_,C.doubleton (C.down sm ((hp s).mpr (.inl rfl))) hs,
    C.doubleton (C.down sm ((hp t).mpr (.inr rfl))) ht,C.doubleton sm hp⟩,C.forward hg hpg⟩

theorem entry_back {g x y} (hg : C.small g) (h : Entry r (C.send g) x y) :
    ∃ a b, C.small a ∧ C.small b ∧ x = C.send a ∧ y = C.send b ∧ Entry m g a b := by
  obtain ⟨p,⟨s,t,hs,ht,hp⟩,hpg⟩ := h
  obtain ⟨P,hP,rfl⟩ := (C.members hg _).mp hpg
  have sp := C.down hg hP
  obtain ⟨S,hS,rfl⟩ := (C.members sp _).mp ((hp s).mpr (.inl rfl))
  obtain ⟨T,hT,rfl⟩ := (C.members sp _).mp ((hp t).mpr (.inr rfl))
  have ss := C.down sp hS
  have st := C.down sp hT
  obtain ⟨a,ha,rfl⟩ := (C.members ss _).mp ((hs x).mpr (.inl rfl))
  obtain ⟨b,hb,rfl⟩ := (C.members st _).mp ((ht y).mpr (.inr rfl))
  have sa := C.down ss ha
  have sb := C.down st hb
  exact ⟨_,_,sa,sb,rfl,rfl,_,⟨_,_,C.reflect_doubleton sa sa ss hs,
    C.reflect_doubleton sa sb st ht,C.reflect_doubleton ss st sp hp⟩,hP⟩

theorem functional {g} (hg : C.small g) (h : Functional m g) : Functional r (C.send g) := by
  intro x y z hy hz
  obtain ⟨a,b,ha,_,rfl,rfl,e⟩ := C.entry_back hg hy
  obtain ⟨d,c,hd,_,eq,rfl,f⟩ := C.entry_back hg hz
  cases C.inj ha hd eq
  exact congrArg C.send (h _ _ _ e f)

end Check

/-- Just the axioms of the target needed by the argument about ω. -/
structure BasicSets (r : B → B → Prop) : Prop where
  core : ∀ a, PureZFCore.Law Eq r (fun _ => True) a
  sep : ∀ {n} (p : HF.Formula (n+1)) (ρ : Fin n → B) (a : B),
    ∃ b, ∀ x, r x b ↔ r x a ∧ SetArithmetic.Holds r p (Fin.cases x ρ)

namespace BasicSets
variable (H : BasicSets r)
include H

theorem disagree (a g h : B) :
    ∃ b, ∀ x, r x b ↔ r x a ∧ ¬∃ y, Entry r g x y ∧ Entry r h x y := by
  -- ∀ y, g(x) = y → h(x) = y → ⊥
  let p : HF.Formula 3 := .all (.imp (entry 2 1 0) (.imp (entry 3 1 0) .bot))
  obtain ⟨b,hb⟩ := H.sep p (SetArithmetic.two g h) a
  refine ⟨b,fun x => (hb x).trans (and_congr Iff.rfl ?_)⟩
  let ρ : B → Fin 4 → B := fun y => Fin.cases y (Fin.cases x (SetArithmetic.two g h))
  constructor
  · rintro k ⟨y,hy,he⟩
    exact k y trivial ((eval_entry r 2 1 0 (ρ y)).mpr hy) ((eval_entry r 3 1 0 (ρ y)).mpr he)
  · intro k y _ hy he
    exact k ⟨y,(eval_entry r 2 1 0 (ρ y)).mp hy,(eval_entry r 3 1 0 (ρ y)).mp he⟩

end BasicSets

variable {I : Structure sig}
abbrev zero (I : Structure sig) := I.funcInterp .zero .nil
abbrev succ (I : Structure sig) (x : I.Carrier N) := I.funcInterp .succ (.cons x .nil)
abbrev plus (I : Structure sig) (x y : I.Carrier N) := I.funcInterp .add (.cons x (.cons y .nil))
abbrev times (I : Structure sig) (x y : I.Carrier N) := I.funcInterp .mul (.cons x (.cons y .nil))

/-- Ground-model arithmetic data. The recursion laws and existence of the
two families of operation graphs are ordinary internal ZF facts. -/
structure Numbers (m : A → A → Prop) (I : Structure sig) extends Frame m I where
  az : ∀ i, plus I i (zero I) = i
  asuc : ∀ i k, plus I i (succ I k) = succ I (plus I i k)
  mz : ∀ i, times I i (zero I) = zero I
  msuc : ∀ i k, times I i (succ I k) = plus I (times I i k) i
  add : I.Carrier N → A
  mul : I.Carrier N → A
  addSpec : ∀ i, Functional m (add i) ∧ ∀ k, Entry m (add i) (name k) (name (plus I i k))
  mulSpec : ∀ i, Functional m (mul i) ∧ ∀ k, Entry m (mul i) (name k) (name (times I i k))

def Numbers.presentation (F : Numbers m I) : SetArithmetic.Presentation m symbols I :=
  NumberCalibration.presentation F.toFrame F.az F.asuc F.mz F.msuc
    (fun i => ⟨_,F.addSpec i⟩) (fun i => ⟨_,F.mulSpec i⟩)

/-- The part of the check map required to compare arithmetic. -/
structure Checked (F : Numbers m I) (r : B → B → Prop) extends Check m r where
  omega : small F.omegaSet
  add : ∀ i, small (F.add i)
  mul : ∀ i, small (F.mul i)

namespace Checked
variable {F : Numbers m I} (C : Checked F r)

theorem num (i : I.Carrier N) : C.small (F.name i) :=
  C.down C.omega ((F.omegaMembers _).mpr ⟨_,rfl⟩)

def frame (H : BasicSets r) : Frame r I where
  name i := C.send (F.name i)
  injective := fun x y h => F.injective (C.inj (C.num x) (C.num y) h)
  predecessor := F.predecessor
  empty := C.toCheck.empty (C.num _) F.empty
  successor i := C.toCheck.succ (C.num i) (C.num _) (F.successor i)
  covered := by
    intro i x hx
    obtain ⟨a,ha,rfl⟩ := (C.members (C.num i) x).mp hx
    obtain ⟨k,rfl⟩ := F.covered i a ha
    exact ⟨k,rfl⟩
  transitive := by
    intro i x y hxy hy
    obtain ⟨b,hb,rfl⟩ := (C.members (C.num i) y).mp hy
    obtain ⟨a,ha,rfl⟩ := (C.members (C.down (C.num i) hb) x).mp hxy
    exact C.forward (C.num i) (F.transitive i _ _ ha hb)
  extensional := fun {x y} h => H.core .extensionality x trivial y trivial (fun z _ => h z)
  foundation := H.core .foundation
  omegaSet := C.send F.omegaSet
  omegaMembers := by
    intro x
    rw [C.members C.omega]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,rfl⟩ := (F.omegaMembers a).mp ha
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(F.omegaMembers _).mpr ⟨i,rfl⟩,rfl⟩
  difference a := H.sep (n := 1) (.imp (.mem 0 1) .bot) (fun _ => a) (C.send F.omegaSet)
  disagree := by
    intro i g h
    obtain ⟨b,hb⟩ := H.disagree (C.send (F.name (succ I i))) g h
    refine ⟨b,fun x => (hb x).trans (and_congr ?_ Iff.rfl)⟩
    exact (C.toCheck.succ (C.num i) (C.num _) (F.successor i) x).trans or_comm

def presentation (H : BasicSets r) : SetArithmetic.Presentation r symbols I :=
  NumberCalibration.presentation (C.frame H) F.az F.asuc F.mz F.msuc
    (fun i => ⟨_,C.functional (C.add i) (F.addSpec i).1,
      fun k => C.entry_map (C.add i) ((F.addSpec i).2 k)⟩)
    (fun i => ⟨_,C.functional (C.mul i) (F.mulSpec i).1,
      fun k => C.entry_map (C.mul i) ((F.mulSpec i).2 k)⟩)

include C in
/-- The two presentations have exactly the same numerical domain, including
all its nonstandard elements. This proves preservation in both directions,
even for formulas containing unbounded numerical quantifiers. -/
theorem arithmetic (H : BasicSets r) (e : Sentence sig)
    (ok : Item1IntrinsicArithmeticLeaves.Arithmetic e) :
    SetArithmetic.Holds m (SetArithmetic.sentence symbols e) Fin.elim0 ↔
    SetArithmetic.Holds r (SetArithmetic.sentence symbols e) Fin.elim0 :=
  (SetArithmetic.sentence_spec F.presentation e ok).trans
    (SetArithmetic.sentence_spec (C.presentation H) e ok).symm

end Checked

end WA0Beeper.Choice
