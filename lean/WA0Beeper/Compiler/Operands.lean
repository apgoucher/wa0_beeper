import WA0Beeper.Compiler.Types

/-! Evaluate source terms in the tuples used by live signatures.
The auxiliary structure supplies ordinary first-order evaluation and
substitution. All constants have values that commute with transport. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Tuple Value env rename)
open NumericalEndpoint (standardModel)
open private LaverWA0.MoveLive.slot LaverWA0.MoveLive.slot_map
  LaverWA0.MoveLive.evalCode LaverWA0.MoveLive.numbers from WA0Beeper.Compiler.Types

variable {m : Nat} {B F : Ctx} {i : Kind}

/-- The auxiliary constants have no nonlogical axioms in the scoped
theory. Graph and cutoff projections of a path are variables. -/
def dataModel (m : Nat) : Model where
  Carrier := Value m
  nonempty
    | .num => ⟨.number 0⟩
    | .raw => ⟨.raw (.numeral 0)⟩
    | .cls => ⟨.classOf .truth (empty m)⟩
  funcInterp
    | .zero, .nil => .number 0
    | .succ, .cons (.number x) .nil => .number (x+1)
    | .add, .cons (.number x) (.cons (.number y) .nil) => .number (x+y)
    | .mul, .cons (.number x) (.cons (.number y) .nil) => .number (x*y)
    | .numeralName, .cons (.number x) .nil => .raw (.numeral x)
    | .graph, .nil => .classOf .truth (empty m)
    | .cutoff _, .nil => .raw (.numeral 0)
  relInterp _ _ := False

def dataEnv (β : Tuple m B) (σ : Tuple m F) : Env (dataModel m) B F :=
  ⟨β,σ⟩

private def MatchesNumber : (i : Kind) → Value m i → Nat → standardModel.Carrier i → Prop
  | .num, v, x, n => v = .number x ∧ v = .number n
  | .raw, _, _, _ | .cls, _, _, _ => True

/-- Compare both numerical interpretations in one induction. The result
sort of an application depends on the function symbol. -/
private theorem matchesNumber (β : Tuple m B) (σ : Tuple m F) :
    {s : Kind} → (t : FirstOrder.Term language B F s) →
    MatchesNumber s (t.eval (dataEnv β σ)) (LaverWA0.MoveLive.evalCode (LaverWA0.MoveLive.numbers β) (LaverWA0.MoveLive.numbers σ) t)
      (t.eval (numericalEnv β σ))
  | s, .bvar j => by
    cases s with
    | raw | cls => trivial
    | num =>
      simp only [MatchesNumber,FirstOrder.Term.eval,dataEnv,numericalEnv,
        LaverWA0.MoveLive.evalCode,LaverWA0.MoveLive.numbers]
      cases β j; exact ⟨rfl,rfl⟩
  | s, .fvar j => by
    cases s with
    | raw | cls => trivial
    | num =>
      simp only [MatchesNumber,FirstOrder.Term.eval,dataEnv,numericalEnv,
        LaverWA0.MoveLive.evalCode,LaverWA0.MoveLive.numbers]
      cases σ j; exact ⟨rfl,rfl⟩
  | _, .app CutoffCompactness.Func.graph _ | _, .app (CutoffCompactness.Func.cutoff _) _
  | _, .app CutoffCompactness.Func.numeralName _ => trivial
  | _, .app CutoffCompactness.Func.zero .nil => by rw [LaverWA0.MoveLive.evalCode]; exact ⟨rfl,rfl⟩
  | _, .app CutoffCompactness.Func.succ (.cons u .nil) => by
    obtain ⟨hu,nu⟩ := matchesNumber β σ u
    rw [LaverWA0.MoveLive.evalCode]
    constructor
    · rw [FirstOrder.Term.eval,Arguments.eval,hu]; rfl
    · rw [FirstOrder.Term.eval,Arguments.eval,nu]; rfl
  | _, .app CutoffCompactness.Func.add (.cons u (.cons v .nil))
  | _, .app CutoffCompactness.Func.mul (.cons u (.cons v .nil)) => by
    obtain ⟨hu,nu⟩ := matchesNumber β σ u
    obtain ⟨hv,nv⟩ := matchesNumber β σ v
    rw [LaverWA0.MoveLive.evalCode]
    constructor
    · rw [FirstOrder.Term.eval,Arguments.eval,Arguments.eval,hu,hv]; rfl
    · rw [FirstOrder.Term.eval,Arguments.eval,Arguments.eval,nu,nv]; rfl
termination_by _ t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem number_eval (β : Tuple m B) (σ : Tuple m F) (t : FirstOrder.Term language B F .num) :
    t.eval (dataEnv β σ) = Value.number (t.eval (numericalEnv β σ)) :=
  (matchesNumber β σ t).2

private theorem evalNumber_data (β : Tuple m B) (σ : Tuple m F)
    (t : FirstOrder.Term language B F .num) :
    t.eval (dataEnv β σ) = Value.number (evalNumber β σ t) :=
  (matchesNumber β σ t).1

theorem slot_eval (β : Tuple m B) (σ : Tuple m F) (t : FirstOrder.Term language B F i)
    (_ht : valueTerm t = true) :
    LaverWA0.MoveLive.slot β σ t = some (t.eval (dataEnv β σ)) := by
  match t with
  | .bvar _ | .fvar _ => rfl
  | .app CutoffCompactness.Func.graph .nil | .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.numeralName (.cons u .nil) =>
    rw [FirstOrder.Term.eval,Arguments.eval,evalNumber_data]; rfl
  | .app CutoffCompactness.Func.zero _ | .app CutoffCompactness.Func.succ _ |
    .app CutoffCompactness.Func.add _ | .app CutoffCompactness.Func.mul _ =>
    rw [evalNumber_data]; rfl

theorem data_map (A : BinaryFamily) (fs : List Nat) (β : Tuple m B) (σ : Tuple m F)
    (t : FirstOrder.Term language B F i) (ht : valueTerm t = true) :
    t.eval (dataEnv ((env A m B).act fs β) ((env A m F).act fs σ)) =
      rename A fs (t.eval (dataEnv β σ)) := by
  have h := LaverWA0.MoveLive.slot_map A fs β σ t
  rw [slot_eval β σ t ht,slot_eval ((env A m B).act fs β) ((env A m F).act fs σ) t ht] at h
  exact Option.some.inj h.symm

theorem data_live {V : Nat} {s : MovePullFunding.Base m V} {β : Tuple m B} {σ : Tuple m F}
    (t : FirstOrder.Term language B F i) (_ht : valueTerm t = true)
    (hβ : ∀ {j} (k : Variable B j), Live s (β k)) (hσ : ∀ {j} (k : Variable F j), Live s (σ k)) :
    Live s (t.eval (dataEnv β σ)) := by
  match t with
  | .bvar j => exact hβ j
  | .fvar j => exact hσ j
  | .app CutoffCompactness.Func.graph .nil => intro _ j; cases j
  | .app (CutoffCompactness.Func.cutoff _) .nil => intro _ h; cases h
  | .app CutoffCompactness.Func.numeralName (.cons u .nil) =>
    rw [FirstOrder.Term.eval,Arguments.eval,number_eval]
    intro _ h; cases h
  | .app CutoffCompactness.Func.zero _ | .app CutoffCompactness.Func.succ _ |
    .app CutoffCompactness.Func.add _ | .app CutoffCompactness.Func.mul _ =>
    rw [number_eval]; trivial

end LaverWA0.MoveLive

/-! Equality is literal at every sort. The stored proof must still
describe equal operands after any route or change of slots. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple env)
open WA0Beeper.FiniteTable (BinaryFamily)
open private LaverWA0.MoveLive.testNumber from WA0Beeper.Compiler.Types

variable {m : Nat} {A : BinaryFamily} {B F : Ctx} {i : Kind}
    {S T : Ty m} {β : Tuple m B} {σ : Tuple m F}

def EqualSlots : Ty m → Prop
  | .suspended p β σ => ∃ (j : Kind) (v : Option (Value m j)), leaf p β σ = some (.equal v v)
  | _ => False

structure Identity (A : BinaryFamily) (S : Ty m) : Prop where
  safe : ¬ Negative S
  actual : ∀ fs, EqualSlots (S.map A fs)

theorem identityOf (A : BinaryFamily) (β : Tuple m B) (σ : Tuple m F)
    (t : FirstOrder.Term language B F i) : Identity A (read (.equal t t) β σ) := by
  constructor
  · intro no
    by_cases ar : Arithmetic (.equal t t)
    · exact (negative_read ar).mp no rfl
    · simp only [Negative,read,verdict,LaverWA0.MoveLive.testNumber,if_neg ar,
        Option.map_none,Option.getD_none] at no
  · exact fun _ => ⟨i,_,rfl⟩

theorem identityFrom (A : BinaryFamily) (β : Tuple m B) (σ : Tuple m F)
    (t u : FirstOrder.Term language B F i) (ht : valueTerm t = true)
    (hu : valueTerm u = true) (eq : t.eval (dataEnv β σ) = u.eval (dataEnv β σ)) :
    Identity A (read (.equal t u) β σ) := by
  constructor
  · intro no
    by_cases ar : Arithmetic (.equal t u)
    · have refute := (negative_read ar).mp no
      change i = Kind.num at ar
      subst i
      rw [number_eval,number_eval] at eq
      exact refute (Value.number.inj eq)
    · simp only [Negative,read,verdict,LaverWA0.MoveLive.testNumber,if_neg ar,
        Option.map_none,Option.getD_none] at no
  · intro fs
    refine ⟨i,some (MoveEntryOwner.rename A fs (u.eval (dataEnv β σ))),?_⟩
    have applied (v : FirstOrder.Term language B F i) (ok : valueTerm v = true) :=
      (slot_eval ((env A m B).act fs β) ((env A m F).act fs σ) v ok).trans
        (congrArg some (data_map A fs β σ v ok))
    exact congrArg some (congrArg₂ Leaf.equal
      ((applied t ht).trans (congrArg (fun v => some (MoveEntryOwner.rename A fs v)) eq)) (applied u hu))

theorem identityOut (t u : FirstOrder.Term language B F i) (ht : valueTerm t = true)
    (hu : valueTerm u = true)
    (h : Identity A (read (.equal t u) β σ) ∨ Positive (read (.equal t u) β σ)) :
    t.eval (dataEnv β σ) = u.eval (dataEnv β σ) := by
  rcases h with eq | pos
  · have a := eq.actual []
    rw [Ty.map_nil] at a
    obtain ⟨j,v,hit⟩ := a
    simp only [leaf,slot_eval β σ t ht,slot_eval β σ u hu,Option.some.injEq] at hit
    have h {i j : Kind} (x y : Value m i) (v : Option (Value m j))
        (a : Leaf.equal (some x) (some y) = Leaf.equal v v) : x = y := by
      have b := Leaf.equal.inj a
      obtain ⟨rfl,h₁,h₂⟩ := b
      exact Option.some.inj ((eq_of_heq h₁).trans (eq_of_heq h₂).symm)
    exact h _ _ v hit
  · by_cases ar : Arithmetic (.equal t u)
    · have same := (positive_read ar).mp pos
      change i = Kind.num at ar
      subst i
      rw [number_eval,number_eval]
      exact congrArg Value.number same
    · simp only [Positive,read,verdict,LaverWA0.MoveLive.testNumber,if_neg ar,Option.getD_none] at pos

end LaverWA0.MoveLive

/-! Public graph keys act on complete values. A nested class parameter
or a second graph key inside the object is part of this action. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily congruent congruent_read)
open MoveGraphRadiusKey (Key key route transport)
open MoveEntryOwner (Value Obj Within rename)
open ScopeSupportFibres (Position move)
open MoveReserve (through rebase)

variable {m : Nat} {A : BinaryFamily} {k : Key m} {x y : Obj m}
    {z : Position m} {a b : Nat}

/-- No visibility assertion is needed at saturation. At any live use
the key lies strictly below the active frontier. -/
def Edge (A : BinaryFamily) (k : Key m) (x y : Obj m) :=
  ∃ d, k = key k.radius d ∧ y = rename A [d] x ∧ (k.radius.val < m → Within k.radius y)

theorem Edge.keep (e : Edge A k x y) (fs : List Nat) :
    Edge A (route A fs k) (rename A fs x) (rename A fs y) := by
  obtain ⟨d,eq,hi,fit⟩ := e
  refine ⟨rebase A m fs d,?_,?_,?_⟩
  · rw [MoveEntryGraph.radius]
    exact (congrArg (route A fs) eq).trans (MoveGraphRadiusKey.route_key ..)
  · rw [hi,MoveLiveNest.rename_rebase]
  · rw [MoveEntryGraph.radius]
    intro room
    have le : k.radius ≤ through A fs k.radius := by
      clear room
      induction fs with
      | nil => exact le_rfl
      | cons f fs ih =>
        exact ih.trans (WA0Beeper.FiniteTable.le_act A m f _
          (Nat.le_of_lt_succ (through A fs k.radius).isLt))
    exact (fit (Nat.lt_of_le_of_lt le room)).keep fs room

private theorem congruentKey (same : key z a = key z b) (j : Key m)
    (low : move A m a j.radius < z) : transport A a j = transport A b j := by
  have e : a % 2^z.val = b % 2^z.val := congrArg (fun k : Key m => k.residue.val) same
  have c : congruent m z.val a b := by
    simpa only [congruent,Nat.min_eq_left (Nat.le_of_lt_succ z.isLt)] using e
  have pos : move A m a j.radius = move A m b j.radius := Fin.ext (congruent_read A m c low)
  have small : a % 2^(move A m a j.radius).val = b % 2^(move A m a j.radius).val := by
    have h := congrArg (· % 2^(move A m a j.radius).val) e
    simpa only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 low.le)] using h
  have ext (v w : Key m) (h : v.radius = w.radius) (e : v.residue.val = w.residue.val) : v = w := by
    cases v; cases w; cases h; congr 1; exact Fin.ext e
  apply ext _ _ pos
  change (A (move A m a j.radius).val).mul a j.residue.val =
    (A (move A m b j.radius).val).mul b j.residue.val
  rw [← pos]
  let T := A (move A m a j.radius).val
  change T.mul a j.residue.val = T.mul b j.residue.val
  rw [← T.mul_mod_left a,← T.mul_mod_left b,small]

private theorem valueHigher {s : Kind} {w : Value m s} {p : Position m}
    (h : Within p w) (le : p ≤ z) : Within z w := by
  induction w with
  | number => trivial
  | raw => exact fun _ hi => (h _ hi).trans_le le
  | graph => exact lt_of_lt_of_le h le
  | marked => exact ⟨fun j => (h.1 j).trans_le le,h.2⟩
  | classOf _ _ ih => exact fun j => ih j (h j)

theorem sameValue {i : Kind} (same : key z a = key z b) (w : Value m i)
    (visible : Within z (rename A [a] w)) : rename A [a] w = rename A [b] w := by
  induction w with
  | number => rfl
  | raw u =>
    apply congrArg Value.raw
    exact MoveGraphRadiusLookup.redeem A same rfl (.inl visible)
  | graph k => exact congrArg Value.graph (congruentKey same k visible)
  | marked q D σ ih =>
    have c : congruent m z.val a b := by
      simp only [congruent,Nat.min_eq_left (Nat.le_of_lt_succ z.isLt)]
      exact congrArg (fun k : Key m => k.residue.val) same
    simp only [rename]
    congr 1
    · funext j; exact Fin.ext (congruent_read A m c (visible.1 j))
    · funext i j
      exact ih j (valueHigher (visible.2 j) (visible.1 0).le)
  | classOf D σ ih =>
    simp only [rename]
    congr 1
    funext i j; exact ih j (visible j)

theorem Edge.redeem (e : Edge A k x y) (room : k.radius.val < m) {a : Nat}
    (same : k = key k.radius a) : y = rename A [a] x ∧ Within k.radius y := by
  obtain ⟨b,hit,rfl,low⟩ := e
  exact ⟨sameValue (hit.symm.trans same) x (low room),low room⟩

end LaverWA0.MoveLive

/-! The same literal cell can carry a checked equality or graph edge.
The two uses have distinct relation symbols. An edge stores its full
operands at the current image of the graph key. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Value Tuple Obj env)
open MoveGraphRadiusKey (Key)
open private LaverWA0.MoveLive.testNumber from WA0Beeper.Compiler.Types

variable {m : Nat} {A : BinaryFamily} {B F : Ctx}
    {S T : Ty m} {β : Tuple m B} {σ : Tuple m F}

private def edgeLeaf (k : Key m) (x y : Obj m) : Leaf m :=
  .rel .graphAt [⟨.cls,some (.graph k)⟩,⟨.raw,some x⟩,⟨.raw,some y⟩]

def GraphSlots (A : BinaryFamily) : Ty m → Prop
  | .suspended p β σ => ∃ k x y, leaf p β σ = some (edgeLeaf k x y) ∧ Edge A k x y
  | _ => False

structure Atom (A : BinaryFamily) (S : Ty m) : Prop where
  safe : ¬ Negative S
  actual : ∀ fs, EqualSlots (S.map A fs) ∨ GraphSlots A (S.map A fs)

theorem Identity.atom (h : Identity A S) : Atom A S := ⟨h.safe,fun fs => .inl (h.actual fs)⟩

theorem Atom.keep (h : Atom A S) (fs : List Nat) : Atom A (S.map A fs) := by
  refine ⟨by simpa only [Negative,verdict_map] using h.safe,?_⟩
  intro gs
  rw [← Ty.map_append]
  exact h.actual _

theorem Atom.convert (h : Atom A S) (eq : Conv A S T) : Atom A T := by
  refine ⟨by simpa only [Negative,eq.sign] using h.safe,?_⟩
  intro fs
  have same := h.actual fs
  cases eq with
  | same => exact same
  | suspended _ _ fields =>
    simp only [Ty.map,EqualSlots,GraphSlots,fields fs] at same ⊢
    exact same
  | _ => exact False.elim (same.elim id id)

theorem Atom.identity {i : Kind} {u v : YesMetaZFC.Logic.FirstOrder.Term language B F i}
    (h : Atom A (read (.equal u v) β σ)) : Identity A (read (.equal u v) β σ) := by
  refine ⟨h.safe,?_⟩
  intro fs
  rcases h.actual fs with ok | ⟨_,_,_,bad,_⟩
  · exact ok
  · simp [leaf,edgeLeaf] at bad

theorem graphAtom {g : Cls F} {u v : Raw F} {k : Key m}
    (hg : valueTerm g = true) (hu : valueTerm u = true) (hv : valueTerm v = true)
    (hit : g.eval (dataEnv (empty m) σ) = .graph k)
    (valid : Edge A k (u.eval (dataEnv (empty m) σ)) (v.eval (dataEnv (empty m) σ))) :
    Atom A (read (edge g u v) (empty m) σ) := by
  constructor
  · intro neg
    have no : ¬Arithmetic (edge g u v) := fun h => h
    unfold edge at no
    simp only [Negative,edge,read,verdict,LaverWA0.MoveLive.testNumber,if_neg no,
      Option.map_none,Option.getD_none] at neg
  · intro fs
    refine .inr ⟨_,_,_,?_,valid.keep fs⟩
    have go {i : Kind} (t : Expr F i) (ok : valueTerm t = true) :=
      (slot_eval ((env A m []).act fs (empty m)) ((env A m F).act fs σ) t ok).trans
        (congrArg some (data_map A fs (empty m) σ t ok))
    simp only [leaf,slots,go g hg,go u hu,go v hv,hit]
    rfl

theorem graphOut {g : Cls F} {u v : Raw F}
    (hg : valueTerm g = true) (hu : valueTerm u = true) (hv : valueTerm v = true)
    (h : Atom A (read (edge g u v) (empty m) σ) ∨ Positive (read (edge g u v) (empty m) σ)) :
    ∃ k, g.eval (dataEnv (empty m) σ) = .graph k ∧
      Edge A k (u.eval (dataEnv (empty m) σ)) (v.eval (dataEnv (empty m) σ)) := by
  rcases h with good | pos
  · have actual := good.actual []
    rw [Ty.map_nil] at actual
    rcases actual with ⟨_,_,bad⟩ | ⟨k,x,y,eq,valid⟩
    · simp [leaf] at bad
    simp only [leaf,slots,slot_eval _ _ g hg,slot_eval _ _ u hu,slot_eval _ _ v hv,
      edgeLeaf,Option.some.injEq,Leaf.rel.injEq,List.cons.injEq] at eq
    have inj {i : Kind} {x y : Value m i}
        (e : (Sigma.mk (β := fun i => Option (Value m i)) i (some x)) = ⟨i,some y⟩) : x = y :=
      Option.some.inj (eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨_,eg,eu,ev,_⟩ := eq
    exact ⟨k,inj eg,by rw [inj eu,inj ev]; exact valid⟩
  · have no : ¬Arithmetic (edge g u v) := fun h => h
    unfold edge at no
    simp only [Positive,edge,read,verdict,LaverWA0.MoveLive.testNumber,if_neg no,Option.getD_none] at pos

end LaverWA0.MoveLive
