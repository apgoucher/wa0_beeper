import WA0Beeper.Arithmetic.Model
import WA0Beeper.Arithmetic.TableGraph
import WA0Beeper.Tables.LDTerms

/-!
# The first returning power in an arbitrary set model

An initial segment of the number sort can be infinite from outside the
model. The proof only takes minima and bounded maxima of predicates given
by pure formulas. We derive these two operations by Separation and
Foundation. The one nontrivial relation needed to write those formulas
is multiplication of the powers of the generator modulo a cutoff.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)
open WA0Beeper.Arithmetic Arithmetic.Model
open SetArithmetic (Holds rename holds_rename)
open VonNeumannArithmetic (andF orF ex eval_ex eval_all eval_and eval_or eval_mem eval_imp)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
  {h : SatisfiesZFWA0 m j} {F : Numbers m I}

namespace InternalCycle

private def named (P : N h F → Prop) : Prop :=
  ∃ n, ∃ p : HF.Formula (n+1), ∃ ρ : Fin n → V, ∀ x : N h F,
    Holds m p (Fin.cases (F.name x) ρ) ↔ P x

private theorem separate {P : N h F → Prop} (defn : named P) :
    ∃ s, ∀ x : N h F, m (F.name x) s ↔ P x := by
  obtain ⟨n,p,ρ,spec⟩ := defn
  obtain ⟨s,hs⟩ := h.separation p ρ F.omegaSet
  refine ⟨s,fun x => ?_⟩
  exact (hs _).trans ((and_congr Iff.rfl (spec x)).trans (and_iff_right
    ((F.omegaMembers _).mpr ⟨_,rfl⟩)))

private theorem least {P : N h F → Prop} (defn : named P) (some : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬ y < x := by
  obtain ⟨n,p,ρ,spec⟩ := defn
  obtain ⟨s,hs⟩ := h.separation p ρ F.omegaSet
  have test (x : N h F) : m (F.name x) s ↔ P x := by
    exact (hs _).trans ((and_congr Iff.rfl (spec x)).trans (and_iff_right
      ((F.omegaMembers _).mpr ⟨_,rfl⟩)))
  obtain ⟨x,hx⟩ := some
  obtain ⟨u,_,hu,minimal⟩ := F.foundation s trivial ⟨_,trivial,(test _).mpr hx⟩
  obtain ⟨y,rfl⟩ := (F.omegaMembers u).mp ((hs u).mp hu).1
  exact ⟨y,(test _).mp hu,fun z hz => minimal _ trivial ((test z).mpr hz)⟩

private theorem greatest {P : N h F → Prop} (defn : named P) (s : N h F)
    (some : ∃ x, x < s ∧ P x) : ∃ x, x < s ∧ P x ∧ ∀ y, y < s → P y → ¬ x < y := by
  classical
  obtain ⟨b,hb⟩ := separate defn
  let upper (k : N h F) := ∀ x, x < s → P x → x < k
  have d : named upper := by
    refine ⟨2,.all (.imp (.mem 0 2) (.imp (.mem 0 3) (.mem 0 1))),
      SetArithmetic.two (F.name s) b,fun k => ?_⟩
    rw [eval_all]
    change (∀ u, m u (F.name s) → m u b → m u (F.name k)) ↔ _
    constructor
    · exact fun all x lt px => all _ lt ((hb x).mpr px)
    · intro all u hu
      obtain ⟨x,rfl⟩ := F.covered _ _ hu
      exact fun mem => all x hu ((hb x).mp mem)
  obtain ⟨k,bound,minimal⟩ := least d ⟨s,fun _ lt _ => lt⟩
  rcases Model.cases k with rfl|⟨x,rfl⟩
  · obtain ⟨t,lt,pt⟩ := some
    exact False.elim (not_lt_of_ge zero_le (bound t lt pt))
  · have fail : ¬ upper x := fun u => minimal _ u ((Model.lt_succ ..).mpr le_rfl)
    unfold upper at fail
    push Not at fail
    obtain ⟨y,lt,py,hxy⟩ := fail
    refine ⟨y,lt,py,fun z lz pz => ?_⟩
    exact not_lt_of_ge (le_trans ((Model.lt_succ ..).mp (bound z lz pz)) hxy)

private def shift {n : Nat} (i : Fin n) : (k : Nat) → Fin (n+k)
  | 0 => i
  | k+1 => (shift i k).succ

private def read {n : Nat} (p : HF.Formula (n+3)) (k : Nat)
    (a b c : Fin (n+k)) : HF.Formula (n+k) :=
  rename (Fin.cases a (Fin.cases b (Fin.cases c (fun i => shift i k)))) p

private theorem read_spec {n k : Nat} (p : HF.Formula (n+3)) {ρ : Fin n → V}
    (a b c : Fin (n+k)) (η : Fin (n+k) → V)
    (tail : ∀ i, η (shift i k) = ρ i) :
    Holds m (read p k a b c) η ↔ Holds m p (Fin.cases (η a) (Fin.cases (η b) (Fin.cases (η c) ρ))) := by
  rw [read,holds_rename]
  apply iff_of_eq
  apply congrArg (Holds m p)
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl tail i

variable {r : N h F → N h F → N h F → Prop}

private theorem returns_named (graph : TableGraph h F r) :
    named (fun x => 0 < x ∧ r 0 0 x) := by
  obtain ⟨n,p,ρ,spec⟩ := graph
  refine ⟨n+1,andF (.mem 1 0) (read p 2 1 1 0),Fin.cases (F.name (0 : N h F)) ρ,fun x => ?_⟩
  rw [eval_and]
  exact and_congr Iff.rfl ((read_spec p (ρ := ρ) _ _ _ _ (fun _ => rfl)).trans (spec 0 0 x))

private theorem collision_named (graph : TableGraph h F r) :
    named (fun b => ∃ a, a < b ∧ r 0 a b) := by
  obtain ⟨n,p,ρ,spec⟩ := graph
  refine ⟨n+1,ex (andF (.mem 0 1) (read p 3 2 0 1)),Fin.cases (F.name (0 : N h F)) ρ,fun b => ?_⟩
  rw [eval_ex]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨mem,rel⟩ := (eval_and ..).mp hu
    obtain ⟨a,rfl⟩ := F.covered b _ mem
    refine ⟨a,mem,(spec 0 a b).mp ?_⟩
    exact (read_spec p (ρ := ρ) _ _ _ _ (fun _ => rfl)).mp rel
  · rintro ⟨a,lt,eq⟩
    refine ⟨F.name a,(eval_and ..).mpr ⟨lt,?_⟩⟩
    exact (read_spec p (ρ := ρ) _ _ _ _ (fun _ => rfl)).mpr ((spec 0 a b).mpr eq)

private def good (r : N h F → N h F → N h F → Prop) (s x y : N h F) : Prop :=
  ∃ z, z < s ∧ (z = 0 ∨ x < z) ∧ r x y z

private def goodFormula {n : Nat} (p : HF.Formula (n+3)) : HF.Formula (n+4) :=
  ex (andF (.mem 0 3) (andF (orF (.eq 0 4) (.mem 2 0)) (read p 5 2 1 0)))

private theorem good_spec {n : Nat} (p : HF.Formula (n+3)) (ρ : Fin n → V)
    (spec : ∀ x y z : N h F, Holds m p (Fin.cases (F.name x)
      (Fin.cases (F.name y) (Fin.cases (F.name z) ρ))) ↔ r x y z) (s x y : N h F) :
    Holds m (goodFormula p) (Fin.cases (F.name y) (Fin.cases (F.name x)
      (Fin.cases (F.name s) (Fin.cases (F.name (0 : N h F)) ρ)))) ↔ good r s x y := by
  rw [goodFormula,eval_ex]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨mem,rest⟩ := (eval_and ..).mp hu
    obtain ⟨z,rfl⟩ := F.covered s _ mem
    obtain ⟨growth,rel⟩ := (eval_and ..).mp rest
    refine ⟨z,mem,((eval_or ..).mp growth).imp_left (fun e => F.injective e),?_⟩
    apply (spec x y z).mp
    exact (read_spec p (ρ := ρ) _ _ _ _ (fun _ => rfl)).mp rel
  · rintro ⟨z,lt,growth,eq⟩
    refine ⟨F.name z,(eval_and ..).mpr ⟨lt,(eval_and ..).mpr ⟨(eval_or ..).mpr ?_,?_⟩⟩⟩
    · exact growth.imp_left (fun e => congrArg F.name e)
    · exact (read_spec p (ρ := ρ) _ _ _ _ (fun _ => rfl)).mpr ((spec x y z).mpr eq)

private theorem bad_named (graph : TableGraph h F r) (s x : N h F) :
    named (fun y => ¬good r s x y) := by
  obtain ⟨n,p,ρ,spec⟩ := graph
  exact ⟨n+3,.imp (goodFormula p) .bot,Fin.cases (F.name x) (Fin.cases (F.name s)
    (Fin.cases (F.name (0 : N h F)) ρ)),fun y => not_congr (good_spec p ρ spec s x y)⟩

private theorem bad_row_named (graph : TableGraph h F r) (s : N h F) :
    named (fun x => ∃ y, y < s ∧ ¬good r s x y) := by
  obtain ⟨n,p,ρ,spec⟩ := graph
  refine ⟨n+2,ex (andF (.mem 0 2) (.imp (goodFormula p) .bot)),
    Fin.cases (F.name s) (Fin.cases (F.name (0 : N h F)) ρ),fun x => ?_⟩
  rw [eval_ex]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨mem,rel⟩ := (eval_and ..).mp hu
    obtain ⟨y,rfl⟩ := F.covered s _ mem
    exact ⟨y,mem,fun ok => rel ((good_spec p ρ spec s x y).mpr ok)⟩
  · rintro ⟨y,lt,bad⟩
    exact ⟨F.name y,(eval_and ..).mpr ⟨lt,fun ok => bad ((good_spec p ρ spec s x y).mp ok)⟩⟩

/-- A generator and its internal list of left powers. The zeroth power
is a left identity and right zero. Only the ternary relation on indices
must be definable, so B can also be a quotient. -/
structure Powers (h : SatisfiesZFWA0 m j) (F : Numbers m I) (B : Type*) where
  op : B → B → B
  ld : LeftDistributive op
  id : B
  left : ∀ x, op id x = x
  right : ∀ x, op x id = id
  gen : B
  pow : N h F → B
  zero : pow 0 = id
  step : ∀ x, pow (Model.succ x) = op (pow x) gen
  graph : TableGraph h F (fun x y z => op (pow x) (pow y) = pow z)

namespace Powers

variable {B : Type*} (P : Powers h F B)

private def returns (x : N h F) := 0 < x ∧ P.op (P.pow 0) (P.pow 0) = P.pow x

theorem first_return (some : ∃ x, 0 < x ∧ P.pow x = P.id) :
    ∃ s, 0 < s ∧ P.pow s = P.id ∧ ∀ x, 0 < x → x < s → P.pow x ≠ P.id := by
  have eq : ∀ x, P.returns x ↔ 0 < x ∧ P.pow x = P.id := by
    intro x
    unfold returns
    rw [P.zero,P.left,eq_comm (a := P.id)]
  have d : named P.returns := returns_named P.graph
  obtain ⟨s,hs,least⟩ := least d ((exists_congr eq).mpr some)
  obtain ⟨pos,stop⟩ := (eq _).mp hs
  exact ⟨s,pos,stop,fun x px lt id => least x ((eq x).mpr ⟨px,id⟩) lt⟩

/-- Two distinct exponents below the first return cannot collide.
A collision with the largest possible second exponent either gives a
larger collision on taking successors or forces an earlier return. -/
theorem unique {s : N h F} (stop : P.pow s = P.id)
    (first : ∀ x, 0 < x → x < s → P.pow x ≠ P.id)
    {x y : N h F} (lx : x < s) (ly : y < s) (e : P.pow x = P.pow y) : x = y := by
  let collision (b : N h F) := ∃ a, a < b ∧ P.op (P.pow 0) (P.pow a) = P.pow b
  by_contra ne
  have some : ∃ b, b < s ∧ collision b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨y,ly,x,lt,by rw [P.zero,P.left,e]⟩
    · exact ⟨x,lx,y,gt,by rw [P.zero,P.left,e]⟩
  obtain ⟨b,lb,⟨a,ab,eq⟩,maximal⟩ := greatest (collision_named P.graph) s some
  rw [P.zero,P.left] at eq
  have next : P.pow (Model.succ a) = P.pow (Model.succ b) := by rw [P.step,P.step,eq]
  have lt := (Model.lt_succ ..).mpr ((Model.succ_le ..).mpr ab)
  rcases ((Model.succ_le ..).mpr lb).eq_or_lt with top|inside
  · exact first _ (Model.pos_of_ne_zero (Model.succ_ne_zero _)) (top ▸ lt)
      (next.trans (top.symm ▸ stop))
  · exact maximal _ inside ⟨Model.succ a,lt,by rw [P.zero,P.left,next]⟩
      ((Model.lt_succ ..).mpr le_rfl)

private theorem succ_index {s x : N h F} (pos : 0 < s) (stop : P.pow s = P.id)
    (lt : x < s) : ∃ y, y < s ∧ (y = 0 ∨ x < y) ∧ P.pow (Model.succ x) = P.pow y := by
  rcases ((Model.succ_le ..).mpr lt).eq_or_lt with top|inside
  · exact ⟨0,pos,.inl rfl,by rw [top,stop,P.zero]⟩
  · exact ⟨_,inside,.inr ((Model.lt_succ ..).mpr le_rfl),rfl⟩

/-- Downward induction on the row, upward induction on the column.
Both extremal choices are made by pure set formulas in the model. -/
theorem closure {s : N h F} (pos : 0 < s) (stop : P.pow s = P.id)
    (x : N h F) (lx : x < s) (y : N h F) (ly : y < s) :
    ∃ z, z < s ∧ P.op (P.pow x) (P.pow y) = P.pow z := by
  classical
  let r (x y z : N h F) := P.op (P.pow x) (P.pow y) = P.pow z
  suffices all : ∀ x, x < s → ∀ y, y < s → good r s x y by
    obtain ⟨z,hz,_,rel⟩ := all x lx y ly
    exact ⟨z,hz,rel⟩
  by_contra no
  push Not at no
  obtain ⟨a,la,bad,maximal⟩ := greatest (bad_row_named P.graph s) s no
  obtain ⟨t,lt,fail⟩ := bad
  obtain ⟨b,failb,minimal⟩ := least (bad_named P.graph s a) ⟨t,fail⟩
  have lb : b < s := lt_of_le_of_lt (le_of_not_gt (minimal t fail)) lt
  apply failb
  rcases Model.cases b with rfl|⟨u,rfl⟩
  · exact ⟨0,pos,.inl rfl,by dsimp only; rw [P.zero,P.right]⟩
  have prev : good r s a u :=
    Classical.byContradiction fun failu => minimal u failu ((Model.lt_succ ..).mpr le_rfl)
  obtain ⟨v,lv,growth,e⟩ := prev
  obtain ⟨w,lw,gw,ew⟩ := P.succ_index pos stop la
  unfold r at e
  have eq : P.op (P.pow a) (P.pow (Model.succ u)) = P.op (P.pow v) (P.pow w) := by
    rw [P.step,P.ld,e,← P.step,ew]
  rcases growth with rfl|av
  · exact ⟨w,lw,gw,by dsimp only; rw [eq,P.zero,P.left]⟩
  have next : good r s v w :=
    Classical.byContradiction fun bad => maximal _ lv ⟨w,lw,bad⟩ av
  obtain ⟨z,lz,gz,ez⟩ := next
  exact ⟨z,lz,gz.imp_right (lt_trans av),eq.trans ez⟩

end Powers

end InternalCycle

end WA0Beeper.DoughertyJech
