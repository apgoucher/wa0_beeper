import WA0Beeper.Compiler.Compactness

/-! Construct the hereditary union of a path in the intermediate model.
The cutoffs are indexed by external natural numbers. All object quantifiers
in the resulting structure range over equivalence classes of raw names. -/

namespace LaverWA0.HereditaryUnion
open CutoffCompactness CutoffReflection

def live (M : Model) (x : Raw M) := ∃ i, cut M i x
abbrev Fits {A : Type*} {n} (P : A → Prop) (ρ : Fin n → A) := ∀ i, P (ρ i)

def Agreement (M : Model) (P Q : Raw M → Prop) :=
  ∀ {n} (φ : HF.Formula n) (ρ : Fin n → Raw M), Fits P ρ →
    (Eval (eqv M) (mem M) P φ ρ ↔ Eval (eqv M) (mem M) Q φ ρ)

variable {M : Model}
variable (nested : ∀ {i j}, i ≤ j → ∀ x, cut M i x → cut M j x)
variable (adjacent : ∀ i, Agreement M (cut M i) (cut M (i+1)))

include nested adjacent in
private theorem between {i j : Nat} (ij : i ≤ j) : Agreement M (cut M i) (cut M j) := by
  induction ij with
  | refl => exact fun _ _ _ => Iff.rfl
  | @step k ik ih =>
    intro n φ ρ fit
    exact (ih φ ρ fit).trans (adjacent k φ ρ fun a => nested ik _ (fit a))

include nested in

/-- Each finite tuple has a common stage, even if its entries arrived at
different cutoffs. -/
theorem commonStage {n} (ρ : Fin n → Raw M) (h : Fits (live M) ρ) :
    ∃ i, Fits (cut M i) ρ := by
  induction n with
  | zero => exact ⟨0, fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨i, head⟩ := h 0
    obtain ⟨j, tail⟩ := ih (fun a => ρ a.succ) (fun a => h a.succ)
    exact ⟨max i j, Fin.cases (nested (Nat.le_max_left ..) _ head)
      (fun a => nested (Nat.le_max_right ..) _ (tail a))⟩

include nested adjacent in

/-- The universal case compares the entire quantified formula at a stage
large enough to contain the newly supplied argument. -/
theorem union_agrees (i : Nat) : Agreement M (cut M i) (live M) := by
  intro n φ
  induction φ generalizing i with
  | bot | eq | mem => exact fun _ _ => Iff.rfl
  | imp p q hp hq =>
    exact fun ρ fit => imp_congr (hp i ρ fit) (hq i ρ fit)
  | all p ih =>
    intro ρ fit
    constructor
    · intro hall x hx
      obtain ⟨j, hj⟩ := hx
      let k := max i j
      have up : i ≤ k := Nat.le_max_left ..
      have arg := nested (Nat.le_max_right i j) x hj
      have larger := (between nested adjacent up (.all p) ρ fit).mp hall
      exact (ih k (Fin.cases x ρ) (Fin.cases arg (fun a => nested up _ (fit a)))).mp
        (larger x arg)
    · intro hall x hx
      exact (ih i (Fin.cases x ρ) (Fin.cases hx fit)).mpr (hall x ⟨i,hx⟩)

/-- The quotient uses the intermediate language's raw-name equivalence
and membership. These two atomic laws are required of its interpretation. -/
structure NameLaws (M : Model) : Prop where
  equivalence : Equivalence (eqv M)
  member : ∀ {x x' y y'}, eqv M x x' → eqv M y y' → (mem M x y ↔ mem M x' y')

abbrev NameAt {M : Model} (P : Raw M → Prop) := {x : Raw M // P x}

def nameSetoidAt (laws : NameLaws M) (P : Raw M → Prop) : Setoid (NameAt P) where
  r x y := eqv M x.val y.val
  iseqv := ⟨fun _ => laws.equivalence.refl _, fun h => laws.equivalence.symm h,
    fun h k => laws.equivalence.trans h k⟩

abbrev ObjectAt (laws : NameLaws M) (P : Raw M → Prop) := Quotient (nameSetoidAt laws P)
abbrev objAt (laws : NameLaws M) (P : Raw M → Prop) (x : NameAt P) : ObjectAt laws P := Quotient.mk _ x

def memberAt (laws : NameLaws M) (P : Raw M → Prop) : ObjectAt laws P → ObjectAt laws P → Prop :=
  Quotient.lift₂ (fun x y : NameAt P => mem M x.val y.val)
    (fun _ _ _ _ hx hy => propext (laws.member hx hy))

abbrev SatisfiesAt (laws : NameLaws M) (P : Raw M → Prop) {n} (φ : HF.Formula n) (ρ : Fin n → ObjectAt laws P) :=
  Eval (· = ·) (memberAt laws P) (fun _ => True) φ ρ

abbrev Name (M : Model) := NameAt (live M)
abbrev nameSetoid (laws : NameLaws M) := nameSetoidAt laws (live M)
abbrev Object (laws : NameLaws M) := ObjectAt laws (live M)
abbrev obj (laws : NameLaws M) := objAt laws (live M)
abbrev member (laws : NameLaws M) := memberAt laws (live M)
abbrev Satisfies (laws : NameLaws M) {n} (φ : HF.Formula n) (ρ : Fin n → Object laws) :=
  SatisfiesAt laws (live M) φ ρ

private theorem map_cons {A B : Type*} (f : A → B) {n} (a : A) (ρ : Fin n → A) :
    f ∘ Fin.cases a ρ = Fin.cases (f a) (f ∘ ρ) := by
  funext k
  exact Fin.cases rfl (fun _ => rfl) k

/-- Quotienting commutes with every pure formula, including unbounded
quantification. Bound variables are lifted one representative at a time. -/
theorem quotient_truth_at (laws : NameLaws M) (P : Raw M → Prop) {n} (φ : HF.Formula n) (ρ : Fin n → NameAt P) :
    SatisfiesAt laws P φ (objAt laws P ∘ ρ) ↔ Eval (eqv M) (mem M) P φ (fun k => (ρ k).val) := by
  induction φ with
  | bot | mem => exact Iff.rfl
  | eq i j => exact ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (nameSetoidAt laws P) (ρ i) (ρ j) h⟩
  | imp p q hp hq => exact imp_congr (hp ρ) (hq ρ)
  | all p ih =>
    have extend (x : NameAt P) := ih (Fin.cases x ρ)
    constructor
    · intro h x hx
      let x' : NameAt P := ⟨x,hx⟩
      have h' := (extend x').mp ((map_cons (objAt laws P) x' ρ).symm ▸ h (objAt laws P x') trivial)
      exact (map_cons Subtype.val x' ρ) ▸ h'
    · intro h q _
      induction q using Quotient.ind with
      | _ x =>
        rw [← map_cons (objAt laws P) x ρ]
        apply (extend x).mpr
        change Eval _ _ _ p (Subtype.val ∘ Fin.cases x ρ)
        rw [map_cons]
        exact h x.val x.property

theorem quotient_truth (laws : NameLaws M) {n} (φ : HF.Formula n) (ρ : Fin n → Name M) :
    Satisfies laws φ (obj laws ∘ ρ) ↔ Eval (eqv M) (mem M) (live M) φ (fun k => (ρ k).val) :=
  quotient_truth_at laws (live M) φ ρ

/-- The partial graph is total from each cut into the next one. Its
functionality law is invariant under changing the input representative. -/
structure GraphLaws (M : Model) : Prop where
  next : ∀ i x, cut M i x → ∃ y, cut M (i+1) y ∧ graphAt M x y
  functional : ∀ {x x' y y'}, eqv M x x' → graphAt M x y → graphAt M x' y' → eqv M y y'
  transfer : ∀ {n} (φ : HF.Formula n) i (ρ τ : Fin n → Raw M),
    Fits (cut M i) ρ → Fits (cut M (i+1)) τ → (∀ k, graphAt M (ρ k) (τ k)) →
    (Eval (eqv M) (mem M) (cut M i) φ ρ ↔ Eval (eqv M) (mem M) (cut M (i+1)) φ τ)

private theorem image_exists (g : GraphLaws M) (x : Name M) :
    ∃ y : Name M, graphAt M x.val y.val := by
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨y,hy,edge⟩ := g.next i x.val hi
  exact ⟨⟨y,i+1,hy⟩,edge⟩

noncomputable def j (laws : NameLaws M) (g : GraphLaws M) : Object laws → Object laws :=
  Quotient.lift (fun x => obj laws (image_exists g x).choose)
    (fun x y h => Quotient.sound (g.functional h (image_exists g x).choose_spec
      (image_exists g y).choose_spec))

theorem j_graph (laws : NameLaws M) (g : GraphLaws M) {x y : Name M}
    (edge : graphAt M x.val y.val) : j laws g (obj laws x) = obj laws y :=
  Quotient.sound (g.functional (laws.equivalence.refl x.val) (image_exists g x).choose_spec edge)

include nested adjacent in

/-- The common graph on the path induces an elementary self-map of the
quotient. Its action on a tuple can be computed in any cut containing it. -/
theorem j_elementary (laws : NameLaws M) (g : GraphLaws M) {n} (φ : HF.Formula n)
    (ρ : Fin n → Object laws) :
    Satisfies laws φ ρ ↔ Satisfies laws φ (j laws g ∘ ρ) := by
  let a (k : Fin n) : Name M := (Quotient.exists_rep (ρ k)).choose
  obtain ⟨i,fit⟩ := commonStage nested (fun k => (a k).val) (fun k => (a k).property)
  let next (k : Fin n) := g.next i (a k).val (fit k)
  let b (k : Fin n) : Name M := ⟨(next k).choose, i+1, (next k).choose_spec.1⟩
  have ha : obj laws ∘ a = ρ := funext fun k => (Quotient.exists_rep (ρ k)).choose_spec
  have hb : obj laws ∘ b = j laws g ∘ ρ := by
    rw [← ha]
    exact funext fun k => (j_graph laws g ((next k).choose_spec.2)).symm
  rw [← hb, ← ha, quotient_truth, quotient_truth]
  exact ((union_agrees nested adjacent i φ _ fit).symm.trans
    (g.transfer φ i _ _ fit (fun k => (next k).choose_spec.1) (fun k => (next k).choose_spec.2))).trans
    (union_agrees nested adjacent (i+1) φ _ (fun k => (next k).choose_spec.1))

private def existsFormula {n} (φ : HF.Formula (n+1)) : HF.Formula n :=
  .imp (.all (.imp φ .bot)) .bot

private theorem exists_spec {A : Type*} (E R : A → A → Prop) (P : A → Prop) {n}
    (φ : HF.Formula (n+1)) (ρ : Fin n → A) :
    Eval E R P (existsFormula φ) ρ ↔ ∃ y, P y ∧ Eval E R P φ (Fin.cases y ρ) := by
  change (¬ ∀ y, P y → ¬ Eval E R P φ (Fin.cases y ρ)) ↔ _
  constructor
  · intro h
    by_contra none
    exact h (fun y hy hit => none ⟨y, hy, hit⟩)
  · exact fun ⟨y,hy,hit⟩ no => no y hy hit

include nested adjacent in

/-- Move a witness into a cutoff chosen from the parameters alone. Only
the single existential formula and its body use the elementary-chain lemma. -/
theorem bounded_witness (laws : NameLaws M) {n} (φ : HF.Formula (n+1)) (ρ : Fin n → Name M)
    {i} (fit : Fits (cut M i) (Subtype.val ∘ ρ))
    (somewhere : ∃ q, Satisfies laws φ (Fin.cases q (obj laws ∘ ρ))) :
    ∃ y : Name M, cut M i y.val ∧ Satisfies laws φ (Fin.cases (obj laws y) (obj laws ∘ ρ)) := by
  obtain ⟨q,hq⟩ := somewhere
  have ex : Satisfies laws (existsFormula φ) (obj laws ∘ ρ) :=
    (exists_spec _ _ _ _ _).mpr ⟨q,trivial,hq⟩
  have small := (union_agrees nested adjacent i (existsFormula φ) _ fit).mpr
    ((quotient_truth laws (existsFormula φ) ρ).mp ex)
  obtain ⟨z,hz,hit⟩ := (exists_spec _ _ _ _ _).mp small
  let y : Name M := ⟨z,i,hz⟩
  refine ⟨y,hz,?_⟩
  rw [← map_cons]
  apply (quotient_truth laws φ (Fin.cases y ρ)).mpr
  change Eval _ _ _ φ (Subtype.val ∘ Fin.cases y ρ)
  rw [map_cons]
  exact (union_agrees nested adjacent i φ _ (Fin.cases hz fit)).mp hit

/-- The sets representing the cutoffs, and the transitivity that puts every
member of an input set in the same cutoff as that set. -/
structure Regions (M : Model) : Prop where
  transitive : ∀ i {x a}, cut M i a → mem M x a → cut M i x
  represented : ∀ i, ∃ b : Name M, ∀ x : Name M, mem M x.val b.val ↔ cut M i x.val

include nested adjacent in

/-- Collection in the actual quotient, for an arbitrary pure formula and
finite parameter tuple. The collecting set is selected before x and its
witness. No choices of witnesses are collected into an object. -/
theorem collection (laws : NameLaws M) (regions : Regions M) {n} (φ : HF.Formula (n+2))
    (a : Object laws) (ρ : Fin n → Object laws)
    (total : ∀ x, member laws x a → ∃ y, Satisfies laws φ (Fin.cases y (Fin.cases x ρ))) :
    ∃ b, ∀ x, member laws x a → ∃ y, member laws y b ∧
      Satisfies laws φ (Fin.cases y (Fin.cases x ρ)) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  let t (k : Fin n) : Name M := (Quotient.exists_rep (ρ k)).choose
  have repr : obj laws ∘ t = ρ := funext fun k => (Quotient.exists_rep (ρ k)).choose_spec
  obtain ⟨i, fit⟩ := commonStage nested (Fin.cases a.val (Subtype.val ∘ t))
    (Fin.cases a.property (fun k => (t k).property))
  obtain ⟨b,hb⟩ := regions.represented i
  refine ⟨obj laws b, ?_⟩
  intro q hx
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  have inCut := regions.transitive i (fit 0) hx
  have inside : Fits (cut M i) (Subtype.val ∘ Fin.cases x t) := by
    rw [map_cons]
    exact Fin.cases inCut (fun k => fit k.succ)
  have pars : obj laws ∘ Fin.cases x t = Fin.cases (obj laws x) ρ := by rw [map_cons, repr]
  obtain ⟨y,hy,hφ⟩ := bounded_witness nested adjacent laws φ (Fin.cases x t) inside
    (pars.symm ▸ total (obj laws x) hx)
  exact ⟨obj laws y,(hb y).mpr hy,pars ▸ hφ⟩

/-- The shift acts nontrivially if neighboring cutoff names are inequivalent.
Both cutoffs belong to the hereditary union by the next path edge. -/
theorem j_moves_cutoff (laws : NameLaws M) (g : GraphLaws M) {T extra}
    (path : PathModel T extra M) (apart : ¬eqv M (point M 0) (point M 1)) :
    ∃ x, j laws g x ≠ x := by
  let a : Name M := ⟨point M 0,1,(path.edges 0).1⟩
  let b : Name M := ⟨point M 1,2,(path.edges 1).1⟩
  refine ⟨obj laws a,fun fixed => apart ?_⟩
  exact Quotient.exact (fixed.symm.trans (j_graph laws g (x := a) (y := b) (path.edges 0).2))

end LaverWA0.HereditaryUnion

/-! Finite, first-order axioms consumed by the hereditary quotient. Each
graph-transfer leaf mentions one pair of cutoffs and one pure formula.
The collection theorem also uses a set whose members are exactly the
names below a cutoff. Class comprehension alone would give only a class. -/
namespace LaverWA0.PathRequirements
open YesMetaZFC.Logic.FirstOrder CutoffCompactness CutoffReflection

private abbrev c {B} (i : Nat) : YesMetaZFC.Logic.FirstOrder.Term language B [] .raw := YesMetaZFC.Logic.FirstOrder.Term.app (σ := language) (.cutoff i) .nil
private abbrev rawTerm (B : SortContext language) := YesMetaZFC.Logic.FirstOrder.Term language B [] .raw
private abbrev eqName {B} (x y : rawTerm B) : Form B := .rel .equivName (.cons x (.cons y .nil))
private abbrev inside {B} (x y : rawTerm B) : Form B := .rel .below (.cons x (.cons y .nil))
private abbrev memberOf {B} (x y : rawTerm B) : Form B := .rel .member (.cons x (.cons y .nil))

/-- Conjoin the graph facts for a tuple; the empty assignment imposes no facts. -/
private def tupleEdges {B} : {n : Nat} → (Fin n → Var B) → (Fin n → Var B) → Form B
  | 0, _, _ => .truth
  | _+1, xs, ys => .conj (graphAtom (xs 0) (ys 0)) (tupleEdges (xs ∘ Fin.succ) (ys ∘ Fin.succ))

private theorem tupleEdges_spec {M B} (η : Env M B []) {n} (xs ys : Fin n → Var B) :
    (tupleEdges xs ys).satisfies η ↔ ∀ k, graphAt M (η.boundVal (xs k)) (η.boundVal (ys k)) := by
  induction n with
  | zero => exact ⟨fun _ k => k.elim0,fun _ => trivial⟩
  | succ n ih =>
    change (_ ∧ _) ↔ _
    rw [ih]
    exact ⟨fun ⟨h,t⟩ => Fin.cases h t,fun f => ⟨f 0,fun k => f k.succ⟩⟩

private def transferOn {n B} (φ : HF.Formula n) (lo hi : Var B) : Form B :=
  let xs := tupleVars B n
  let ys := tupleVars (rawPrefix n B) n
  let xs' := oldVar n ∘ xs
  guarded n lo (guarded n (oldVar n hi) (.imp (tupleEdges xs' ys)
    (.iff (relativize φ (oldVar n (oldVar n lo)) xs') (relativize φ (oldVar n (oldVar n hi)) ys))))

private theorem transferOn_spec {M B n} (η : Env M B []) (φ : HF.Formula n) (lo hi : Var B) :
    (transferOn φ lo hi).satisfies η ↔ ∀ ρ σ : Fin n → Raw M,
      (∀ k, below M (ρ k) (η.boundVal lo)) → (∀ k, below M (σ k) (η.boundVal hi)) →
      (∀ k, graphAt M (ρ k) (σ k)) →
      (Eval (eqv M) (mem M) (fun x => below M x (η.boundVal lo)) φ ρ ↔
       Eval (eqv M) (mem M) (fun x => below M x (η.boundVal hi)) φ σ) := by
  simp only [transferOn, guarded_spec, Formula.satisfies, tupleEdges_spec, relativize_spec,
    Function.comp_apply, oldVar_spec, tupleVars_spec]
  exact ⟨fun h ρ σ hρ => h ρ hρ σ,fun h ρ hρ σ => h ρ σ hρ⟩

def transfer {n} (φ : HF.Formula n) (i : Nat) : Sentence language :=
  .forallE .raw (.forallE .raw (.imp (.equal (.bvar (.there .here)) (c i))
    (.imp (.equal (.bvar .here) (c (i+1))) (transferOn φ (.there .here) .here))))

theorem transfer_spec {M : Model} {n} (φ : HF.Formula n) (i : Nat) :
    (transfer φ i).TrueIn M ↔ ∀ ρ σ : Fin n → Raw M,
      (∀ k, cut M i (ρ k)) → (∀ k, cut M (i+1) (σ k)) → (∀ k, graphAt M (ρ k) (σ k)) →
      (Eval (eqv M) (mem M) (cut M i) φ ρ ↔ Eval (eqv M) (mem M) (cut M (i+1)) φ σ) := by
  change (∀ x y : Raw M, x = point M i → y = point M (i+1) →
    (transferOn φ _ _).satisfies (pairEnv M y x)) ↔ _
  simp only [transferOn_spec]
  exact ⟨fun h => h _ _ rfl rfl,fun h _ _ hx hy => hx ▸ hy ▸ h⟩

/-- The background laws express equivalence of names, extensional use of
membership, single-valuedness of the graph, and its initial fixed region. -/
inductive BackgroundLaw : Background where
  | refl : BackgroundLaw (.forallE .raw (eqName (.bvar .here) (.bvar .here)))
  | symm : BackgroundLaw (.forallE .raw (.forallE .raw
      (.imp (eqName (.bvar .here) (.bvar (.there .here))) (eqName (.bvar (.there .here)) (.bvar .here)))))
  | trans : BackgroundLaw (.forallE .raw (.forallE .raw (.forallE .raw (
      let x := YesMetaZFC.Logic.FirstOrder.Term.bvar (.there (.there .here))
      let y := YesMetaZFC.Logic.FirstOrder.Term.bvar (.there .here)
      let z := YesMetaZFC.Logic.FirstOrder.Term.bvar .here
      .imp (eqName x y) (.imp (eqName y z) (eqName x z))))))
  | congr : BackgroundLaw (.forallE .raw (.forallE .raw (.forallE .raw (.forallE .raw (
      let x := YesMetaZFC.Logic.FirstOrder.Term.bvar (.there (.there (.there .here)))
      let x' := YesMetaZFC.Logic.FirstOrder.Term.bvar (.there (.there .here))
      let y := YesMetaZFC.Logic.FirstOrder.Term.bvar (.there .here)
      let y' := YesMetaZFC.Logic.FirstOrder.Term.bvar .here
      .imp (eqName x x') (.imp (eqName y y') (.iff (memberOf x y) (memberOf x' y'))))))))
  | functional : BackgroundLaw graphCongruence
  | fixes : BackgroundLaw (.forallE .raw (.forallE .raw (.imp (inside (.bvar (.there .here)) (c 0))
      (.imp (graphAtom (.there .here) .here) (eqName (.bvar (.there .here)) (.bvar .here))))))
  | moves : BackgroundLaw (.neg (eqName (c 0) (c 1)))
  | shift {n} (φ : HF.Formula n) : BackgroundLaw (shiftSentence φ)

/-- A represented region at stage i must itself occur in a later cut. Here
the next cut suffices. The membership characterization only needs to hold
on the hereditary union; the displayed axiom gives it on all raw names. -/
inductive StageLaw (i : Nat) : Background where
  | transfer {n} (φ : HF.Formula n) : StageLaw i (transfer φ i)
  | total : StageLaw i (.forallE .raw (.imp (inside (.bvar .here) (c i))
      (.existsE .raw (.conj (inside (.bvar .here) (c (i+1))) (graphAtom (.there .here) .here)))))
  | nested : StageLaw i (.forallE .raw (.imp (inside (.bvar .here) (c i))
      (inside (.bvar .here) (c (i+1)))))
  | transitive : StageLaw i (.forallE .raw (.forallE .raw (.imp (inside (.bvar .here) (c i))
      (.imp (memberOf (.bvar (.there .here)) (.bvar .here)) (inside (.bvar (.there .here)) (c i))))))
  | region : StageLaw i (.existsE .raw (.conj (inside (.bvar .here) (c (i+1))) (.forallE .raw
      (.iff (memberOf (.bvar .here) (.bvar (.there .here))) (inside (.bvar .here) (c i))))))

variable {M : Model} (path : PathModel BackgroundLaw StageLaw M)
open HereditaryUnion (NameLaws GraphLaws Regions Agreement Object obj Satisfies)

include path

end LaverWA0.PathRequirements

/-! Bounded separation with the graph-induced embedding on the hereditary
quotient. Every occurrence of j consumes one further cutoff. A class obtained
by ordinary three-sorted comprehension is intersected with the carrier set. -/
namespace LaverWA0.PathSeparation
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness CutoffReflection
open HereditaryUnion (Name Object obj member j NameLaws GraphLaws)
open Restriction (Bounded assign)

private abbrev RT := Restriction.Term

def depth : RT → Nat
  | .var _ => 0
  | .appJ t => depth t + 1

private def termWidth : RT → Nat
  | .var k => k+1
  | .appJ t => termWidth t

private def width : Bounded → Nat
  | .eq a b | .mem a b => max (termWidth a) (termWidth b)
  | .neg p => width p
  | .conj p q | .disj p q => max (width p) (width q)
  | .exMem _ t p | .allMem _ t p => max (termWidth t) (width p)

variable {M : Model}

/-- A relational evaluation uses actual equality at an input slot. Each
application of j chooses a raw output related by the one graph and verifies
that it belongs to the appropriate next cut. -/
def Value (M : Model) (i : Nat) (ρ : Nat → Raw M) : RT → Raw M → Prop
  | .var k, y => ρ k = y
  | .appJ t, y => ∃ x, Value M i ρ t x ∧ graphAt M x y ∧ cut M (i + depth (.appJ t)) y

private def combine (P Q : Raw M → Prop) (r : Raw M → Raw M → Prop) :=
  ∃ x, P x ∧ ∃ y, Q y ∧ r x y

def Holds (M : Model) (i : Nat) (ρ : Nat → Raw M) : Bounded → Prop
  | .eq a b => combine (Value M i ρ a) (Value M i ρ b) (eqv M)
  | .mem a b => combine (Value M i ρ a) (Value M i ρ b) (mem M)
  | .neg p => ¬ Holds M i ρ p
  | .conj p q => Holds M i ρ p ∧ Holds M i ρ q
  | .disj p q => Holds M i ρ p ∨ Holds M i ρ q
  | .exMem k t p => ∃ y, Value M i ρ t y ∧ ∃ x,
      (cut M (i+depth t) x ∧ mem M x y) ∧ Holds M (i+depth t) (assign ρ k x) p
  | .allMem k t p => ∃ y, Value M i ρ t y ∧ ∀ x,
      (cut M (i+depth t) x ∧ mem M x y) → Holds M (i+depth t) (assign ρ k x) p

private abbrev Expr (B F : SortContext language) := FirstOrder.Term language B F Kind.raw
private abbrev Form (B F : SortContext language) := Formula language B F
private def top {B F} : Expr (.raw :: B) F := .bvar .here
private def wk {B F} (x : Expr B F) : Expr (.raw :: B) F := x.weakenBound Kind.raw
private def inCut {B F} (n : Nat) (x : Expr B F) : Form B F :=
  .rel .below (.cons x (.cons (FirstOrder.Term.app (σ := language) (.cutoff n) .nil) .nil))
private def graph {B F} (x y : Expr B F) : Form B F :=
  .rel .graphAt (.cons (FirstOrder.Term.app (σ := language) .graph .nil) (.cons x (.cons y .nil)))
private def equalName {B F} (x y : Expr B F) : Form B F := .rel .equivName (.cons x (.cons y .nil))
private def isMember {B F} (x y : Expr B F) : Form B F := .rel .member (.cons x (.cons y .nil))

private def valueCode (i : Nat) {B F} (s : Nat → Expr B F) (y : Expr B F) : RT → Form B F
  | .var k => .equal (s k) y
  | .appJ t => .existsE .raw (.conj (valueCode i (wk ∘ s) top t)
    (.conj (graph top (wk y)) (inCut (i + depth (.appJ t)) (wk y))))

private def atomic {B F} (i : Nat) (s : Nat → Expr B F) (t u : RT)
    (r : Expr (.raw::.raw::B) F → Expr (.raw::.raw::B) F → Form (.raw::.raw::B) F) : Form B F :=
  .existsE .raw (.conj (valueCode i (wk ∘ s) top t)
    (.existsE .raw (.conj (valueCode i (wk ∘ wk ∘ s) top u) (r (wk top) top))))

private def bodySlots {B F} (s : Nat → Expr B F) (k : Nat) : Nat → Expr (.raw::.raw::B) F :=
  assign (wk ∘ wk ∘ s) k top

private def code {B F} (i : Nat) (s : Nat → Expr B F) : Bounded → Form B F
  | .eq t u => atomic i s t u equalName
  | .mem t u => atomic i s t u isMember
  | .neg p => .neg (code i s p)
  | .conj p q => .conj (code i s p) (code i s q)
  | .disj p q => .disj (code i s p) (code i s q)
  | .exMem k t p => .existsE .raw (.conj (valueCode i (wk ∘ s) top t)
      (.existsE .raw (.conj (.conj (inCut (i+depth t) top) (isMember top (wk top)))
        (code (i+depth t) (bodySlots s k) p))))
  | .allMem k t p => .existsE .raw (.conj (valueCode i (wk ∘ s) top t)
      (.forallE .raw (.imp (.conj (inCut (i+depth t) top) (isMember top (wk top)))
        (code (i+depth t) (bodySlots s k) p))))

private abbrev read {B F} (η : Env M B F) (s : Nat → Expr B F) := fun k => (s k).eval η

private theorem wk_read {B F} (η : Env M B F) (s : Nat → Expr B F) (x : Raw M) :
    read (η.pushBound x) (wk ∘ s) = read η s :=
  funext fun k => FirstOrder.Term.eval_weakenBound η x (s k)

private theorem body_read {B F} (η : Env M B F) (s : Nat → Expr B F) (k : Nat) (x y : Raw M) :
    read ((η.pushBound (sort := Kind.raw) y).pushBound x) (bodySlots s k) = assign (read η s) k x := by
  funext l
  by_cases h : l=k
  · simp [bodySlots, read, assign, h, top]; rfl
  · simp [bodySlots, read, assign, h, wk, FirstOrder.Term.eval_weakenBound]

private theorem valueCode_spec {B F} (η : Env M B F) (s : Nat → Expr B F) (v : Expr B F) (i : Nat) (t : RT) :
    (valueCode i s v t).satisfies η ↔ Value M i (read η s) t (v.eval η) := by
  induction t generalizing B with
  | var => rfl
  | appJ a ih =>
    apply exists_congr
    intro x
    change ((_ ∧ graphAt M x ((wk v).eval (η.pushBound x)) ∧ cut M _ _) ↔
      (Value M i _ a x ∧ graphAt M x _ ∧ cut M _ _))
    rw [ih (η.pushBound x), wk_read, show (wk v).eval (η.pushBound x) = v.eval η from FirstOrder.Term.eval_weakenBound ..]
    rfl

private theorem code_spec {B F} (η : Env M B F) (s : Nat → Expr B F) (i : Nat) (p : Bounded) :
    (code i s p).satisfies η ↔ Holds M i (read η s) p := by
  induction p generalizing B i with
  | eq a b | mem a b =>
    apply exists_congr
    intro x
    apply and_congr
    · rw [valueCode_spec, wk_read]; rfl
    · apply exists_congr
      intro y
      apply and_congr
      · rw [valueCode_spec, show wk ∘ wk ∘ s = wk ∘ (wk ∘ s) from rfl, wk_read, wk_read]; rfl
      · rfl
  | neg p ih => exact not_congr (ih η s i)
  | conj p q ih jh => exact and_congr (ih η s i) (jh η s i)
  | disj p q ih jh => exact or_congr (ih η s i) (jh η s i)
  | exMem k t p ih | allMem k t p ih =>
    apply exists_congr
    intro y
    apply and_congr
    · rw [valueCode_spec, wk_read]; rfl
    · first | apply exists_congr | apply forall_congr'
      intro x
      first | apply and_congr_right | apply imp_congr_right
      intro _
      exact (ih _ _ _).trans (by rw [body_read])

variable (laws : NameLaws M) (g : GraphLaws M)
variable (nested : ∀ {i j}, i ≤ j → ∀ x, cut M i x → cut M j x)
variable (trans : ∀ i {x a}, cut M i a → mem M x a → cut M i x)

private abbrev rawEnv (ρ : Nat → Name M) (k : Nat) := (ρ k).val

include g in

/-- Every syntactically bounded term has an output in its predicted cut. -/
private theorem value_exists (i) (ρ : Nat → Name M) (fit : ∀ k, cut M i (ρ k).val) (t : RT) :
    ∃ y, Value M i (rawEnv ρ) t y ∧ cut M (i+depth t) y := by
  induction t with
  | var k => exact ⟨(ρ k).val,rfl,fit k⟩
  | appJ t ih =>
    obtain ⟨x,hx,cx⟩ := ih
    obtain ⟨y,cy,hxy⟩ := g.next _ x cx
    exact ⟨y,⟨x,hx,hxy,cy⟩,cy⟩

private theorem value_spec (i) (ρ : Nat → Name M) (fit : ∀ k, cut M i (ρ k).val) (t : RT)
    {y} (hit : Value M i (rawEnv ρ) t y) :
    ∃ h : cut M (i+depth t) y, obj laws ⟨y,i+depth t,h⟩ = t.eval (j laws g) (obj laws ∘ ρ) := by
  induction t generalizing y with
  | var k => obtain rfl : (ρ k).val = y := hit; exact ⟨fit k,rfl⟩
  | appJ t ih =>
    obtain ⟨x,before,edge,cy⟩ := hit
    obtain ⟨cx,e⟩ := ih before
    exact ⟨cy,(HereditaryUnion.j_graph laws g (x := ⟨x,i+depth t,cx⟩) (y := ⟨y,_,cy⟩) edge).symm.trans (congrArg _ e)⟩

private theorem map_assign {X Y : Type*} (f : X → Y) (ρ : Nat → X) (k) (x : X) :
    f ∘ assign ρ k x = assign (f ∘ ρ) k (f x) := by
  funext l; by_cases h : l=k <;> simp [assign,h]

include nested trans in
private theorem holds_spec (i) (ρ : Nat → Name M) (fit : ∀ k, cut M i (ρ k).val) (p : Bounded) :
    Holds M i (rawEnv ρ) p ↔ p.Holds (member laws) (j laws g) (obj laws ∘ ρ) := by
  induction p generalizing i ρ with
  | eq a b | mem a b =>
    obtain ⟨x,vx,cx⟩ := value_exists g i ρ fit a
    obtain ⟨y,vy,cy⟩ := value_exists g i ρ fit b
    constructor
    · rintro ⟨u,hu,v,hv,h⟩
      obtain ⟨cu,eu⟩ := value_spec laws g i ρ fit a hu
      obtain ⟨cv,ev⟩ := value_spec laws g i ρ fit b hv
      simp only [Bounded.Holds, ← eu, ← ev]
      first
      | exact (@Quotient.sound _ (HereditaryUnion.nameSetoid laws) ⟨u,_,cu⟩ ⟨v,_,cv⟩ h)
      | exact (show member laws (obj laws ⟨u,_,cu⟩) (obj laws ⟨v,_,cv⟩) from h)
    · intro h
      refine ⟨x,vx,y,vy,?_⟩
      have left := (value_spec laws g i ρ fit a vx).choose_spec
      have right := (value_spec laws g i ρ fit b vy).choose_spec
      first
      | exact Quotient.exact (left.trans (h.trans right.symm))
      | exact (show member laws (obj laws ⟨x,_,cx⟩) (obj laws ⟨y,_,cy⟩) from left.symm ▸ right.symm ▸ h)
  | neg p ih => exact not_congr (ih i ρ fit)
  | conj p q ih jh => exact and_congr (ih i ρ fit) (jh i ρ fit)
  | disj p q ih jh => exact or_congr (ih i ρ fit) (jh i ρ fit)
  | exMem k t p ih | allMem k t p ih =>
    let b := i + depth t
    obtain ⟨y,vy,cy⟩ := value_exists g i ρ fit t
    have atArg (x : Raw M) (cx : cut M b x) :
        Holds M b (assign (rawEnv ρ) k x) p ↔
        p.Holds (member laws) (j laws g) (assign (obj laws ∘ ρ) k (obj laws ⟨x,b,cx⟩)) := by
      let a : Name M := ⟨x,b,cx⟩
      have good l : cut M b (assign ρ k a l).val := by
        by_cases h : l=k
        · simpa only [assign,if_pos h] using cx
        · simpa only [assign,if_neg h] using nested (Nat.le_add_right i (depth t)) _ (fit l)
      have h := ih b (assign ρ k a) good
      change Holds M b (Subtype.val ∘ assign ρ k a) p ↔ _ at h
      rwa [map_assign, map_assign] at h
    have memVal (x z : Name M) (hit : Value M i (rawEnv ρ) t z.val) :
        mem M x.val z.val ↔ member laws (obj laws x) (t.eval (j laws g) (obj laws ∘ ρ)) := by
      rw [← (value_spec laws g i ρ fit t hit).choose_spec]
      exact Iff.rfl
    first
    | constructor
      · rintro ⟨z,hz,x,⟨cx,hx⟩,ptrue⟩
        obtain ⟨cz,_⟩ := value_spec laws g i ρ fit t hz
        exact ⟨obj laws ⟨x,b,cx⟩,(memVal ⟨x,b,cx⟩ ⟨z,_,cz⟩ hz).mp hx,(atArg x cx).mp ptrue⟩
      · rintro ⟨q,mq,pq⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        have mx := (memVal x ⟨y,b,cy⟩ vy).mpr mq
        have cx := trans b cy mx
        exact ⟨y,vy,x.val,⟨cx,mx⟩,(atArg x.val cx).mpr pq⟩
    | constructor
      · rintro ⟨z,hz,all⟩ q hq
        obtain ⟨cz,_⟩ := value_spec laws g i ρ fit t hz
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        have mx := (memVal x ⟨z,_,cz⟩ hz).mpr hq
        have cx := trans b cz mx
        exact (atArg x.val cx).mp (all x.val ⟨cx,mx⟩)
      · intro h
        refine ⟨y,vy,?_⟩
        rintro x ⟨cx,mx⟩
        exact (atArg x cx).mpr (h (obj laws ⟨x,b,cx⟩) ((memVal ⟨x,b,cx⟩ ⟨y,b,cy⟩ vy).mp mx))

private theorem term_congr {V : Type*} (J : V → V) (t : RT) {ρ τ : Nat → V}
    (same : ∀ k < termWidth t, ρ k = τ k) : t.eval J ρ = t.eval J τ := by
  induction t with
  | var k => exact same k (Nat.lt_succ_self k)
  | appJ _ ih => exact congrArg J (ih same)

private theorem bounded_congr {V : Type*} (E : V → V → Prop) (J : V → V)
    (p : Bounded) {ρ τ : Nat → V} (same : ∀ k < width p, ρ k = τ k) :
    p.Holds E J ρ ↔ p.Holds E J τ := by
  induction p generalizing ρ τ with
  | eq a b | mem a b =>
    dsimp only [width] at same
    simp only [Bounded.Holds, term_congr J a (fun k h => same k (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))),
      term_congr J b (fun k h => same k (Nat.lt_of_lt_of_le h (Nat.le_max_right ..)))]
  | neg p ih => exact not_congr (ih same)
  | conj p q ih jh | disj p q ih jh =>
    have hp := ih (fun k h => same k (Nat.lt_of_lt_of_le h (Nat.le_max_left ..)))
    have hq := jh (fun k h => same k (Nat.lt_of_lt_of_le h (Nat.le_max_right ..)))
    first | exact and_congr hp hq | exact or_congr hp hq
  | exMem k t p ih | allMem k t p ih =>
    dsimp only [width] at same
    have ht := term_congr J t (fun k h => same k (Nat.lt_of_lt_of_le h (Nat.le_max_left ..)))
    simp only [Bounded.Holds,ht]
    first | apply exists_congr | apply forall_congr'
    intro x
    first | apply and_congr_right | apply imp_congr_right
    intro _
    apply ih
    intro l hl
    by_cases e : l=k
    · simp [assign,e]
    · simp only [assign,if_neg e]
      exact same l (Nat.lt_of_lt_of_le hl (Nat.le_max_right ..))

private def freeSorts : Nat → SortContext language
  | 0 => []
  | n+1 => .raw :: freeSorts n
private def freeVar : (n : Nat) → Fin n → Variable (freeSorts n) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun l => .there (freeVar n l))
private def parameters {M : Model} : (n : Nat) → (Fin n → Raw M) → Env M [] (freeSorts n)
  | 0, _ => Env.empty
  | n+1, ρ => by
    change Env M [] (Kind.raw :: freeSorts n)
    exact (parameters (M := M) n (ρ ∘ Fin.succ)).pushFree (sort := Kind.raw) (ρ 0)
private theorem parameters_spec (n : Nat) (ρ : Fin n → Raw M) (l : Fin n) :
    (parameters n ρ).freeVal (freeVar n l) = ρ l := by
  induction n with
  | zero => exact Fin.elim0 l
  | succ n ih => exact Fin.cases rfl (fun m => ih _ m) l

/-- In the class predicate the new free slot is x. Slots outside the finite
support are interpreted as x and never affect the bounded formula. -/
private def slots (n k : Nat) : Expr [] (.raw::freeSorts n) :=
  if k=0 then .fvar .here else if h : k < n then .fvar (.there (freeVar n ⟨k,h⟩)) else .fvar .here

private def values (n : Nat) (ρ : Fin n → Name M) (x : Name M) (k : Nat) : Name M :=
  if k=0 then x else if h : k<n then ρ ⟨k,h⟩ else x

private theorem slots_spec (n : Nat) (ρ : Fin n → Name M) (x : Name M) :
    read ((parameters n (Subtype.val ∘ ρ)).pushFree (sort := Kind.raw) x.val) (slots n) =
      rawEnv (values n ρ x) := by
  funext k
  unfold rawEnv
  by_cases ez : k = 0
  · subst k; simp [slots, values, read]; rfl
  by_cases h : k < n
  · simp only [slots, values, dif_pos h, if_neg ez, read]
    exact parameters_spec n (Subtype.val ∘ ρ) ⟨k,h⟩
  · simp only [slots, values, if_neg ez, dif_neg h, read]; rfl

def belongs (M : Model) (x : Raw M) (C : M.Carrier .cls) :=
  M.relInterp .belongs (.cons x (.cons C .nil))

/-- A finite-stage raw set may be intersected with a class *represented
in the class sort*. The resulting set lies in the next stage. -/
def smallClass (i : Nat) : Sentence language :=
  .forallE .raw (.imp (inCut i top) (.forallE .cls (.existsE .raw (.conj (inCut (i+1) top)
    (.forallE .raw (.iff (isMember top (wk top))
      (.conj (isMember top (.bvar (.there (.there (.there .here)))))
        (.rel .belongs (.cons top (.cons (.bvar (.there (.there .here))) .nil))))))))))

theorem smallClass_spec (M : Model) (i : Nat) :
    (smallClass i).TrueIn M ↔ ∀ a, cut M i a → ∀ C : M.Carrier .cls,
      ∃ b, cut M (i+1) b ∧ ∀ x, mem M x b ↔ mem M x a ∧ belongs M x C := Iff.rfl

/-- Restriction on the quotient uses precisely classes whose truth value is
independent of the name chosen for a member of the carrier. -/
def extensionalSmallClass (i : Nat) : Sentence language :=
  let memberClass {B} (x : Expr B []) (C : FirstOrder.Term language B [] .cls) : Form B [] :=
    .rel .belongs (.cons x (.cons C .nil))
  let y : Expr [.raw,.raw,.cls,.raw] [] := .bvar .here
  let x : Expr [.raw,.raw,.cls,.raw] [] := .bvar (.there .here)
  let C : FirstOrder.Term language [.raw,.raw,.cls,.raw] [] .cls := .bvar (.there (.there .here))
  let a : Expr [.raw,.raw,.cls,.raw] [] := .bvar (.there (.there (.there .here)))
  let respects : Form [.cls,.raw] [] := .forallE .raw (.forallE .raw
    ((isMember x a).imp ((isMember y a).imp ((equalName x y).imp ((memberClass x C).iff (memberClass y C))))))
  .forallE .raw (.imp (inCut i top) (.forallE .cls (respects.imp
    (.existsE .raw (.conj (inCut (i+1) top) (.forallE .raw ((isMember top (wk top)).iff
      ((isMember top (.bvar (.there (.there (.there .here))))).conj
        (memberClass top (.bvar (.there (.there .here))))))))))))

theorem extensionalSmallClass_spec (M : Model) (i : Nat) :
    (extensionalSmallClass i).TrueIn M ↔ ∀ a, cut M i a → ∀ C : M.Carrier .cls,
      (∀ x y, mem M x a → mem M y a → eqv M x y → (belongs M x C ↔ belongs M y C)) →
        ∃ b, cut M (i+1) b ∧ ∀ x, mem M x b ↔ mem M x a ∧ belongs M x C := Iff.rfl

include trans in
private theorem restrictQuotient (i : Nat) (small : (extensionalSmallClass i).TrueIn M)
    (a : Name M) (ha : cut M i a.val) (C : M.Carrier .cls) (P : Object laws → Prop)
    (read : ∀ (x : Name M), mem M x.val a.val → (belongs M x.val C ↔ P (obj laws x))) :
    ∃ b : Object laws, ∀ q, member laws q b ↔ member laws q (obj laws a) ∧ P q := by
  let descend {x} (h : mem M x a.val) : Name M := ⟨x,i,trans i ha h⟩
  have respects (x y) (hx : mem M x a.val) (hy : mem M y a.val) (hxy : eqv M x y) :
      belongs M x C ↔ belongs M y C := by
    have same : obj laws (descend hx) = obj laws (descend hy) := @Quotient.sound _ (HereditaryUnion.nameSetoid laws) _ _ hxy
    exact (read (descend hx) hx).trans ((same ▸ Iff.rfl : P (obj laws (descend hx)) ↔ P (obj laws (descend hy))).trans (read (descend hy) hy).symm)
  obtain ⟨b,hb,all⟩ := (extensionalSmallClass_spec M i).mp small a.val ha C respects
  refine ⟨obj laws ⟨b,i+1,hb⟩,fun q => ?_⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact (all x.val).trans (and_congr_right fun hx => read x hx)

include nested trans in

/-- Δ₀(j)-Separation on the quotient, including bounded formulas with
nested occurrences of j and bounded rebinding of any numerical slot. -/
theorem boundedSeparationExtensional
    (comprehend : ∀ {F} (body : OpenFormula language (.raw::F)), (comprehension body).TrueIn M)
    (small : ∀ i, (extensionalSmallClass i).TrueIn M) :
    Restriction.BoundedSeparation (member laws) (j laws g) := by
  intro p env carrier
  obtain ⟨carrier,rfl⟩ := Quotient.exists_rep carrier
  let r (l : Fin (width p)) : Name M := (Quotient.exists_rep (env l)).choose
  have reps l : obj laws (r l) = env l := (Quotient.exists_rep (env l)).choose_spec
  obtain ⟨i,hi⟩ := HereditaryUnion.commonStage nested (Fin.cases carrier.val (Subtype.val ∘ r))
    (Fin.cases carrier.property (fun l => (r l).property))
  let body := code i (slots (width p)) p
  obtain ⟨C,hC⟩ := classOfFormula body (comprehend body) (parameters (width p) (Subtype.val ∘ r))
  apply restrictQuotient laws trans i (small i) carrier (hi 0) C
  intro x hx
  rw [show belongs M x.val C ↔ _ from hC x.val]
  apply (code_spec _ _ i p).trans
  rw [slots_spec]
  have cx := trans i (hi 0) hx
  have fit k : cut M i (values (width p) r x k).val := by
    by_cases z : k=0
    · simpa only [values,if_pos z] using cx
    by_cases h : k < width p
    · simp only [values,if_neg z,dif_pos h]
      exact hi (Fin.succ ⟨k,h⟩)
    · simpa only [values,if_neg z,dif_neg h] using cx
  apply (holds_spec laws g nested trans i _ fit p).trans
  apply bounded_congr
  intro k hk
  by_cases z : k=0
  · simp [values,assign,z]
  · simpa only [Function.comp_apply,values,if_neg z,dif_pos hk,assign] using reps ⟨k,hk⟩

include nested trans in

private def pureBody {n} (φ : HF.Formula (n+1)) :
    OpenFormula language (Kind.raw :: Kind.raw :: freeSorts n) :=
  let c : Variable (Kind.raw :: Kind.raw :: freeSorts n) Kind.raw := .there .here
  let vs := Fin.cases (Variable.here : Variable (Kind.raw :: Kind.raw :: freeSorts n) Kind.raw)
    (fun l => .there (.there (freeVar n l)))
  (relativize φ c vs).substitute (.map (fun v => .fvar v) VariableSubstitution.empty)

private theorem pureBody_spec {n} (φ : HF.Formula (n+1)) (i : Nat) (ρ : Fin n → Raw M) (x : Raw M) :
    (pureBody φ).satisfies (((parameters n ρ).pushFree (sort := Kind.raw) (point M i)).pushFree x) ↔
      Eval (eqv M) (mem M) (cut M i) φ (Fin.cases x ρ) := by
  rw [pureBody, Formula.satisfies_substitute, relativize_spec]
  apply Iff.of_eq
  apply congrArg (Eval (eqv M) (mem M) (cut M i) φ)
  funext k
  exact Fin.cases rfl (fun l => parameters_spec n ρ l) k

private theorem cons_map {X Y : Type*} (f : X → Y) {n} (ρ : Fin n → X) (x : X) :
    f ∘ Fin.cases x ρ = Fin.cases (f x) (f ∘ ρ) := by
  funext k; exact Fin.cases rfl (fun _ => rfl) k

include nested trans in

/-- Full Separation in the pure membership language. The class formula
relativizes even unbounded pure quantifiers to a cutoff chosen before the
input member is known. The elementary-union theorem supplies its truth. -/
theorem pureSeparationExtensional (adjacent : ∀ i, HereditaryUnion.Agreement M (cut M i) (cut M (i+1)))
    (comprehend : ∀ {F} (body : OpenFormula language (.raw::F)), (comprehension body).TrueIn M)
    (small : ∀ i, (extensionalSmallClass i).TrueIn M)
    {n} (φ : HF.Formula (n+1)) (params : Fin n → Object laws) (carrier : Object laws) :
    ∃ b, ∀ x, member laws x b ↔ member laws x carrier ∧
      HereditaryUnion.Satisfies laws φ (Fin.cases x params) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep carrier
  let r (l : Fin n) : Name M := (Quotient.exists_rep (params l)).choose
  have reps : obj laws ∘ r = params := funext (fun l => (Quotient.exists_rep (params l)).choose_spec)
  obtain ⟨i,hi⟩ := HereditaryUnion.commonStage nested (Fin.cases a.val (Subtype.val ∘ r))
    (Fin.cases a.property (fun l => (r l).property))
  obtain ⟨C,hC⟩ := classOfFormula (pureBody φ) (comprehend _) ((parameters n (Subtype.val ∘ r)).pushFree
    (sort := Kind.raw) (point M i))
  apply restrictQuotient laws trans i (small i) a (hi 0) C
  intro x hx
  apply (hC x.val).trans
  apply (pureBody_spec φ i _ x.val).trans
  have cx : cut M i x.val := trans i (hi 0) hx
  have fit : HereditaryUnion.Fits (cut M i) (Fin.cases x.val (Subtype.val ∘ r)) :=
    Fin.cases cx (fun l => hi l.succ)
  apply (HereditaryUnion.union_agrees nested adjacent i φ _ fit).trans
  have h := (HereditaryUnion.quotient_truth laws φ (Fin.cases x r)).symm
  change Eval _ _ _ φ (Subtype.val ∘ Fin.cases x r) ↔ _ at h
  rwa [cons_map,cons_map,reps] at h


end LaverWA0.PathSeparation

/-! The set-theoretic part of the compactness argument. The path axioms
below are first-order sentences of the intermediate language. A model of
their union supplies the hereditary model used by the countermodel argument.
We use the bounded-Separation formulation of WA₀ (Hamkins, *The Wholeness
Axioms and V=HOD*, pp. 1–2). -/
namespace LaverWA0.HereditaryModel
open YesMetaZFC.Logic.FirstOrder CutoffCompactness CutoffReflection HereditaryUnion
open PathRequirements (BackgroundLaw StageLaw)

/-- Guard all quantifiers of a pure sentence by membership in the first
hereditary region. -/
def atBase (φ : HF.Formula 0) : Sentence language :=
  .forallE .raw (.imp (.equal (.bvar .here) (.app (σ := language) (.cutoff 0) .nil))
    (relativize φ .here Fin.elim0))

theorem atBase_spec (M : Model) (φ : HF.Formula 0) :
    (atBase φ).TrueIn M ↔ Eval (eqv M) (mem M) (cut M 0) φ Fin.elim0 := by
  change (∀ x : Raw M, x = point M 0 →
    (relativize φ .here Fin.elim0).satisfies ((Env.empty (M := M)).pushBound (sort := Kind.raw) x)) ↔ _
  simp only [relativize_spec, forall_eq]
  change Eval _ _ (cut M 0) φ _ ↔ Eval _ _ (cut M 0) φ Fin.elim0
  apply Iff.of_eq
  apply congrArg (Eval (eqv M) (mem M) (cut M 0) φ)
  funext k; exact k.elim0

end LaverWA0.HereditaryModel
