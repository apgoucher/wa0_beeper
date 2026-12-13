import WA0Beeper.Compiler.Compactness

/-! Syntax of the scoped intermediate rules. K is a finite record of
declarations, smallness and graph information; Γ holds ordinary logical
hypotheses. An eigenvariable may appear in a rule's continuation, whereas
the conclusion has the original scope. -/
namespace LaverWA0.ScopeCalculus

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
abbrev Ctx := SortContext language
abbrev Expr (F : Ctx) (s : Kind) := FirstOrder.Term language [] F s
abbrev Raw (F : Ctx) := Expr F .raw
abbrev Cls (F : Ctx) := Expr F .cls
abbrev Form (F : Ctx) := OpenFormula language F
abbrev Desc (F : Ctx) := Formula language [.raw] F
abbrev BinaryDesc (F : Ctx) := Formula language [.raw,.raw] F

def below {F} (x c : Raw F) : Form F := .rel .below (.cons x (.cons c .nil))
def member {F} (x c : Raw F) : Form F := .rel .member (.cons x (.cons c .nil))
def edge {F} (g : Cls F) (x y : Raw F) : Form F := .rel .graphAt (.cons g (.cons x (.cons y .nil)))

/-- The primitive change of sort is available under both logical binders and
free parameters, before the numerical argument has a value. -/
def nu {B F : Ctx} (n : FirstOrder.Term language B F .num) : FirstOrder.Term language B F .raw :=
  .app (σ := language) .numeralName (.cons n .nil)

/-- Strict numerical order in the language with successor and addition. -/
def numLess {F} (m n : Expr F .num) : Form F :=
  ((Formula.equal (.app (σ := language) .add (.cons (m.weakenFree Kind.num)
    (.cons (.app (σ := language) .succ (.cons (.fvar .here) .nil)) .nil))) (n.weakenFree Kind.num)).existsFreeTop Kind.num)

def numeralMembers {F} (x : Raw F) (n : Expr F .num) : Form F :=
  ((Formula.equal (x.weakenFree Kind.num) (nu (.fvar .here))).conj
    (numLess (.fvar .here) (n.weakenFree Kind.num))).existsFreeTop Kind.num

/- Every raw or class parameter of a transport/pull pattern must be
accounted for. Numerical arithmetic is rigid. Special cutoffs and the
distinguished graph cannot be accessed through constants. The term ν(t)
depends only on its numerical argument, which travels unchanged. -/
mutual
  def transparentTerm {B F : Ctx} {s : Kind} : FirstOrder.Term language B F s → Bool
    | .bvar _ | .fvar _ => true
    | .app f args => match f with
      | .graph | .cutoff _ => false
      | _ => transparentArgs args
  def transparentArgs {B F : Ctx} {ss : Ctx} : Arguments language B F ss → Bool
    | .nil => true
    | .cons a rest => transparentTerm a && transparentArgs rest
end

def transparent {B F : Ctx} : Formula language B F → Bool
  | .truth | .falsum => true
  | .rel _ args => transparentArgs args
  | .equal a b => transparentTerm a && transparentTerm b
  | .neg p | .forallE _ p | .existsE _ p => transparent p
  | .conj p q | .disj p q | .imp p q | .iff p q => transparent p && transparent q

abbrev Profile (F : Ctx) := ∀ s ∈ F, s = Kind.raw ∨ s = Kind.num
abbrev Actual (K F : Ctx) := VariableSubstitution language K [] F

inductive Record (F : Ctx) where
  | outer (c : Raw F)
  | pathCut (c : Raw F)
  | declaration (c : Raw F) (body : Desc F)
  | small (x c : Raw F)
  | graph (g : Cls F) (x y : Raw F)
  | total (g : Cls F) (c : Raw F)
  | fixes (g : Cls F) (c : Raw F)
  | registered (c : Raw F) (r : BinaryDesc F)

abbrev Book (F : Ctx) := List (Record F)
abbrev Assumptions (F : Ctx) := List (Form F)

/-- Both declared sets and fresh path nodes can serve as cutoffs. The
separate outer privilege is still required at a pull or collection request. -/
inductive ActiveCut {F} (K : Book F) (c : Raw F) : Prop where
  | declaration {D} (registered : Record.declaration c D ∈ K)
  | outer (registered : Record.outer c ∈ K)
  | path (registered : Record.pathCut c ∈ K)

def Record.rename {F G : Ctx} (r : VariableRenaming F G) : Record F → Record G
  | .outer c => .outer (c.renameFree r)
  | .pathCut c => .pathCut (c.renameFree r)
  | .declaration c p => .declaration (c.renameFree r) (p.renameFree r)
  | .small x c => .small (x.renameFree r) (c.renameFree r)
  | .graph g x y => .graph (g.renameFree r) (x.renameFree r) (y.renameFree r)
  | .total g c => .total (g.renameFree r) (c.renameFree r)
  | .fixes g c => .fixes (g.renameFree r) (c.renameFree r)
  | .registered c r₀ => .registered (c.renameFree r) (r₀.renameFree r)

def liftBook {F} (s : Kind) (K : Book F) : Book (s :: F) :=
  K.map (Record.rename (VariableRenaming.weaken s))
def liftHyps {F} (s : Kind) (Γ : Assumptions F) : Assumptions (s :: F) :=
  Γ.map (fun p => p.weakenFree s)
private abbrev fresh {F s} : Expr (s::F) s := .fvar .here

/-- The descriptor and the registered binary relations have the *old*
parameter scope. Their new record stores the simultaneous weakening. -/
def declare {F} (K : Book F) (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    Book (.raw::F) :=
  .declaration fresh (D.weakenFree Kind.raw) ::
  .small (a.weakenFree Kind.raw) fresh ::
  rs.map (fun R => .registered fresh (R.weakenFree Kind.raw)) ++ liftBook .raw K

def splitScope (F : Ctx) : Nat → Ctx
  | 0 => .cls :: F
  | n+1 => .raw :: splitScope F n

def oldRef {F : Ctx} : (n : Nat) → VariableRenaming F (splitScope F n)
  | 0 => fun i => .there i
  | n+1 => fun i => .there (oldRef n i)

def graphRef (F : Ctx) : (n : Nat) → Variable (splitScope F n) Kind.cls
  | 0 => .here
  | n+1 => .there (graphRef F n)

def cutRef (F : Ctx) : (n : Nat) → Fin n → Variable (splitScope F n) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun k => .there (cutRef F n k))

/-- n+1 fresh path points and a fresh graph. The last target is the old
s. All n+1 edges, finite marks, totality and fixedness share the same g.
A path point receives a path mark. -/
def splitBook {F} (K : Book F) (s : Raw F) (n : Nat) : Book (splitScope F (n+1)) :=
  let r := @oldRef F (n+1)
  let G : Cls (splitScope F (n+1)) := .fvar (graphRef F (n+1))
  let c (k : Fin (n+1)) : Raw (splitScope F (n+1)) := .fvar (cutRef F (n+1) k)
  let dest (k : Fin (n+1)) := if h : k.val+1 < n+1 then c ⟨k.val+1,h⟩ else s.renameFree r
  .fixes G (c 0) :: .total G (c (Fin.last n)) ::
    List.ofFn (fun k => Record.pathCut (c k)) ++
    List.ofFn (fun k => Record.small (c k) (dest k)) ++
    List.ofFn (fun k => Record.graph G (c k) (dest k)) ++ K.map (Record.rename r)

def splitHyps {F} (n : Nat) (Γ : Assumptions F) : Assumptions (splitScope F (n+1)) :=
  Γ.map fun p => p.renameFree (oldRef (n+1))

abbrev applyAt {F} (D : Desc F) (x : Raw F) := D.instantiateTop x
abbrev inst {F A : Ctx} (p : Form A) (σ : Actual A F) := p.substituteFree σ

/-- The ordinary kernel has two kinds of nonlogical leaf. The selected
numerical axioms have only number quantifiers, numerical equality and
arithmetic function symbols. Class comprehension admits every formula of
the three-sorted language with arbitrary parameters. -/
abbrev Arithmetic {B F : Ctx} (a : Formula language B F) :=
  Item1ComparisonEvidence.Supported (· = Kind.num) (fun _ => False) a

inductive WithComprehension (arithmetic : Theory language) : Theory language where
  | number {s : Sentence language} (selected : arithmetic s) (supported : Arithmetic s) :
      WithComprehension arithmetic s
  | classOf {F} (a : Form (.raw :: F)) : WithComprehension arithmetic (comprehension a)

/-- A matched pair of tuples gives an explicit graph edge to every raw
argument. There is one numerical assignment and no free class argument. -/
structure Matched {F A : Ctx} (K : Book F) (G : Cls F) (l r : Actual A F) : Prop where
  profile : Profile A
  sameNat : ∀ (i : Variable A Kind.num), l i = r i
  actualEdge : ∀ (i : Variable A Kind.raw), Record.graph G (l i) (r i) ∈ K

/-- An ambient class has no Localized constructor. Every occurrence of an
actual raw parameter carries the certificate for that precise term and cutoff. -/
inductive Localized {F : Ctx} (K : Book F) (c : Raw F) : {s : Kind} → Expr F s → Prop where
  | number (n : Expr F .num) : Localized K c n
  | marked (x : Raw F) (h : Record.small x c ∈ K) : Localized K c x

abbrev Anchored {F A : Ctx} (K : Book F) (c : Raw F) (σ : Actual A F) :=
  ∀ {s : Kind} (i : Variable A s), Localized K c (σ i)

abbrev pullNext {F A : Ctx} (p : Form (.raw::A)) (σ : Actual A F) :=
  inst p (VariableSubstitution.liftFree Kind.raw σ)

/-- v is the newest bound variable of a registered B(u,v). Opening the
family at u leaves the fresh witness v in the newest free slot; all the
other free parameters retain the declaration's assignment. -/
def atWitness {F} (B : BinaryDesc F) (u : Raw F) : Form (.raw :: F) :=
  B.substitute (.map (VariableSubstitution.cons fresh
    (VariableSubstitution.cons (u.weakenFree Kind.raw) VariableSubstitution.empty))
    (fun old => .fvar (.there old)))

def someWitness {F} (B : BinaryDesc F) (u : Raw F) : Form F :=
  (atWitness B u).existsFreeTop Kind.raw

def smallWitness {F} (c : Raw F) (B : BinaryDesc F) (u : Raw F) : Form F :=
  ((below fresh (c.weakenFree Kind.raw)).conj (atWitness B u)).existsFreeTop Kind.raw

def collectSequent {F} (c : Raw F) (B : BinaryDesc F) (u : Raw F) : Form F :=
  ((below u c).conj (someWitness B u)).imp (smallWitness c B u)

/-- Each split installs a totality record for its own key; entering a
binder renames this record together with the rest of the path. -/
def ActiveKey {F : Ctx} (K : Book F) (g : Cls F) := ∃ c, Record.total g c ∈ K

theorem ActiveKey.lift {F : Ctx} {K : Book F} {g : Cls F} (h : ActiveKey K g) (s : Kind) :
    ActiveKey (liftBook s K) (g.weakenFree s) := by
  obtain ⟨c,found⟩ := h
  refine ⟨c.weakenFree s,?_⟩
  exact List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken s)) found

theorem ActiveKey.cons {F : Ctx} {K : Book F} {g : Cls F} (h : ActiveKey K g) (r : Record F) :
    ActiveKey (r :: K) g := by
  obtain ⟨c,found⟩ := h
  exact ⟨c,.tail _ found⟩

theorem ActiveKey.split {F : Ctx} (K : Book F) (s : Raw F) (n : Nat) :
    ActiveKey (splitBook K s n) (.fvar (graphRef F (n+1))) :=
  ⟨.fvar (cutRef F (n+1) (Fin.last n)),.tail _ (.head _)⟩

inductive Proof (T : Theory language) : {F : Ctx} → Book F → Assumptions F → Form F → Type where
  | kernel {F K Γ p} (d : HilbertDerivation T F p) : Proof T K Γ p
  | hypothesis {F K Γ} {p : Form F} (h : p ∈ Γ) : Proof T K Γ p
  | andI {F K Γ} {p q : Form F} (left : Proof T K Γ p) (right : Proof T K Γ q) :
      Proof T K Γ (.conj p q)
  | andL {F K Γ} {p q : Form F} (d : Proof T K Γ (.conj p q)) : Proof T K Γ p
  | andR {F K Γ} {p q : Form F} (d : Proof T K Γ (.conj p q)) : Proof T K Γ q
  | iffI {F K Γ} {p q : Form F} (left : Proof T K Γ (.imp p q))
      (right : Proof T K Γ (.imp q p)) : Proof T K Γ (.iff p q)
  | iffL {F K Γ} {p q : Form F} (d : Proof T K Γ (.iff p q)) : Proof T K Γ (.imp p q)
  | iffR {F K Γ} {p q : Form F} (d : Proof T K Γ (.iff p q)) : Proof T K Γ (.imp q p)
  | impI {F K Γ} {p q : Form F} (d : Proof T K (p::Γ) q) : Proof T K Γ (.imp p q)
  | impE {F K Γ} {p q : Form F} (f : Proof T K Γ (.imp p q)) (a : Proof T K Γ p) : Proof T K Γ q
  | allI {F s} {K : Book F} {Γ p}
      (d : Proof T (liftBook s K) (liftHyps s Γ) p) : Proof T K Γ (p.forallFreeTop s)
  | allE {F s} {K : Book F} {Γ} {p : Form (s::F)}
      (d : Proof T K Γ (p.forallFreeTop s)) (x : Expr F s) : Proof T K Γ (p.instantiateFreeTop x)
  | existsI {F s} {K : Book F} {Γ} {p : Form (s::F)}
      (x : Expr F s) (d : Proof T K Γ (p.instantiateFreeTop x)) : Proof T K Γ (p.existsFreeTop s)
  | existsE {F s} {K : Book F} {Γ q} {p : Form (s::F)}
      (d : Proof T K Γ (p.existsFreeTop s))
      (body : Proof T (liftBook s K) (p :: liftHyps s Γ) (q.weakenFree s)) : Proof T K Γ q
  | small {F} {K : Book F} {Γ x c} (h : Record.small x c ∈ K) : Proof T K Γ (below x c)
  | nuMembers {F} {K : Book F} {Γ} (x : Raw F) (n : Expr F .num) :
      Proof T K Γ (.iff (member x (nu n)) (numeralMembers x n))
  | nuInjective {F} {K : Book F} {Γ} (m n : Expr F .num) :
      Proof T K Γ (.iff (.equal (nu m) (nu n)) (.equal m n))
  | withNuSmall {F} {K : Book F} {Γ q c} (cut : ActiveCut K c) (n : Expr F .num)
      (body : Proof T (.small (nu n) c :: K) Γ q) : Proof T K Γ q
  | graph {F} {K : Book F} {Γ g x y} (h : Record.graph g x y ∈ K) : Proof T K Γ (edge g x y)
  | descriptor {F} {K : Book F} {Γ c D} (h : Record.declaration c D ∈ K) (u : Raw F) :
      Proof T K Γ (.iff (member u c) (.conj (below u c) (applyAt D u)))
  | outer {F} {K : Book F} {Γ q} (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F))
      (body : Proof T (.outer fresh :: declare K a D rs) (liftHyps .raw Γ) (q.weakenFree Kind.raw)) :
      Proof T K Γ q
  | nested {F} {K : Book F} {Γ q a c} {D₀ : Desc F}
      (declared : Record.declaration c D₀ ∈ K) (paid : Record.small a c ∈ K) (D : Desc F)
      (rs : List (BinaryDesc F))
      (body : Proof T (.small fresh (c.weakenFree Kind.raw) :: declare K a D rs)
        (liftHyps .raw Γ) (q.weakenFree Kind.raw)) : Proof T K Γ q
  /-- The caller has already supplied the witness and its evidence. The
  child runs with a localized witness in a fresh raw slot. -/
  | pull {F A} {K : Book F} {Γ q c} (outer : Record.outer c ∈ K)
      (p : Form (.raw :: A)) (visible : transparent p = true)
      (σ : Actual A F) (anchor : Anchored K c σ) (w : Raw F)
      (given : inst p (VariableSubstitution.cons w σ) ∈ Γ)
      (body : Proof T (.small fresh (c.weakenFree Kind.raw) :: liftBook .raw K)
        (pullNext p σ :: liftHyps .raw Γ) (q.weakenFree Kind.raw)) : Proof T K Γ q
  | collect {F} {K : Book F} {Γ c B} (outer : Record.outer c ∈ K)
      (registered : Record.registered c B ∈ K) (u : Raw F) : Proof T K Γ (collectSequent c B u)
  | split {F} {K : Book F} {Γ q s t} (lo : Record.outer s ∈ K) (hi : Record.outer t ∈ K)
      (lt : Record.small s t ∈ K) (n : Nat)
      (body : Proof T (splitBook K s n) (splitHyps n Γ) (q.renameFree (oldRef (n+1)))) : Proof T K Γ q
  | graphTotal {F} {K : Book F} {Γ q g c x}
      (total : Record.total g c ∈ K) (small : Record.small x c ∈ K)
      (body : Proof T (.graph (g.weakenFree Kind.raw) (x.weakenFree Kind.raw) fresh :: liftBook .raw K)
        (liftHyps .raw Γ) (q.weakenFree Kind.raw)) : Proof T K Γ q
  | withFixedEdge {F} {K : Book F} {Γ q g c x} (fixes : Record.fixes g c ∈ K)
      (small : Record.small x c ∈ K)
      (body : Proof T (.graph g x x :: K) Γ q) : Proof T K Γ q
  | fixed {F} {K : Book F} {Γ g c x y} (fixes : Record.fixes g c ∈ K)
      (small : Record.small x c ∈ K) (recorded : Record.graph g x y ∈ K) :
      Proof T K Γ (.equal x y)
  | move {F A} {K : Book F} {Γ g} (p : Form A) (visible : transparent p = true)
      (l r : Actual A F) (aligned : Matched K g l r) :
      Proof T K Γ (.iff (inst p l) (inst p r))
  | takeEdge {F} {K : Book F} {Γ g x y q} (key : ActiveKey K g) (token : edge g x y ∈ Γ)
      (child : Proof T (.graph g x y :: K) Γ q) : Proof T K Γ q
  /-- A proved smallness comparison is available as a scope mark in the child.
  Operations requiring a declaration check that requirement at their own use site. -/
  | remember {F} {K : Book F} {Γ x c q} (given : below x c ∈ Γ)
      (child : Proof T (.small x c :: K) Γ q) : Proof T K Γ q
  /-- Membership in a raw name carries the strict bound of that name. -/
  | rawSmall {F} {K : Book F} {Γ} (u a : Raw F) :
      Proof T K Γ ((member u a).imp (below u a))
  | belowTrans {F} {K : Book F} {Γ} (u a c : Raw F) :
      Proof T K Γ ((below u a).imp ((below a c).imp (below u c)))

/-- A scoped derivation over the chosen numerical axioms and full class
comprehension. Proof remains available for metatheorems uniform in a kernel. -/
abbrev Judgment (arithmetic : Theory language) {F : Ctx} (K : Book F) (Γ : Assumptions F) (p : Form F) :=
  Proof (WithComprehension arithmetic) K Γ p

/-- Introduce an existential in an eigenvariable scope by sending the
newest reference itself to the standard logical existential-introduction
axiom. -/
def existsNewest {F s T} {K : Book (s::F)} {Γ} {p : Form (s::F)} (h : Proof T K Γ p) :
    Proof T K Γ ((p.existsFreeTop s).weakenFree s) := by
  let ax := HilbertBaseAxiom.exists_introduction s (p.abstractFreeTop.weakenFree s) (FreshVariable.newest s)
  apply Proof.impE (p := p) _ h
  simpa [FreshVariable.newest,Formula.existsFreeTop] using (Proof.kernel (K := K) (Γ := Γ)
    (HilbertDerivation.logical_axiom (T := T) ax))

end LaverWA0.ScopeCalculus

/-! Derive relativised formula transfer from the scoped move rule. The cutoff
and each raw parameter have their own formal slot in the moved pattern. -/
namespace LaverWA0.ScopeTransfer
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness (Kind language Model)
open ScopeCalculus (Ctx Form Actual Record Book Proof transparent transparentArgs transparentTerm Matched)

def slots : Nat → Ctx
  | 0 => []
  | n+1 => .raw :: slots n

def slot : (n : Nat) → Fin n → Variable (slots n) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun i => .there (slot n i))

def actuals {F : Ctx} : (n : Nat) → (Fin n → ScopeCalculus.Raw F) → Actual (slots n) F
  | 0, _ => fun v => nomatch v
  | n+1, x => VariableSubstitution.cons (x 0) (actuals n (x ∘ Fin.succ))

theorem lookup {F} (n) (x : Fin n → ScopeCalculus.Raw F) (i : Fin n) :
    actuals n x (slot n i) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih _ j) i

theorem matched {F} (K : Book F) (g : ScopeCalculus.Cls F) (n : Nat)
    (l r : Fin n → ScopeCalculus.Raw F) (edge : ∀ k, Record.graph g (l k) (r k) ∈ K) :
    Matched K g (actuals n l) (actuals n r) := by
  induction n with
  | zero =>
    constructor
    · intro s h; cases h
    · intro v; cases v
    · intro v; cases v
  | succ n ih =>
    have tail := ih (l ∘ Fin.succ) (r ∘ Fin.succ) (fun k => edge k.succ)
    constructor
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl rfl
      · exact tail.profile _ hs
    · intro v; cases v with | there v => exact tail.sameNat v
    · intro v; cases v with
      | here => exact edge 0
      | there v => exact tail.actualEdge v

end LaverWA0.ScopeTransfer

/-! Countable closure under the pull and registered collection witnesses of
a fixed three-sorted structure. A registered relation retains its original
assignment, including all its class parameters. -/
namespace LaverWA0.WitnessClosure
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.Automation.SyntaxNatCoding
open CutoffCompactness (Kind Model language coding)
open ScopeCalculus (Ctx Form BinaryDesc)
open Set

abbrev Raw (M : Model) := M.Carrier Kind.raw

structure Registration (M : Model) where
  scope : Ctx
  body : BinaryDesc scope
  saved : Env M [] scope

def Registration.Holds {M : Model} (r : Registration M) (u v : Raw M) : Prop :=
  r.body.satisfies ((r.saved.pushBound (sort := Kind.raw) u).pushBound (sort := Kind.raw) v)

open ScopeCalculus (Actual Anchored inst pullNext atWitness someWitness)

private abbrev valuation {M F A} (η : Env M [] F) (σ : Actual A F) := η.pullback (Substitution.free_map σ)

theorem pullNext_spec {M : Model} {F A} (η : Env M [] F) (p : Form (.raw::A))
    (σ : Actual A F) (v : Raw M) :
    (pullNext p σ).satisfies (η.pushFree (sort := Kind.raw) v) ↔
      p.satisfies ((valuation η σ).pushFree (sort := Kind.raw) v) := by
  apply (Formula.satisfies_substituteFree _ _ p).trans
  apply Iff.of_eq; apply congrArg (fun e => p.satisfies e); apply Env.ext
  · intro _ i; cases i
  · intro _ i; cases i with
    | here => rfl
    | there i => exact Term.eval_weakenFree η v (σ i)

theorem atWitness_spec {M : Model} {F} (η : Env M [] F) (r : BinaryDesc F)
    (u : ScopeCalculus.Raw F) (v : Raw M) :
    (atWitness r u).satisfies (η.pushFree (sort := Kind.raw) v) ↔
      (Registration.mk F r η).Holds (u.eval η) v := by
  apply (Formula.satisfies_substitute _ _ r).trans
  apply Iff.of_eq; apply congrArg (fun e => r.satisfies e); apply Env.ext
  · intro _ i
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => exact Term.eval_weakenFree η v u
      | there i => cases i
  · intro _ i; rfl

/-- A registered relation keeps the values of *all* its old parameters
when a caller brings its input from a larger scope. -/
theorem Registration.rename_holds {M : Model} {F G : Ctx} (B : BinaryDesc F)
    (saved : Env M [] F) (now : Env M [] G) (r : VariableRenaming F G)
    (kept : ∀ {s} (i : Variable F s), now.freeVal (r i) = saved.freeVal i)
    (u v : Raw M) :
    (Registration.mk G (B.renameFree r) now).Holds u v ↔
      (Registration.mk F B saved).Holds u v := by
  apply (Formula.satisfies_rename ((now.pushBound (sort := Kind.raw) u).pushBound (sort := Kind.raw) v)
    (Renaming.free r) B).trans
  apply Iff.of_eq
  apply congrArg (fun e => B.satisfies e)
  apply Env.ext
  · intro _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there z => cases z
  · intro _ i; exact kept i

end LaverWA0.WitnessClosure

/-! Ordinary Collection as an object-language implication. The declaration
is made once for the input set; its registered relation retains the old
parameter assignment, which may include classes. -/
namespace LaverWA0.ScopeCollection

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

/-- Pure first-order logic supplies the variable-management steps after the
scoped rules have produced their premises. Specialising a universal closure
at its own newest variable recovers the original open formula. -/
noncomputable def logicOver {F T} (p : Form F)
    (valid : ∀ (M : Model), Theory.Models M T → ∀ η : Env M [] F, p.satisfies η) :
    HilbertDerivation T F p := by
  induction F with
  | nil => exact derive fun M h => valid M h Env.empty
  | cons s F ih =>
    let body := p.forallFreeTop s
    have d : HilbertDerivation T F body := ih body fun M h η =>
      (Formula.satisfies_forallFreeTop η p).mpr fun x => valid M h (η.pushFree x)
    have w : HilbertDerivation T (s::F) (body.weakenFree s) := by
      exact HilbertDerivation.castFormula (Formula.substituteMapped_of_renaming _ body)
        (.free_substitution (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) d)
    have ax := HilbertBaseAxiom.forall_specialization s (p.abstractFreeTop.weakenFree s) (FreshVariable.newest s)
    simp only [body, Formula.forallFreeTop, Formula.weakenFree_forallE] at w
    simpa [FreshVariable.newest] using (HilbertDerivation.modus_ponens w (.logical_axiom ax))

noncomputable def logic {F T} (p : Form F) (valid : ∀ (M : Model) (η : Env M [] F), p.satisfies η) :
    HilbertDerivation T F p :=
  logicOver p fun M _ η => valid M η

end LaverWA0.ScopeCollection

/-! Transport a unary formula backwards along the actual graph in a split scope. -/
namespace LaverWA0.ScopePath

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

/-- The last node is the original cutoff s, following the n+1 new eigenvariables. -/
def node {F : Ctx} (s : Raw F) (n : Nat) (i : Fin (n+2)) : Raw (splitScope F (n+1)) :=
  if h : i.val < n+1 then .fvar (cutRef F (n+1) ⟨i.val,h⟩) else s.renameFree (oldRef (n+1))

theorem recorded {F : Ctx} (K : Book F) (s : Raw F) (n : Nat) (i : Fin (n+1)) :
    Record.graph (.fvar (graphRef F (n+1))) (node s n i.castSucc) (node s n i.succ) ∈ splitBook K s n := by
  simp only [splitBook, List.mem_cons, List.mem_append, List.mem_ofFn]
  simp only [node, Fin.val_castSucc, Fin.val_succ, dif_pos i.isLt]
  exact Or.inl (Or.inr ⟨i,rfl⟩)

private abbrev actual {F : Ctx} (x : Raw F) : Actual [Kind.raw] F :=
  VariableSubstitution.cons x VariableSubstitution.empty

abbrev atNode {F : Ctx} (W : Form [Kind.raw]) (x : Raw F) := inst W (actual x)

private def moveBack {F T} {K : Book F} {Γ : Assumptions F} {g x y}
    (edge : Record.graph g x y ∈ K) (W : Form [Kind.raw]) (visible : transparent W = true)
    (atTarget : Proof T K Γ (atNode W y)) : Proof T K Γ (atNode W x) := by
  refine .impE (.iffR (.move W visible (actual x) (actual y) (g := g) ?_)) atTarget
  constructor
  · intro s h
    exact .inl (List.mem_singleton.mp h)
  · intro v
    cases v with | there v => cases v
  · intro v
    cases v with
    | here => exact edge
    | there v => cases v

/-- Every step uses the converse of move with the very same split graph.
The terminal step works also for n=0, when there is only the edge c₀ → s. -/
def transport {F T} (K : Book F) (s : Raw F) (n : Nat) {Γ}
    (W : Form [Kind.raw]) (visible : transparent W = true)
    (atTerminal : Proof T (splitBook K s n) Γ (atNode W (s.renameFree (oldRef (n+1)))))
    (i : Fin (n+2)) : Proof T (splitBook K s n) Γ (atNode W (node s n i)) := by
  apply Fin.reverseInduction (motive := fun j => Proof T (splitBook K s n) Γ (atNode W (node s n j))) _ _ i
  · simpa [node] using atTerminal
  · intro j atNext
    exact moveBack (recorded K s n j) W visible atNext

end LaverWA0.ScopePath

/-! Raw numeral names under arbitrary assignments. A numerical name in the
finite-table evaluator carries the integer itself and uses no table positions. -/
namespace LaverWA0.ScopeNumerals
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

/-- Callers can use the ordinary mark-based operations, including fixedness
and localisation, directly inside this scope. -/
def nuSmall {F T} {K : Book F} {c : Raw F} (current : ActiveCut K c)
    (Γ : Assumptions F) (n : Expr F .num) : Proof T K Γ (below (nu n) c) :=
  .withNuSmall current n (.small (List.Mem.head _))

/-- The less-than formula has its internal arithmetic meaning even in a
Henkin model whose number sort is nonstandard. -/
def Less (M : Model) (m n : M.Carrier .num) : Prop :=
  ∃ k : M.Carrier .num, M.funcInterp .add (.cons m
    (.cons (M.funcInterp .succ (.cons k .nil)) .nil)) = n

theorem less_spec {M : Model} {F} (η : Env M [] F) (m n : Expr F .num) :
    (numLess m n).satisfies η ↔ Less M (m.eval η) (n.eval η) := by
  apply (Formula.satisfies_existsFreeTop η _).trans
  apply exists_congr
  intro k
  change (M.funcInterp .add (.cons ((m.weakenFree Kind.num).eval (η.pushFree k))
    (.cons (M.funcInterp .succ (.cons k .nil)) .nil)) = (n.weakenFree Kind.num).eval (η.pushFree k)) ↔ _
  simp only [Term.eval_weakenFree]

theorem members_spec {M : Model} {F} (η : Env M [] F) (x : Raw F) (n : Expr F .num) :
    (numeralMembers x n).satisfies η ↔ ∃ m : M.Carrier .num,
      x.eval η = M.funcInterp .numeralName (.cons m .nil) ∧ Less M m (n.eval η) := by
  apply (Formula.satisfies_existsFreeTop η _).trans
  apply exists_congr
  intro m
  apply and_congr
  · change ((x.weakenFree Kind.num).eval (η.pushFree m) = _) ↔ _
    rw [Term.eval_weakenFree]
    rfl
  · exact (less_spec (η.pushFree m) _ _).trans (by rw [Term.eval_weakenFree]; rfl)


end LaverWA0.ScopeNumerals

/-! Numerical PA in the scoped source. Its induction instances have only
number parameters and numerical arithmetic subformulas. Standardness of the
number sort is used in the finite-table validation, after the proof is fixed. -/
namespace LaverWA0.ScopeArithmetic
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

private abbrev Num (B F : Ctx) := FirstOrder.Term language B F .num
private abbrev zero {B F} : Num B F := .app (σ := language) .zero .nil
private abbrev succ {B F} (x : Num B F) : Num B F := .app (σ := language) .succ (.cons x .nil)
private abbrev add {B F} (x y : Num B F) : Num B F :=
  .app (σ := language) .add (.cons x (.cons y .nil))
private abbrev mul {B F} (x y : Num B F) : Num B F :=
  .app (σ := language) .mul (.cons x (.cons y .nil))
private abbrev x {B F} : Num (.num::B) F := .bvar .here
private abbrev y {B F} : Num (.num::.num::B) F := .bvar (.there .here)
private abbrev allN {B F} (p : Formula language (.num::B) F) : Formula language B F := .forallE .num p

private def stepSub {F} : Substitution language [.num] F [.num] F :=
  .map (VariableSubstitution.cons (succ x) VariableSubstitution.empty) VariableSubstitution.freeId

def inductionFormula {F} (p : Formula language [.num] F) : Form F :=
  ((p.instantiateTop zero).conj (allN (p.imp (p.substitute stepSub)))).imp (allN p)

inductive PA : Theory language where
  | nonzero : PA (allN (.neg (.equal (succ x) zero)))
  | injective : PA (allN (allN ((Formula.equal (succ y) (succ x)).imp (.equal y x))))
  | predecessor : PA (allN ((Formula.equal x zero).disj (.existsE .num (.equal y (succ x)))))
  | addZero : PA (allN (.equal (add x zero) x))
  | addSucc : PA (allN (allN (.equal (add y (succ x)) (succ (add y x)))))
  | mulZero : PA (allN (.equal (mul x zero) zero))
  | mulSucc : PA (allN (allN (.equal (mul y (succ x)) (add (mul y x) y))))
  | induction {F} (p : Formula language [.num] F) (parameters : ∀ s ∈ F, s = Kind.num)
      (arithmetic : Arithmetic p) : PA (Metatheory.Formula.forall_close (inductionFormula p))

private theorem substArith {B F C G : Ctx} (p : Formula language B F)
    (b : VariableSubstitution language B C G) (f : VariableSubstitution language F C G) :
    Arithmetic (p.substituteMapped b f) ↔ Arithmetic p := by
  induction p generalizing C G with
  | truth | falsum | rel | equal => exact Iff.rfl
  | neg _ ih => exact ih _ _
  | imp _ _ ih jh | iff _ _ ih jh | conj _ _ ih jh | disj _ _ ih jh =>
      exact and_congr (ih _ _) (jh _ _)
  | forallE _ _ ih | existsE _ _ ih => exact and_congr Iff.rfl (ih _ _)

private theorem allArith {F} {p : Form (.num::F)} (h : Arithmetic p) :
    Arithmetic (p.forallFreeTop .num) :=
  ⟨rfl,(substArith p _ _).mpr h⟩

private theorem closeArith {F} (p : Form F) (params : ∀ s ∈ F, s = Kind.num)
    (h : Arithmetic p) : Arithmetic (Metatheory.Formula.forall_close p) := by
  induction F with
  | nil => exact h
  | cons s F ih =>
    obtain rfl := params s (List.Mem.head _)
    exact ih _ (fun t ht => params t (.tail _ ht)) (allArith h)

/-- Every numerical PA schema enters the exact arithmetic interface of
the ordinary kernel, including the closure of each induction instance. -/
theorem supported {p} (h : PA p) : Arithmetic p := by
  cases h with
  | induction p ps ar =>
    apply closeArith _ ps
    exact ⟨⟨(substArith p _ _).mpr ar,⟨rfl,ar,(substArith p _ _).mpr ar⟩⟩,rfl,ar⟩
  | _ => repeat' first | exact rfl | apply And.intro

theorem numberLeaf {p} (h : PA p) : WithComprehension PA p := .number h (supported h)

private theorem closeTrue {M : Model} {F} (p : Form F) (h : ∀ η : Env M [] F, p.satisfies η) :
    (Metatheory.Formula.forall_close p).TrueIn M := by
  induction F with
  | nil => exact h Env.empty
  | cons s F ih =>
    exact ih _ fun η => (Formula.satisfies_forallFreeTop η p).mpr fun n => h (η.pushFree n)

/-- Induction is valid whenever iteration of zero and successor covers the
number sort, independently of the other two sorts and their relations. -/
theorem induction_standard {M : Model} (v : Nat → M.Carrier .num)
    (onto : Function.Surjective v) (start : v 0 = M.funcInterp .zero .nil)
    (advance : ∀ n, v (n+1) = M.funcInterp .succ (.cons (v n) .nil))
    {F} (p : Formula language [.num] F) :
    (Metatheory.Formula.forall_close (inductionFormula p)).TrueIn M := by
  apply closeTrue
  rintro η ⟨base,step⟩ x
  obtain ⟨n,rfl⟩ := onto x
  induction n with
  | zero => rw [start]; exact (Formula.satisfies_instantiateTop η zero p).mp base
  | succ n ih =>
    have next := (Formula.satisfies_substitute (@Env.pushBound language M [] F .num η (v n)) stepSub p).mp (step _ ih)
    have same : (@Env.pushBound language M [] F .num η (v n)).pullback stepSub =
        @Env.pushBound language M [] F .num η (v (n+1)) := by
      apply Env.ext
      · intro _ i; cases i with
        | here => exact (advance n).symm
        | there i => cases i
      · intro _ _; rfl
    exact same ▸ next


end LaverWA0.ScopeArithmetic
