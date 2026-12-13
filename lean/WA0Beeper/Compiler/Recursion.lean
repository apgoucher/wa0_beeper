import WA0Beeper.Compiler.Edges

/-! A graph for each arithmetic operation at an arbitrary internal number.
The declaration filters literal Kuratowski pairs. Its numerical pull law
makes at least one representative for every index available to pack. -/
namespace LaverWA0.RawRecursionGraphs
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawRequest

inductive Operation | add | mul
private abbrev RT (B F : Ctx) := FirstOrder.Term language B F .raw
private abbrev NT (B F : Ctx) := FirstOrder.Term language B F .num
private abbrev wk {B F s t} (v : FirstOrder.Term language B F s) := v.weakenBound t
private abbrev top {B F s} : FirstOrder.Term language (s::B) F s := .bvar .here
private abbrev elt {B F} (a b : RT B F) : Formula language B F := .rel .member (.cons a (.cons b .nil))
private def opTerm {B F} (op : Operation) (a i : NT B F) : NT B F :=
  match op with
  | .add => .app (σ := language) .add (.cons a (.cons i .nil))
  | .mul => .app (σ := language) .mul (.cons a (.cons i .nil))
def value (M : Model) (op : Operation) (a i : M.Carrier .num) : M.Carrier .num :=
  match op with
  | .add => M.funcInterp .add (.cons a (.cons i .nil))
  | .mul => M.funcInterp .mul (.cons a (.cons i .nil))
abbrev name (M : Model) (i : M.Carrier .num) := M.funcInterp .numeralName (.cons i .nil)
private def pair {B F} (x y p : RT B F) : Formula language B F :=
  .forallE .raw ((elt top (wk p)).iff ((Formula.equal top (wk x)).disj (.equal top (wk y))))
abbrev Double (M : Model) (x y p : M.Carrier .raw) := ∀ u, CutoffReflection.mem M u p ↔ u = x ∨ u = y
def Ordered (M : Model) (x y p : M.Carrier .raw) :=
  ∃ s t, Double M x x s ∧ Double M x y t ∧ Double M s t p

private def ordered {B F} (x y p : RT B F) : Formula language B F :=
  .existsE .raw (.existsE .raw ((pair (wk (wk x)) (wk (wk x)) (.bvar (.there .here))).conj
    ((pair (wk (wk x)) (wk (wk y)) top).conj (pair (.bvar (.there .here)) top (wk (wk p))))))
private def template {B F} (op : Operation) (a i : NT B F) (z : RT B F) :=
  ordered (nu i) (nu (opTerm op a i)) z

private theorem pairSpec {M B F} (η : Env M B F) (x y p : RT B F) :
    (pair x y p).satisfies η ↔ Double M (x.eval η) (y.eval η) (p.eval η) := by
  unfold pair Double
  apply forall_congr'; intro u
  change ((CutoffReflection.mem M u ((wk p).eval (η.pushBound u))) ↔
    u = (wk x).eval (η.pushBound u) ∨ u = (wk y).eval (η.pushBound u)) ↔ _
  simp only [wk,FirstOrder.Term.eval_weakenBound]

private theorem orderedSpec {M B F} (η : Env M B F) (x y p : RT B F) :
    (ordered x y p).satisfies η ↔ Ordered M (x.eval η) (y.eval η) (p.eval η) := by
  unfold ordered Ordered
  apply exists_congr; intro s
  apply exists_congr; intro t
  change (_ ∧ _ ∧ _) ↔ _
  simp only [pairSpec,wk,FirstOrder.Term.eval_weakenBound]
  rfl

private theorem templateSpec {M B F} (η : Env M B F) (op : Operation) (a i : NT B F) (z : RT B F) :
    (template op a i z).satisfies η ↔ Ordered M (name M (i.eval η)) (name M (value M op (a.eval η) (i.eval η))) (z.eval η) := by
  cases op <;> exact orderedSpec ..

def Good (M : Model) (op : Operation) (a : M.Carrier .num) (g : M.Carrier .raw) : Prop :=
  (∀ p, CutoffReflection.mem M p g → ∃ i, Ordered M (name M i) (name M (value M op a i)) p) ∧
  ∀ i, ∃ p, CutoffReflection.mem M p g ∧ Ordered M (name M i) (name M (value M op a i)) p

private def selected {B F} (op : Operation) (a : NT B F) (p : RT B F) : Formula language B F :=
  .existsE .num (template op (wk a) top (wk p))
private def graph {B F} (op : Operation) (a : NT B F) (g : RT B F) : Formula language B F :=
  (.forallE .raw ((elt top (wk g)).imp (selected op (wk a) top)) : Formula language B F).conj
    (.forallE .num (.existsE .raw ((elt top (wk (wk g))).conj (template op (wk (wk a)) (.bvar (.there .here)) top))))

private theorem selectedSpec {M B F} (η : Env M B F) (op : Operation) (a : NT B F) (p : RT B F) :
    (selected op a p).satisfies η ↔ ∃ i, Ordered M (name M i) (name M (value M op (a.eval η) i)) (p.eval η) := by
  apply exists_congr; intro i
  have h := templateSpec (η.pushBound (sort := Kind.num) i) op (wk a) top (wk p)
  simp only [wk,FirstOrder.Term.eval_weakenBound] at h
  exact h

theorem graphSpec {M B F} (η : Env M B F) (op : Operation) (a : NT B F) (g : RT B F) :
    (graph op a g).satisfies η ↔ Good M op (a.eval η) (g.eval η) := by
  unfold graph Good
  apply and_congr
  · apply forall_congr'; intro p
    change (CutoffReflection.mem M p ((wk g).eval (η.pushBound p)) → _) ↔ _
    simp only [wk,FirstOrder.Term.eval_weakenBound,selectedSpec]; rfl
  · apply forall_congr'; intro i; apply exists_congr; intro p
    change (CutoffReflection.mem M p ((wk (wk g)).eval ((η.pushBound i).pushBound p)) ∧ _) ↔ _
    simp only [wk,FirstOrder.Term.eval_weakenBound,templateSpec]; rfl

private abbrev gvar {F} : Raw (.raw::F) := .fvar .here
private abbrev param {F} : Expr (.raw::.num::F) .num := .fvar (.there .here)
private abbrev valueTest (op : Operation) : Form [.raw,.num,.num] :=
  template op (.fvar (.there (.there .here))) (.fvar (.there .here)) (.fvar .here)
private def witnesses (op : Operation) : RawTerminalPull.Numerical [] :=
  .number (.number (.test (valueTest op) (by cases op <;> decide +kernel)))
def graphTest (op : Operation) : Form [.raw,.num] := graph op param gvar
private def graphs (op : Operation) : RawTerminalPull.Numerical [] :=
  .number (.test (graphTest op) (by cases op <;> decide +kernel))
private abbrev zero {F} : Expr F .num := .app (σ := language) .zero .nil

private noncomputable def declarationLaw {T F K Γ} {c : Variable F Kind.raw} {D : Desc F}
    (found : Record.declaration (.fvar c) D ∈ K) : Proof T K Γ
      ((member gvar (.fvar (.there c))).iff (below gvar (.fvar (.there c)) |>.conj
        (applyAt (D.weakenFree Kind.raw) gvar)) |>.forallFreeTop Kind.raw) := by
  apply Proof.allI
  exact Proof.descriptor (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) found) gvar

private theorem declarationSpec {M : Model} {F : Ctx} {c : Variable F Kind.raw} (D : Desc F) (η : Env M [] F)
    (h : ((member gvar (.fvar (.there c))).iff (below gvar (.fvar (.there c)) |>.conj
      (applyAt (D.weakenFree Kind.raw) gvar)) |>.forallFreeTop Kind.raw).satisfies η) :
    ∀ u, CutoffReflection.mem M u (η.freeVal c) ↔ CutoffReflection.below M u (η.freeVal c) ∧ D.satisfies (η.pushBound u) := by
  have cert := (Formula.satisfies_forallFreeTop ..).mp h
  intro u
  apply (cert u).trans
  apply and_congr Iff.rfl
  apply (Formula.satisfies_instantiateTop ..).trans
  apply (Formula.satisfies_rename ..).trans
  apply Iff.of_eq; apply congrArg (fun e => D.satisfies e)
  apply Env.ext
  · intro _ i; cases i with | here => rfl | there j => cases j
  · intro _ i; rfl

/-- Build the entire graph in one outer declaration. The input numeral is
a parameter of its descriptor. Every index obtains a representative by pull
at that same declaration. -/
noncomputable def globalGraphs {T F} {K : Book F} {Γ} (op : Operation) : Proof T K Γ
    (((graph op param gvar : Form (.raw::.num::F)).existsFreeTop Kind.raw).forallFreeTop Kind.num) := by
  apply Proof.allI
  let D : Desc (.num::F) := selected op (.fvar .here) top
  apply Proof.outer (nu zero) D []
  apply existsNewest
  let book := Record.outer gvar :: declare (liftBook .num K) (nu zero) D []
  have stored : Record.declaration (gvar : Raw (.raw::.num::F)) (D.weakenFree Kind.raw) ∈ book := .tail _ (.head _)
  apply Proof.impE (a := (witnesses op).prove gvar (.head _) VariableSubstitution.empty (fun i => nomatch i))
  apply Proof.impE (a := declarationLaw stored)
  apply Proof.impE (a := RawRelationCodes.scopedPairs)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η pairs declaration pulled
  let a := η.freeVal (.there .here)
  let g := η.freeVal .here
  have rawPair := (RawRelationCodes.unordered_spec η).mp pairs
  have inside := ((witnesses op).spec gvar VariableSubstitution.empty η).mp pulled
  have law (z : M.Carrier .raw) : CutoffReflection.mem M z g ↔ CutoffReflection.below M z g ∧
      ∃ i, Ordered M (name M i) (name M (value M op a i)) z := by
    apply (declarationSpec _ η declaration z).trans
    apply and_congr Iff.rfl
    apply (Formula.satisfies_rename ..).trans
    exact selectedSpec ..
  apply (graphSpec η op param gvar).mpr
  refine ⟨fun p hp => ((law p).mp hp).2,?_⟩
  intro i
  obtain ⟨s,hs⟩ := rawPair (name M i) (name M i)
  obtain ⟨t,ht⟩ := rawPair (name M i) (name M (value M op a i))
  obtain ⟨p,hp⟩ := rawPair s t
  obtain ⟨v,small,holds⟩ := inside a i ⟨p,(templateSpec ..).mpr ⟨s,t,hs,ht,hp⟩⟩
  have h := (templateSpec ..).mp holds
  exact ⟨v,(law v).mpr ⟨small,⟨i,h⟩⟩,h⟩

private abbrev node (N : Nat) :=
  ScopePath.node (.fvar (.there .here) : Raw [.raw,.raw]) N (0 : Fin (N+2))

/-- One counterpart graph belongs to the first cutoff for each internal
parameter, on the same finite path. No Foundation hypothesis is needed. -/
def atCut {F} (op : Operation) (c : Raw F) : Form F :=
  .forallE .num (.existsE .raw ((Formula.rel (σ := language) .below (.cons top (.cons (c.weakenBound Kind.num |>.weakenBound Kind.raw) .nil))).conj
    (graph op (.bvar (.there .here)) top)))

theorem atCutSpec {F M} (η : Env M [] F) (op : Operation) (c : Raw F) :
    (atCut op c).satisfies η ↔ ∀ a, ∃ g, CutoffReflection.below M g (c.eval η) ∧ Good M op a g := by
  apply forall_congr'; intro a; apply exists_congr; intro g
  apply and_congr _ (graphSpec ((η.pushBound a).pushBound g) ..)
  change CutoffReflection.below M g ((FirstOrder.Term.weakenBound _ (FirstOrder.Term.weakenBound _ c)).eval
    ((η.pushBound a).pushBound g)) ↔ _
  simp only [FirstOrder.Term.eval_weakenBound]

noncomputable def atFirst {T} (w : Setup) (N : Nat) (op : Operation) : Proof T (w.pathBook N) [] (atCut op (node N)) := by
  apply Proof.impE (a := RawTerminalPull.atNode w N (graphs op) (Γ := []) 0)
  apply Proof.impE (a := globalGraphs op)
  apply Proof.kernel
  apply ScopeCollection.logic
  intro M η allGraphs localize
  have old := (Formula.satisfies_forallFreeTop ..).mp allGraphs
  have move := ((graphs op).spec _ _ _).mp ((Formula.satisfies_substituteFree ..).mp localize)
  apply (atCutSpec ..).mpr
  intro a
  obtain ⟨o,hg⟩ := (Formula.satisfies_existsFreeTop ..).mp (old a)
  have good := (graphSpec _ op _ _).mp hg
  obtain ⟨g,fit,ds⟩ := move a ⟨o,(graphSpec ..).mpr good⟩
  exact ⟨g,fit,(graphSpec ..).mp ds⟩

end LaverWA0.RawRecursionGraphs

/-! Reading the graph across hereditary equality. Local unordered pairing
supplies a small representative for each literal ordered pair in the graph. -/
namespace LaverWA0.RawRecursionQuotient
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness RawBisimulation HereditaryUnion
open RawRecursionGraphs (name value Good Operation)

variable {M : Model} {r : PairTest}
abbrev Rules (M : Model) (r : PairTest) := Codes (CutoffReflection.mem M) (read M r)
theorem laws (codes : Rules M r) : NameLaws (model M r) := {
  equivalence := equal_equivalence codes
  member := contains_congr codes }

abbrev Q {M : Model} {r} (codes : Rules M r) (D : M.Carrier .raw → Prop) := ObjectAt (laws codes) D
abbrev cls {M : Model} {r} (codes : Rules M r) {D : M.Carrier .raw → Prop} (x : M.Carrier .raw) (hx : D x) : Q codes D :=
  objAt (laws codes) D ⟨x,hx⟩
abbrev mem {M : Model} {r} (codes : Rules M r) (D : M.Carrier .raw → Prop) := memberAt (laws codes) D
abbrev SmallPairs (M : Model) (D : M.Carrier .raw → Prop) := ∀ x, D x → ∀ y, D y →
  ∃ p, D p ∧ RawRecursionGraphs.Double M x y p

variable (codes : Rules M r) {D : M.Carrier .raw → Prop}

private theorem doubleton {x y p : M.Carrier .raw} (fit : D p) (xFit : D x) (yFit : D y)
    (pair : RawRecursionGraphs.Double M x y p) :
    VonNeumannArithmetic.Doubleton (mem codes D) (cls codes x xFit) (cls codes y yFit) (cls codes p fit) := by
  intro u
  induction u using Quotient.ind with
  | _ z =>
    change (∃ v, CutoffReflection.mem M v p ∧ Equal _ _ z.val v) ↔ _
    constructor
    · rintro ⟨v,h,e⟩
      rcases (pair v).mp h with rfl | rfl
      · exact .inl (Quotient.sound e)
      · exact .inr (Quotient.sound e)
    · rintro (e | e)
      · exact ⟨x,(pair x).mpr (.inl rfl),Quotient.exact e⟩
      · exact ⟨y,(pair y).mpr (.inr rfl),Quotient.exact e⟩

include codes in
private theorem doubleEqual {x y s u v t : M.Carrier .raw}
    (first : RawRecursionGraphs.Double M x y s) (second : RawRecursionGraphs.Double M u v t)
    (xu : Equal (CutoffReflection.mem M) (read M r) x u) (yv : Equal (CutoffReflection.mem M) (read M r) y v) :
    Equal (CutoffReflection.mem M) (read M r) s t := by
  apply equal_of_matches codes
  constructor
  · intro z inside
    rcases (first z).mp inside with rfl | rfl
    · exact ⟨u,(second _).mpr (.inl rfl),xu⟩
    · exact ⟨v,(second _).mpr (.inr rfl),yv⟩
  · intro z inside
    rcases (second z).mp inside with rfl | rfl
    · exact ⟨x,(first _).mpr (.inl rfl),xu⟩
    · exact ⟨y,(first _).mpr (.inr rfl),yv⟩

private theorem localPair {x y p : M.Carrier .raw} (pairs : SmallPairs M D) (hx : D x) (hy : D y)
    (h : RawRecursionGraphs.Ordered M x y p) : ∃ q, ∃ hq : D q,
    Equal (CutoffReflection.mem M) (read M r) p q ∧
    VonNeumannArithmetic.Ordered (mem codes D) (cls codes x hx) (cls codes y hy) (cls codes q hq) := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',ds,hs'⟩ := pairs x hx x hx
  obtain ⟨t',dt,ht'⟩ := pairs x hx y hy
  obtain ⟨q,dq,hq⟩ := pairs s' ds t' dt
  let refl := (equal_equivalence codes).refl
  exact ⟨q,dq,doubleEqual codes hp hq (doubleEqual codes hs hs' (refl _) (refl _))
    (doubleEqual codes ht ht' (refl _) (refl _)),cls codes s' ds,cls codes t' dt,
    doubleton codes ds hx hx hs',doubleton codes dt hx hy ht',doubleton codes dq ds dt hq⟩

/-- The quotient graph computed in the current cut has exactly the intended
entries, including at each nonstandard index of the number sort. No choice
of a raw representative can change a delivered output. -/
theorem graphEntries (pairs : SmallPairs M D) (fits : ∀ i, D (name M i)) (op : Operation)
    (a : M.Carrier .num) (g : M.Carrier .raw) (hg : D g) (good : Good M op a g) (x y : Q codes D) :
    VonNeumannArithmetic.Entry (mem codes D) (cls codes g hg) x y ↔ ∃ i,
      x = cls codes (name M i) (fits _) ∧ y = cls codes (name M (value M op a i)) (fits _) := by
  constructor
  · rintro ⟨p,ord,belongs⟩
    obtain ⟨p,rfl⟩ := Quotient.exists_rep p
    obtain ⟨v,raw,equiv⟩ := belongs
    obtain ⟨i,ordered⟩ := good.1 v raw
    obtain ⟨q,dq,vq,two⟩ := localPair codes pairs (fits i) (fits _) ordered
    have peq : objAt (laws codes) D p = cls codes q dq := Quotient.sound ((equal_equivalence codes).trans equiv vq)
    exact ⟨i,VonNeumannArithmetic.Ordered.injective (peq ▸ ord) two⟩
  · rintro ⟨i,rfl,rfl⟩
    obtain ⟨p,raw,ord⟩ := good.2 i
    obtain ⟨q,dq,pq,two⟩ := localPair codes pairs (fits i) (fits _) ord
    exact ⟨cls codes q dq,two,p,raw,(equal_equivalence codes).symm pq⟩

theorem functionalGraph (pairs : SmallPairs M D) (fits : ∀ i, D (name M i))
    (injective : ∀ i j, Equal (CutoffReflection.mem M) (read M r) (name M i) (name M j) → i = j)
    (op : Operation) (a : M.Carrier .num) (g : M.Carrier .raw) (hg : D g) (good : Good M op a g) :
    VonNeumannArithmetic.Functional (mem codes D) (cls codes g hg) ∧ ∀ i,
    VonNeumannArithmetic.Entry (mem codes D) (cls codes g hg)
      (cls codes (name M i) (fits _)) (cls codes (name M (value M op a i)) (fits _)) := by
  have entries := graphEntries codes pairs fits op a g hg good
  refine ⟨?_,fun i => (entries _ _).mpr ⟨i,rfl,rfl⟩⟩
  intro x y z left right
  obtain ⟨i,xi,yi⟩ := (entries x y).mp left
  obtain ⟨j,xj,zj⟩ := (entries x z).mp right
  obtain rfl := injective _ _ (Quotient.exact (xi.symm.trans xj))
  exact yi.trans zj.symm

end LaverWA0.RawRecursionQuotient

/-! The numerical order in an arbitrary model of the arithmetic kernel.
The trichotomy proof uses induction only for formulas of pure arithmetic. -/
namespace LaverWA0.RawTakeEdgeArithmetic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation

private abbrev z (M : Model) := M.funcInterp .zero .nil
private abbrev s (M : Model) (a : M.Carrier .num) := M.funcInterp .succ (.cons a .nil)
private abbrev plus (M : Model) (a b : M.Carrier .num) := M.funcInterp .add (.cons a (.cons b .nil))
private abbrev NT (B : Ctx) := FirstOrder.Term language B [] .num
private abbrev x {B : Ctx} : NT (.num::B) := .bvar .here
private abbrev y {B : Ctx} : NT (.num::.num::B) := .bvar (.there .here)
private abbrev zero {B : Ctx} : NT B := .app (σ := language) .zero .nil
private abbrev suc {B} (a : NT B) : NT B := .app (σ := language) .succ (.cons a .nil)
private abbrev add {B} (a b : NT B) : NT B := .app (σ := language) .add (.cons a (.cons b .nil))

theorem pureInduction {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
    (p : Formula language [.num] []) (arith : Arithmetic p) (P : M.Carrier .num → Prop)
    (means : ∀ i, p.satisfies ((Env.empty (M := M)).pushBound i) ↔ P i)
    (base : P (z M)) (step : ∀ i, P i → P (s M i)) (i) : P i := by
  have law := pa _ (.induction p (by simp) arith)
  change (_ ∧ (∀ i : M.Carrier .num, _ → _)) → ∀ i : M.Carrier .num, _ at law
  apply (means i).mp
  apply law _ i
  constructor
  · exact (Formula.satisfies_instantiateTop ..).mpr ((means _).mpr base)
  · intro a h
    apply (Formula.satisfies_substitute ..).mpr
    have e : (@Env.pushBound language M [] [] .num Env.empty a).pullback (.map (VariableSubstitution.cons (suc x) VariableSubstitution.empty) VariableSubstitution.freeId) =
        @Env.pushBound language M [] [] .num Env.empty (s M a) := by
      apply Env.ext
      · intro _ i; cases i with | here => rfl | there i => cases i
      · intro _ i; cases i
    exact e.symm ▸ (means _).mpr (step a ((means a).mp h))

private def less {B} (a b : NT B) : Formula language B [] :=
  .existsE .num (.equal (add (a.weakenBound Kind.num) (suc x)) (b.weakenBound Kind.num))

private theorem lessSpec {M : Model} {B} (a b : NT B) (η : Env M B []) :
    (less a b).satisfies η ↔ ScopeNumerals.Less M (a.eval η) (b.eval η) := by
  apply exists_congr; intro i
  change (plus M ((a.weakenBound Kind.num).eval (η.pushBound i)) (s M i) =
    ((b.weakenBound Kind.num).eval (η.pushBound i))) ↔ _
  simp only [FirstOrder.Term.eval_weakenBound]

theorem succAdd {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) :
    ∀ i a, plus M (s M a) i = s M (plus M a i) := by
  apply pureInduction pa (.forallE .num (.equal (add (suc x) y) (suc (add x y)))) ⟨rfl,rfl⟩ _
    (fun _ => Iff.rfl)
  · intro a
    exact (pa _ .addZero _).trans (congrArg (s M) (pa _ .addZero a).symm)
  · intro b ih a
    exact (pa _ .addSucc _ b).trans (congrArg (s M) ((ih a).trans (pa _ .addSucc a b).symm))

theorem trichotomy {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (n m : M.Carrier .num) :
    ScopeNumerals.Less M n m ∨ n = m ∨ ScopeNumerals.Less M m n := by
  have leftZero : ∀ i, plus M (z M) i = i := by
    apply pureInduction pa (.equal (add zero x) x) rfl _ (fun _ => Iff.rfl) (pa _ .addZero _)
    intro a h
    exact (pa _ .addSucc _ a).trans (congrArg (s M) h)
  let tri : Formula language [.num] [] :=
    .forallE .num ((less y x).disj ((Formula.equal y x).disj (less x y)))
  have all : ∀ i a, ScopeNumerals.Less M i a ∨ i = a ∨ ScopeNumerals.Less M a i := by
    refine pureInduction pa tri ⟨rfl,⟨⟨rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩⟩⟩ (fun i => ∀ a, ScopeNumerals.Less M i a ∨ i = a ∨ ScopeNumerals.Less M a i) (fun i => ?_) ?_ ?_
    · apply forall_congr'; intro a
      exact or_congr (lessSpec y x _) (or_congr Iff.rfl (lessSpec x y _))
    · intro a
      rcases pa _ .predecessor a with e | ⟨b,e⟩
      · exact .inr (.inl e.symm)
      · exact .inl ⟨b,(leftZero _).trans e.symm⟩
    · intro i h a
      rw [ScopeInfinity.lessSucc pa a i]
      rcases h a with ⟨j,jh⟩ | eq | small
      · rcases pa _ .predecessor j with j0 | ⟨k,js⟩
        · change j = z M at j0
          have e : s M i = plus M i (s M (z M)) :=
            (congrArg (s M) (pa _ .addZero i).symm).trans (pa _ .addSucc i _).symm
          exact .inr (.inl (e.trans (j0 ▸ jh)))
        · change j = s M k at js
          subst j
          apply Or.inl
          exact ⟨k,(succAdd pa _ _).trans ((pa _ .addSucc i _).symm.trans jh)⟩
      · exact .inr (.inr (.inr eq.symm))
      · exact .inr (.inr (.inl small))
  exact all n m

abbrev injective := ArithmeticPath.lawSentence (ArithmeticPath.Law.injective (s := ArithmeticPath.canonical))

end LaverWA0.RawTakeEdgeArithmetic

/-! Numerical induction can test the actual graph supplied to the
von Neumann iteration formula, with that graph and the cutoff as parameters. -/
namespace LaverWA0.RawRecursionValidation
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus SetArithmetic RawBisimulation HereditaryUnion
open RawRecursionGraphs (name value Operation)
open RawRecursionQuotient (Rules Q laws cls mem)

private abbrev Ctx4 : Ctx := [.raw,.raw,.raw,.raw]
private abbrev v0 : Variable Ctx4 .raw := .here
private abbrev v1 : Variable Ctx4 .raw := .there .here
private abbrev v2 : Variable Ctx4 .raw := .there (.there .here)
private abbrev v3 : Variable Ctx4 .raw := .there (.there (.there .here))

private def rawEntry (r : PairTest) := hereditary r (CutoffReflection.relativize
  VonNeumannArithmetic.entryFormula v0 (three v1 v2 v3))

private abbrev RT (F : Ctx) := Raw F
private def plugged {F} (r : PairTest) (c g x y : RT F) :=
  (rawEntry r).substitute (.map (VariableSubstitution.cons c (VariableSubstitution.cons g
    (VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)))) VariableSubstitution.empty)

private abbrev cut {M : Model} (c : M.Carrier .raw) := fun z => CutoffReflection.below M z c

set_option maxHeartbeats 1000000 in
private theorem entryRead {M F r} (η : Env M [] F) (codes : Rules M r) (c g x y : RT F)
    (hg : cut (c.eval η) (g.eval η)) (hx : cut (c.eval η) (x.eval η)) (hy : cut (c.eval η) (y.eval η)) :
    (plugged r c g x y).satisfies η ↔ VonNeumannArithmetic.Entry (mem codes (cut (c.eval η)))
      (cls codes _ hg) (cls codes _ hx) (cls codes _ hy) := by
  let D := cut (c.eval η)
  let zs : Fin 3 → NameAt (M := model M r) D := three ⟨g.eval η,hg⟩ ⟨x.eval η,hx⟩ ⟨y.eval η,hy⟩
  apply (Formula.satisfies_substitute ..).trans
  apply (hereditary_spec ..).trans
  apply (CutoffReflection.relativize_spec ..).trans
  apply (quotient_truth_at (laws codes) D VonNeumannArithmetic.entryFormula zs).symm.trans
  have args : objAt (laws codes) D ∘ zs = three (cls codes _ hg) (cls codes _ hx) (cls codes _ hy) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  change Holds _ _ (objAt (laws codes) D ∘ zs) ↔ _
  rw [args]
  exact VonNeumannArithmetic.entryFormula_spec ..

private abbrev z (M : Model) := M.funcInterp .zero .nil
private abbrev succ (M : Model) (n : M.Carrier Kind.num) := M.funcInterp .succ (.cons n .nil)
abbrev UpTo (M : Model) (i n : M.Carrier Kind.num) := ScopeNumerals.Less M i n ∨ i = n
abbrev NumEnv : Ctx := [.num,.raw,.raw,.num,.num]
private abbrev iTerm : Expr NumEnv .num := .fvar .here
private abbrev gTerm : Raw NumEnv := .fvar (.there .here)
private abbrev cTerm : Raw NumEnv := .fvar (.there (.there .here))
private abbrev nTerm : Expr NumEnv .num := .fvar (.there (.there (.there .here)))
private abbrev aTerm : Expr NumEnv .num := .fvar (.there (.there (.there (.there .here))))
private def resultTerm (op : Operation) : Expr NumEnv .num :=
  match op with | .add => .app (σ := language) .add (.cons aTerm (.cons iTerm .nil))
                | .mul => .app (σ := language) .mul (.cons aTerm (.cons iTerm .nil))

private def tests (r : PairTest) (op : Operation) : Form NumEnv :=
  ((numLess iTerm nTerm).disj (.equal iTerm nTerm)).imp
    (plugged r cTerm gTerm (nu iTerm) (nu (resultTerm op)))

private theorem upToPrev {M : Model} (pa : Theory.Models M ScopeArithmetic.PA) (i n : M.Carrier .num) :
    UpTo M (succ M i) n → ScopeNumerals.Less M i n := by
  rintro (⟨k,h⟩ | e)
  · exact ⟨succ M k,(pa _ .addSucc i (succ M k)).trans ((RawTakeEdgeArithmetic.succAdd pa _ _).symm.trans h)⟩
  · exact ⟨z M,(pa _ .addSucc i _).trans ((congrArg (succ M) (pa _ .addZero i)).trans e)⟩

/-- One genuine graph parameter and one initial-cut parameter are retained
through the induction over the second operand. -/
theorem verify {M : Model} {r : PairTest} (codes : Rules M r) {T : Theory language}
    (classes : Theory.Models M (WithComprehension T)) (literal : Function.Injective (name M))
    {G} {ξ : Env M [] G} (ind : RawClassInduction.sentence.satisfies ξ)
    (pa : Theory.Models M ScopeArithmetic.PA) (c : M.Carrier .raw) (fits : ∀ j, cut c (name M j))
    (op : Operation) (a n : M.Carrier .num) (g : Q codes (cut c))
    (base : VonNeumannArithmetic.Entry (mem codes (cut c)) g (cls codes _ (fits (z M)))
      (cls codes _ (fits (value M op a (z M)))))
    (step : ∀ i, ScopeNumerals.Less M i n →
      VonNeumannArithmetic.Entry (mem codes (cut c)) g (cls codes _ (fits i)) (cls codes _ (fits (value M op a i))) →
      VonNeumannArithmetic.Entry (mem codes (cut c)) g (cls codes _ (fits (succ M i))) (cls codes _ (fits (value M op a (succ M i))))) :
    VonNeumannArithmetic.Entry (mem codes (cut c)) g (cls codes _ (fits n)) (cls codes _ (fits (value M op a n))) := by
  obtain ⟨h,rfl⟩ := Quotient.exists_rep g
  let raw : M.Carrier Kind.raw := h.val
  let η : Env M [] [.raw,.raw,.num,.num] := ((((Env.empty (M := M)).pushFree (sort := Kind.num) a).pushFree (sort := Kind.num) n).pushFree
      (sort := Kind.raw) c).pushFree (sort := Kind.raw) raw
  let entry := fun i => VonNeumannArithmetic.Entry (mem codes (cut c)) (cls codes h.val h.property)
    (cls codes _ (fits i)) (cls codes _ (fits (value M op a i)))
  have spec (i : M.Carrier .num) : (tests r op).satisfies (η.pushFree i) ↔ (UpTo M i n → entry i) := by
    apply imp_congr (or_congr (ScopeNumerals.less_spec ..) Iff.rfl) _
    let θ : Env M [] NumEnv := η.pushFree (sort := Kind.num) i
    have cf : cTerm.eval θ = c := rfl
    have gf : gTerm.eval θ = raw := rfl
    have ix : (nu iTerm).eval θ = name M i := rfl
    have out : (nu (resultTerm op)).eval θ = name M (value M op a i) := by cases op <;> rfl
    have got := entryRead (M := M) (F := NumEnv) (r := r) θ codes cTerm gTerm (nu iTerm) (nu (resultTerm op))
      (by rw [cf,gf]; exact h.property) (by rw [cf,ix]; exact fits _) (by rw [cf,out]; exact fits _)
    change (plugged r cTerm gTerm (nu iTerm) (nu (resultTerm op))).satisfies θ ↔ entry i
    apply got.trans
    cases op <;> rfl
  have all := RawFormulaInduction.induct classes literal ind η (tests r op) ((spec _).mpr (fun _ => base))
    (fun j hj => (spec _).mpr (fun lim =>
      let prev := upToPrev pa j n lim
      step j prev ((spec _).mp hj (.inl prev))))
  exact (spec _).mp (all n) (.inr rfl)

end LaverWA0.RawRecursionValidation

/-! Both operations use the same verified iteration from a certified graph. -/
namespace LaverWA0.RawRecursionArithmetic
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
open ScopeCalculus RawBisimulation VonNeumannArithmetic
open RawRecursionGraphs (name value Good Operation)
open RawRecursionQuotient (Q Rules cls mem SmallPairs)

abbrev zero (M : Model) := M.funcInterp .zero .nil
abbrev succ (M : Model) (i : M.Carrier .num) := M.funcInterp .succ (.cons i .nil)
abbrev D {M : Model} (c : M.Carrier .raw) := fun z => CutoffReflection.below M z c
abbrev nm {M : Model} {r} (codes : Rules M r) {c : M.Carrier .raw}
    (fits : ∀ i, D c (name M i)) (i : M.Carrier .num) : Q codes (D c) := cls codes _ (fits i)

variable {M : Model} {r : PairTest} (codes : Rules M r)
variable (classes : Theory.Models M (WithComprehension ScopeArithmetic.PA))
variable (inj : ∀ i j, Equal (CutoffReflection.mem M) (read M r) (name M i) (name M j) → i = j)
variable {G} {ξ : Env M [] G} (ind : RawClassInduction.sentence.satisfies ξ)
variable (c : M.Carrier .raw) (pairs : SmallPairs M (D c)) (fits : ∀ i, D c (name M i))
variable (graphs : ∀ op a, ∃ g, D c g ∧ Good M op a g)
variable (members : ∀ x i, CutoffReflection.mem M x (name M i) ↔ ∃ j, x = name M j ∧ ScopeNumerals.Less M j i)
variable (number : ∀ i, Number (mem codes (D c)) (nm codes fits i))
variable (empty : ∀ v, VonNeumannArithmetic.Empty (mem codes (D c)) v ↔ v = nm codes fits (zero M))
variable (successor : ∀ i v, Succ (mem codes (D c)) (nm codes fits i) v ↔ v = nm codes fits (succ M i))

include members in
private theorem nameMembers (v : Q codes (D c)) (i : M.Carrier .num) :
    (mem codes (D c)) v (nm codes fits i) ↔ ∃ j, ScopeNumerals.Less M j i ∧ v = nm codes fits j := by
  induction v using Quotient.ind with
  | _ p =>
    change (∃ u, CutoffReflection.mem M u (name M i) ∧ Equal _ _ p.val u) ↔ _
    constructor
    · rintro ⟨u,hu,equ⟩
      obtain ⟨j,rfl,lt⟩ := (members _ _).mp hu
      exact ⟨j,lt,Quotient.sound equ⟩
    · rintro ⟨j,lt,equ⟩
      exact ⟨name M j,(members _ _).mpr ⟨j,rfl,lt⟩,Quotient.exact equ⟩

include classes inj ind pairs graphs members empty successor in
private theorem iteration (op : Operation) (a : M.Carrier .num)
    (base : Q codes (D c) → Q codes (D c) → Prop) (step : Q codes (D c) → Q codes (D c) → Q codes (D c) → Prop)
    (start : ∀ v, base (nm codes fits a) v ↔ v = nm codes fits (value M op a (zero M)))
    (advance : ∀ j v, step (nm codes fits a) (nm codes fits (value M op a j)) v ↔ v = nm codes fits (value M op a (succ M j)))
    (n : M.Carrier .num) (v : Q codes (D c)) :
    Iterates (mem codes (D c)) base step (nm codes fits a) (nm codes fits n) v ↔ v = nm codes fits (value M op a n) := by
  have member := nameMembers codes c fits members
  have pa : Theory.Models M ScopeArithmetic.PA := fun s h => classes s (ScopeArithmetic.numberLeaf h)
  have literal : Function.Injective (name M) :=
    fun {i j} e => inj i j (e ▸ (equal_equivalence codes).refl _)
  constructor
  · rintro ⟨g,q,y,first,initial,atBase,atEnd,func,steps⟩
    apply func _ _ _ atEnd
    apply RawRecursionValidation.verify codes classes literal ind pa c fits op a n g
    · have eq₀ := (empty q).mp first
      have eq₁ := (start y).mp initial
      rw [eq₀,eq₁] at atBase
      exact atBase
    · intro i earlier got
      obtain ⟨old,k,result,oldHit,ks,body,atNew⟩ := steps (nm codes fits i) ((member _ _).mpr ⟨i,earlier,rfl⟩)
      have eo := func _ _ _ oldHit got
      have ek := (successor i k).mp ks
      rw [eo] at body
      have ev := (advance i result).mp body
      rw [ek,ev] at atNew
      exact atNew
  · rintro rfl
    obtain ⟨g,fit,good⟩ := graphs op a
    obtain ⟨func,index⟩ := RawRecursionQuotient.functionalGraph codes pairs fits inj op a g fit good
    refine ⟨_,_,_,(empty _).mpr rfl,(start _).mpr rfl,index _,index n,func,?_⟩
    intro u hu
    obtain ⟨i,_,rfl⟩ := (member _ _).mp hu
    exact ⟨_,_,_,index i,(successor i _).mpr rfl,(advance i _).mpr rfl,index _⟩

include classes inj ind pairs graphs members number empty successor in

/-- Calibration on the actual first quotient with no external induction on
its number sort. The same realization and verification of graphs handles
addition, then multiplication using the addition law just established. -/
theorem calibrated :
    (∀ a n v, VonNeumannArithmetic.Sum (mem codes (D c)) (nm codes fits a) (nm codes fits n) v ↔ v = nm codes fits (value M .add a n)) ∧
    (∀ a n v, Product (mem codes (D c)) (nm codes fits a) (nm codes fits n) v ↔ v = nm codes fits (value M .mul a n)) := by
  have pa : Theory.Models M ScopeArithmetic.PA := fun s h => classes s (ScopeArithmetic.numberLeaf h)
  have adds (a n v) : VonNeumannArithmetic.Sum (mem codes (D c)) (nm codes fits a) (nm codes fits n) v ↔ v = nm codes fits (value M .add a n) := by
    have evaluates := iteration codes classes inj ind c pairs fits graphs members empty successor .add a
      Eq (fun _ => Succ (mem codes (D c)))
      (fun u => eq_comm.trans (by rw [show value M .add a (zero M) = a from pa _ .addZero a]))
      (fun j u => (successor _ u).trans (by rw [show value M .add a (succ M j) = succ M (value M .add a j)
        from pa _ .addSucc a j])) n v
    exact ⟨fun h => evaluates.mp h.2.2.2,fun h => ⟨number a,number n,h ▸ number _,evaluates.mpr h⟩⟩
  refine ⟨adds,?_⟩
  intro a n v
  have evaluates := iteration codes classes inj ind c pairs fits graphs members empty successor .mul a
    (fun _ => VonNeumannArithmetic.Empty (mem codes (D c))) (fun x y z => VonNeumannArithmetic.Sum (mem codes (D c)) y x z)
    (fun u => (empty u).trans (by rw [show value M .mul a (zero M) = zero M from pa _ .mulZero a]))
    (fun j u => (adds (value M .mul a j) a u).trans (by rw [show value M .mul a (succ M j) =
      value M .add (value M .mul a j) a from pa _ .mulSucc a j])) n v
  exact ⟨fun h => evaluates.mp h.2.2.2,fun h => ⟨number a,number n,h ▸ number _,evaluates.mpr h⟩⟩

end LaverWA0.RawRecursionArithmetic

/-! The hereditary numerical equality distinguishes all externally given
numerals. A full code for an external nonstandard tail has the opposite
effect on two elements of that tail. Both statements use literal raw
membership in numeral names. -/
namespace LaverWA0.RawNumeralTail
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation
private abbrev zero (M : Model) := M.funcInterp .zero .nil
private abbrev next (M : Model) (n : M.Carrier .num) := M.funcInterp .succ (.cons n .nil)

def standard (M : Model) : Nat → M.Carrier .num
  | 0 => zero M
  | n+1 => next M (standard M n)

variable {M : Model} (pa : Theory.Models M ScopeArithmetic.PA)
include pa

theorem belowStandard (k : M.Carrier .num) (n : Nat) :
    ScopeNumerals.Less M k (standard M n) ↔ ∃ i < n, k = standard M i := by
  induction n with
  | zero => simp [standard,ScopeInfinity.lessZero pa]
  | succ n ih =>
    rw [standard,ScopeInfinity.lessSucc pa,ih]
    constructor
    · rintro (⟨i,hi,eq⟩|eq)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),eq⟩
      · exact ⟨n,Nat.lt_succ_self _,eq⟩
    · rintro ⟨i,hi,eq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact .inl ⟨i,h,eq⟩
      · exact .inr eq

end LaverWA0.RawNumeralTail
