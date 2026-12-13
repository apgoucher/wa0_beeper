import WA0Beeper.DoughertyJechPower
import WA0Beeper.Theory.Recursion

/-!
# Traces of embeddings at a rank cutoff

Code an embedding a by the set of pairs (x,y) below the cutoff for which
y ∈ a(x). Even when a(x) goes above the cutoff, this retains exactly the
information needed for computing the code of a·b. Multiplication of codes
has a single definition in the pure language of set theory.
-/

namespace WA0Beeper.DoughertyJech

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three)
open WA0Beeper.Theory (omegaOfZF)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {E O : Type*} [LinearOrder O] {R : RankEmbeddings E O V} {γ : O}

/-- Realization of a limit rank in the set model. Each object of the
rank lies in the image of some set in the rank. For actual elementary
embeddings one can take that set to be a smaller rank level. -/
structure RankCut (m : V → V → Prop) (R : RankEmbeddings E O V) (γ : O) where
  t : V
  low : ∀ x, m x t ↔ R.inLevel γ x
  ordinal : ∀ α β, m (R.name α) (R.name β) ↔ α < β
  graph : ∀ a δ x y, Entry m (R.graph a δ) x y ↔ R.inLevel δ x ∧ R.map a x = y
  elementary : ∀ a {n} (φ : HF.Formula n) ρ, Holds m φ ρ → Holds m φ (R.map a ∘ ρ)
  levels : ∀ {α β x}, α ≤ β → R.inLevel α x → R.inLevel β x
  paired : ∀ {x y z}, m x t → m y t → Ordered m x y z → m z t
  transitive : ∀ {x y}, m y t → m x y → m x t
  subsets : ∀ {x y}, m y t → (∀ u, m u x → m u y) → m x t
  cover : ∀ a w, m w t → ∃ u, m u t ∧ m w (R.map a u)

namespace RankCut
variable (C : RankCut m R γ) (h : SatisfiesZFWA0 m j)

private theorem ext {x y : V} (e : ∀ w, m w x ↔ m w y) (h : SatisfiesZFWA0 m j) : x = y :=
  ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
    x trivial y trivial (fun w _ => e w)

/-- A predicate on pairs in a restricted graph, written so it can be
transported across an elementary embedding. -/
def Reads (m : V → V → Prop) (g w : V) :=
  ∃ x y z, Ordered m x y w ∧ Entry m g x z ∧ m y z

def readsF {n} (g w : Fin n) : HF.Formula n :=
  ex (ex (ex (andF (ordered 2 1 w.succ.succ.succ)
    (andF (VonNeumannArithmetic.entry g.succ.succ.succ 2 0) (.mem 1 0)))))

theorem reads_spec {n} (g w : Fin n) (ρ : Fin n → V) :
    Holds m (readsF g w) ρ ↔ Reads m (ρ g) (ρ w) := by
  simp only [readsF,eval_ex,eval_and,eval_ordered,eval_entry,eval_mem]
  rfl

include C in
private theorem reads_iff (a : E) (δ : O) (w : V) :
    Reads m (R.graph a δ) w ↔
      ∃ x y, Ordered m x y w ∧ R.inLevel δ x ∧ m y (R.map a x) := by
  constructor
  · rintro ⟨x,y,z,p,e,mem⟩
    obtain ⟨low,rfl⟩ := (C.graph ..).mp e
    exact ⟨x,y,p,low,mem⟩
  · rintro ⟨x,y,p,l,mem⟩
    exact ⟨x,y,_,p,(C.graph ..).mpr ⟨l,rfl⟩,mem⟩

private theorem coords {x y w : V} (hw : m w C.t) (p : Ordered m x y w) :
    m x C.t ∧ m y C.t := by
  obtain ⟨s,u,_,hu,hp⟩ := p
  have low := C.transitive hw ((hp u).mpr (.inr rfl))
  exact ⟨C.transitive low ((hu x).mpr (.inl rfl)),C.transitive low ((hu y).mpr (.inr rfl))⟩

include h in
private theorem make (a : E) :
    ∃ g, ∀ w, m w g ↔ m w C.t ∧ Reads m (R.graph a γ) w := by
  obtain ⟨g,hg⟩ := h.separation (readsF 1 0) (fun _ => R.graph a γ) C.t
  exact ⟨g,fun w => (hg w).trans (and_congr Iff.rfl (reads_spec (m := m) 1 0 (two w (R.graph a γ))))⟩

noncomputable def trace (a : E) := (C.make h a).choose

theorem mem (a : E) (w : V) :
    m w (C.trace h a) ↔ m w C.t ∧ Reads m (R.graph a γ) w :=
  (C.make h a).choose_spec w

theorem entry_iff (a : E) (x y : V) :
    Entry m (C.trace h a) x y ↔ m x C.t ∧ m y C.t ∧ m y (R.map a x) := by
  constructor
  · rintro ⟨w,p,hw⟩
    obtain ⟨low,r⟩ := (C.mem h a w).mp hw
    obtain ⟨u,v,q,_,hy⟩ := (C.reads_iff ..).mp r
    obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective p q
    exact ⟨(C.coords low p).1,(C.coords low p).2,hy⟩
  · rintro ⟨hx,hy,mem⟩
    obtain ⟨w,p⟩ := Theory.Sets.orderedPair h x y
    exact ⟨w,p,(C.mem h a w).mpr ⟨C.paired hx hy p,
      (C.reads_iff ..).mpr ⟨x,y,p,(C.low x).mp hx,mem⟩⟩⟩

/-- The operation depends only on the sets A and B. -/
def Product (m : V → V → Prop) (A B w : V) :=
  ∃ u, Entry m A u w ∧ ∀ z, m z u → m z B

def productF {n} (A B w : Fin n) : HF.Formula n :=
  ex (andF (VonNeumannArithmetic.entry A.succ 0 w.succ)
    (.all (.imp (.mem 0 1) (.mem 0 B.succ.succ))))

theorem product_spec {n} (A B w : Fin n) (ρ : Fin n → V) :
    Holds m (productF A B w) ρ ↔ Product m (ρ A) (ρ B) (ρ w) := by
  simp only [productF,eval_ex,eval_and,eval_entry,eval_all,eval_imp,eval_mem]
  rfl

include C in
/-- Restrictions of the graph of b in any sufficiently small set u
transfer to restrictions of a·b in its image under a. -/
private theorem restrict (a b : E) (u D : V)
    (eq : ∀ w, m w D ↔ m w u ∧ Reads m (R.graph b γ) w) (w : V) :
    m w (R.map a D) ↔ m w (R.map a u) ∧ Reads m (R.graph (R.op a b) (R.act a γ)) w := by
  let p : HF.Formula 4 := andF (.mem 0 2) (readsF 3 0)
  let q : HF.Formula 3 := .all (andF (.imp (.mem 0 1) p) (.imp p (.mem 0 1)))
  have spec (d u g : V) : Holds m q (three d u g) ↔
      ∀ x, m x d ↔ m x u ∧ Reads m g x := by
    simp only [q,p,eval_all,eval_and,eval_imp,eval_mem,reads_spec]
    exact ⟨fun e x => ⟨(e x).1,(e x).2⟩,fun e x => ⟨(e x).mp,(e x).mpr⟩⟩
  have moved := C.elementary a q _ ((spec D u (R.graph b γ)).mpr eq)
  rw [← R.image]
  have e : R.map a ∘ three D u (R.graph b γ) =
      three (R.map a D) (R.map a u) (R.map a (R.graph b γ)) :=
    funext fun i => Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) i
  rw [e] at moved
  exact (spec ..).mp moved w

theorem product (a b : E) (w : V) :
    m w (C.trace h (R.op a b)) ↔ Product m (C.trace h a) (C.trace h b) w := by
  have raise := R.inflationary a γ
  constructor
  · intro hw
    obtain ⟨low,read⟩ := (C.mem h _ w).mp hw
    obtain ⟨u,hu,hw⟩ := C.cover a w low
    obtain ⟨D,hD⟩ := h.separation (readsF 1 0) (fun _ => R.graph b γ) u
    have eq (z : V) : m z D ↔ m z u ∧ Reads m (R.graph b γ) z :=
      (hD _).trans (and_congr Iff.rfl (reads_spec (m := m) 1 0 (two z (R.graph b γ))))
    refine ⟨D,(C.entry_iff h a D w).mpr ⟨C.subsets hu (fun z hz => ((eq z).mp hz).1),low,
      (C.restrict a b u D eq w).mpr ⟨hw,?_⟩⟩,?_⟩
    · obtain ⟨x,y,p,hx,hy⟩ := (C.reads_iff ..).mp read
      exact (C.reads_iff ..).mpr ⟨x,y,p,C.levels raise hx,hy⟩
    · intro z hz
      obtain ⟨hz,read⟩ := (eq z).mp hz
      exact (C.mem h ..).mpr ⟨C.transitive hu hz,read⟩
  · rintro ⟨u,entry,sub⟩
    obtain ⟨_,low,hw⟩ := (C.entry_iff h ..).mp entry
    have eq (z : V) : m z u ↔ m z u ∧ Reads m (R.graph b γ) z :=
      ⟨fun hz => ⟨hz,((C.mem h b z).mp (sub z hz)).2⟩,And.left⟩
    obtain ⟨x,y,p,_,hy⟩ := (C.reads_iff ..).mp (((C.restrict a b u u eq w).mp hw).2)
    exact (C.mem h ..).mpr ⟨low,(C.reads_iff ..).mpr
      ⟨x,y,p,(C.low x).mp (C.coords low p).1,hy⟩⟩

def operationFormula : HF.Formula 3 :=
  let p := productF (1 : Fin 4) 2 0
  .all (andF (.imp (.mem 0 3) p) (.imp p (.mem 0 3)))

theorem operation_spec (a b : E) (d : V) :
    Holds m operationFormula (three (C.trace h a) (C.trace h b) d) ↔
      C.trace h (R.op a b) = d := by
  simp only [operationFormula, eval_all, eval_and, eval_imp, eval_mem, product_spec]
  constructor
  · intro e
    apply ext _ h
    intro w
    rw [C.product]
    exact ⟨(e w).2,(e w).1⟩
  · rintro rfl w
    exact ⟨(C.product h a b w).mp,(C.product h a b w).mpr⟩

theorem same {a b : E} (ha : γ ≤ R.cr a) (hb : γ ≤ R.cr b) :
    C.trace h a = C.trace h b := by
  apply ext _ h
  intro w
  rw [C.mem,C.mem,C.reads_iff,C.reads_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply and_congr_right
  intro low
  rw [R.fixes a x (C.levels ha low),R.fixes b x (C.levels hb low)]

theorem high {e : E} (he : γ ≤ R.cr e) (a : E) :
    C.trace h a = C.trace h e ↔ γ ≤ R.cr a := by
  refine ⟨fun eq => le_of_not_gt fun lt => ?_,fun ha => C.same h ha he⟩
  let x := R.name (R.cr a)
  have low : m x C.t := (C.low _).mpr ((R.name_mem ..).mpr lt)
  have move : m x (R.map a x) := by
    unfold x
    rw [R.ordinal,C.ordinal]
    exact lt_of_le_of_ne (R.inflationary ..) (Ne.symm (R.moves _))
  have app := (C.entry_iff h a x x).mpr ⟨low,low,move⟩
  rw [eq] at app
  have loop := ((C.entry_iff h e ..).mp app).2.2
  rw [R.fixes e x (C.levels he ((C.low x).mp low))] at loop
  exact lt_irrefl _ ((C.ordinal ..).mp loop)

end RankCut

end WA0Beeper.DoughertyJech
