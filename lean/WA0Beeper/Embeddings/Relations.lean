import WA0Beeper.Embeddings.Basic

/-!
# A finite relational criterion for elementarity on a rank

An assignment at a point x is a list of graphs fᵢ, read at x. To quantify
a new variable u, pass to the point (u,x). The new graphs are the first
projection and the old graphs precomposed with the second projection.

This makes the truth set of a formula a finite expression in eight
operations on subsets of the rank. Each subset is *a set of the model*.
There is no assumption that all external subsets have names. The proof
uses ordinary induction in Lean on a single standard formula.
-/

namespace WA0Beeper.DoughertyJech.Embeddings.Relations

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds three)
open CutoffReflection (Eval)
open WA0Beeper.Theory (Omega)

variable {V : Type} (m : V → V → Prop) (U : V)

def Sub (A : V) := ∀ x, m x A → m x U

def Paired := ∀ {x y p}, m x U → m y U → Ordered m x y p → m p U

/-- All the operations are binary, with unused arguments ignored. -/
inductive Basic
  | bot | imp | eq | mem | all | first | lift | const

def test (A B x : V) : Basic → Prop
  | .bot => False
  | .imp => m x A → m x B
  | .eq => ∃ y, Entry m A x y ∧ Entry m B x y
  | .mem => ∃ y z, Entry m A x y ∧ Entry m B x z ∧ m y z
  | .all => ∀ u, m u U → ∃ p, Ordered m u x p ∧ m p A
  | .first => ∃ y z p, Ordered m y z p ∧ Ordered m p y x
  | .lift => ∃ y z p v, Ordered m y z p ∧ Ordered m p v x ∧ Entry m A z v
  | .const => ∃ y, Ordered m y A x

def Result (op : Basic) (A B R : V) := ∀ x, m x R ↔ m x U ∧ test m U A B x op

/-- A finite criterion on a function whose domain contains the model's
power set of U. For a transitive U this domain includes U's elements. -/
structure Certificate (W : V) (e : V → V) : Prop where
  low : ∀ x, m x U → m (e x) W
  sub : ∀ A, Sub m U A → Sub m W (e A)
  member : ∀ x A, m x U → Sub m U A → (m x A ↔ m (e x) (e A))
  preserve : ∀ op A B R, Sub m U A → Sub m U B → Result m U op A B R →
    Result m W op (e A) (e B) (e R)

/-- The slots for the operation are the tested point, U, A and B. -/
def formula : Basic → HF.Formula 4
  | .bot => .bot
  | .imp => .imp (.mem 0 2) (.mem 0 3)
  | .eq => ex (andF (entry 3 1 0) (entry 4 1 0))
  | .mem => ex (ex (andF (entry 4 2 1) (andF (entry 5 2 0) (.mem 1 0))))
  | .all => .all (.imp (.mem 0 2) (ex (andF (ordered 1 2 0) (.mem 0 4))))
  | .first => ex (ex (ex (andF (ordered 2 1 0) (ordered 0 2 3))))
  | .lift => ex (ex (ex (ex (andF (ordered 3 2 1)
      (andF (ordered 1 0 4) (entry 6 2 0))))))
  | .const => ex (ordered 0 3 1)

theorem formula_spec (op : Basic) (A B x : V) :
    Holds m (formula op) (Fin.cases x (three U A B)) ↔ test m U A B x op := by
  cases op <;> simp only [formula,eval_ex,eval_and,eval_entry,eval_ordered,
    eval_all,eval_imp,eval_mem,test] <;> rfl

variable {m U} {W : V} {j e : V → V} (h : SatisfiesZFWA0 m j)

include h in
theorem exists_result (U : V) (op : Basic) (A B : V) : ∃ R, Result m U op A B R := by
  obtain ⟨R,hR⟩ := h.separation (formula op) (three U A B) U
  exact ⟨R,fun x => (hR x).trans (and_congr Iff.rfl (formula_spec m U op A B x))⟩

variable {op : Basic} {A B R : V}

theorem Result.sub (r : Result m U op A B R) : Sub m U R :=
  fun x hx => ((r x).mp hx).1

theorem Result.at_point (r : Result m U op A B R) {x : V} (hx : m x U) :
    m x R ↔ test m U A B x op := (r x).trans (and_iff_right hx)

private noncomputable def make (h : SatisfiesZFWA0 m j) (U : V) (op : Basic) (A B : V) : V :=
  (exists_result h U op A B).choose

private theorem result (U : V) (op : Basic) (A B : V) :
    Result m U op A B (make h U op A B) := (exists_result h U op A B).choose_spec

include h in
private theorem entry_result (paired : Paired m U) (r : Result m U op A B R)
    {x y : V} (hx : m x U) (hy : m y U) (f : ∀ w, Ordered m x y w → test m U A B w op) :
    Entry m R x y := by
  obtain ⟨w,p⟩ := Theory.Sets.orderedPair h x y
  exact ⟨w,p,(r.at_point (paired hx hy p)).mpr (f w p)⟩

variable {n : Nat} {fs gs : Fin n → V}

private def Reads (m : V → V → Prop) (fs : Fin n → V) (x : V) (ρ : Fin n → V) :=
  ∀ i y, Entry m (fs i) x y ↔ y = ρ i

private def Truth (m : V → V → Prop) (U : V) (fs : Fin n → V) (φ : HF.Formula n) (R : V) :=
  ∀ x ρ, m x U → (∀ i, m (ρ i) U) → Reads m fs x ρ →
    (m x R ↔ Eval Eq m (fun y => m y U) φ ρ)

private theorem bot (r : Result m U .bot A B R) : Truth m U fs .bot R :=
  fun _ _ hx _ _ => r.at_point hx

private theorem imp {φ ψ : HF.Formula n} (a : Truth m U fs φ A) (b : Truth m U fs ψ B)
    (r : Result m U .imp A B R) : Truth m U fs (.imp φ ψ) R :=
  fun x ρ hx low read =>
    (r.at_point hx).trans (imp_congr (a x ρ hx low read) (b x ρ hx low read))

private theorem eq {i j : Fin n} (r : Result m U .eq (fs i) (fs j) R) :
    Truth m U fs (.eq i j) R := by
  intro x ρ hx _ read
  apply (r.at_point hx).trans
  change (∃ y, Entry m (fs i) x y ∧ Entry m (fs j) x y) ↔ ρ i = ρ j
  unfold Reads at read
  simp only [read,exists_eq_left]

private theorem mem {i j : Fin n} (r : Result m U .mem (fs i) (fs j) R) :
    Truth m U fs (.mem i j) R := by
  intro x ρ hx _ read
  apply (r.at_point hx).trans
  change (∃ y z, Entry m (fs i) x y ∧ Entry m (fs j) x z ∧ m y z) ↔ m (ρ i) (ρ j)
  unfold Reads at read
  simp only [read]
  exact ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

private def Extend (m : V → V → Prop) (U : V) (fs : Fin n → V) (f : Fin (n+1) → V) :=
  (∃ A, Result m U .first A A (f 0)) ∧ ∀ i, Result m U .lift (fs i) (fs i) (f i.succ)

include h in
private theorem extend_read {x y p : V} {ρ : Fin n → V} {f : Fin (n+1) → V}
    (paired : Paired m U) (ext : Extend m U fs f)
    (hx : m x U) (hy : m y U) (low : ∀ i, m (ρ i) U)
    (hp : Ordered m y x p) (read : Reads m fs x ρ) : Reads m f p (Fin.cases y ρ) := by
  have lp := paired hy hx hp
  intro i
  refine Fin.cases ?_ (fun u => ?_) i
  · obtain ⟨_,r⟩ := ext.1
    intro z
    change Entry m (f 0) p z ↔ z = y
    constructor
    · rintro ⟨w,ord,inside⟩
      obtain ⟨a,b,v,q,ord'⟩ := ((r w).mp inside).2
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ord ord'
      exact (Omega.ordered_injective q hp).1
    · rintro rfl
      exact entry_result h paired r lp hy (fun _ o => ⟨_,_,_,hp,o⟩)
  · have r := ext.2 u
    intro z
    change Entry m (f u.succ) p z ↔ z = ρ u
    constructor
    · rintro ⟨w,ord,inside⟩
      obtain ⟨a,b,v,t,q,ord',e⟩ := ((r w).mp inside).2
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ord ord'
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective q hp
      exact (read u _).mp e
    · rintro rfl
      exact entry_result h paired r lp (low u) (fun _ o => ⟨_,_,_,_,hp,o,(read u _).mpr rfl⟩)

include h in
private theorem all {φ : HF.Formula (n+1)} {f : Fin (n+1) → V}
    (paired : Paired m U) (ext : Extend m U fs f) (a : Truth m U f φ A)
    (r : Result m U .all A A R) : Truth m U fs (.all φ) R := by
  intro x ρ hx low read
  apply (r.at_point hx).trans
  have at_pair (u) (hu : m u U) (p) (hp : Ordered m u x p) :=
    a p _ (paired hu hx hp) (Fin.cases hu low) (extend_read h paired ext hx hu low hp read)
  constructor
  · intro good u hu
    obtain ⟨p,hp,hg⟩ := good u hu
    exact (at_pair u hu p hp).mp hg
  · intro good u hu
    obtain ⟨p,hp⟩ := Theory.Sets.orderedPair h u x
    exact ⟨p,hp,(at_pair u hu p hp).mpr (good u hu)⟩

namespace Certificate

variable (C : Certificate m U W e)
include h C

/-- A single set R interprets φ on the graph assignment fs, and its
image interprets the same formula on the transported assignment. -/
private theorem expression (pairedU : Paired m U) (pairedW : Paired m W)
    (φ : HF.Formula n) (sub : ∀ i, Sub m U (fs i)) :
    ∃ R, Sub m U R ∧ Truth m U fs φ R ∧ Truth m W (e ∘ fs) φ (e R) := by
  have self : Sub m U U := fun _ => id
  induction φ with
  | bot =>
    have r := result h U .bot U U
    exact ⟨_,r.sub,bot r,bot (C.preserve _ _ _ _ self self r)⟩
  | eq i j =>
    have r := result h U .eq (fs i) (fs j)
    exact ⟨_,r.sub,eq r,eq (C.preserve _ _ _ _ (sub i) (sub j) r)⟩
  | mem i j =>
    have r := result h U .mem (fs i) (fs j)
    exact ⟨_,r.sub,mem r,mem (C.preserve _ _ _ _ (sub i) (sub j) r)⟩
  | imp φ ψ ih jh =>
    obtain ⟨a,sa,ta,ta'⟩ := ih sub
    obtain ⟨b,sb,tb,tb'⟩ := jh sub
    have r := result h U .imp a b
    exact ⟨_,r.sub,imp ta tb r,imp ta' tb' (C.preserve _ _ _ _ sa sb r)⟩
  | @all k φ ih =>
    let f : Fin (k+1) → V := Fin.cases (make h U .first U U)
      (fun i => make h U .lift (fs i) (fs i))
    have r₀ := result h U .first U U
    have r₁ (i) := result h U .lift (fs i) (fs i)
    have ext : Extend m U fs f := ⟨⟨U,r₀⟩,r₁⟩
    have ext' : Extend m W (e ∘ fs) (e ∘ f) :=
      ⟨⟨e U,C.preserve _ _ _ _ self self r₀⟩,
        fun i => C.preserve _ _ _ _ (sub i) (sub i) (r₁ i)⟩
    obtain ⟨a,sa,ta,ta'⟩ := ih (fs := f) (Fin.cases r₀.sub fun i => (r₁ i).sub)
    have r := result h U .all a a
    exact ⟨_,r.sub,all h pairedU ext ta r,
      all h pairedW ext' ta' (C.preserve _ _ _ _ sa sa r)⟩

omit C in
private theorem constants (paired : Paired m U) {ρ : Fin n → V} (low : ∀ i, m (ρ i) U)
    (defs : ∀ i, Result m U .const (ρ i) (ρ i) (fs i)) {x} (hx : m x U) :
    Reads m fs x ρ := by
  intro i y
  constructor
  · rintro ⟨w,p,mem⟩
    obtain ⟨z,q⟩ := (((defs i) w).mp mem).2
    exact (Omega.ordered_injective p q).2
  · rintro rfl
    exact entry_result h paired (defs i) hx (low i) (fun _ p => ⟨_,p⟩)

/-- Finite preservation of operations on sets of pairs gives full
elementarity in the ordinary pure language between these two ranks. -/
theorem elementary (transU : ∀ {x y}, m y U → m x y → m x U)
    (pairedU : Paired m U) (pairedW : Paired m W) (inh : ∃ x, m x U)
    (φ : HF.Formula n) (ρ : Fin n → V) (low : ∀ i, m (ρ i) U) :
    Eval Eq m (fun x => m x U) φ ρ ↔ Eval Eq m (fun x => m x W) φ (e ∘ ρ) := by
  obtain ⟨x,hx⟩ := inh
  let fs (i : Fin n) := make h U .const (ρ i) (ρ i)
  have defs (i) : Result m U .const (ρ i) (ρ i) (fs i) := result h U .const (ρ i) (ρ i)
  have sub (i) : Sub m U (ρ i) := fun _ hm => transU (low i) hm
  have defs' (i) : Result m W .const ((e ∘ ρ) i) ((e ∘ ρ) i) ((e ∘ fs) i) :=
    C.preserve _ _ _ _ (sub i) (sub i) (defs i)
  have low' (i) : m ((e ∘ ρ) i) W := C.low _ (low i)
  obtain ⟨R,s,r,r'⟩ := C.expression h (fs := fs) pairedU pairedW φ (fun i => (defs i).sub)
  exact (r x ρ hx low (constants h pairedU low defs hx)).symm.trans
    ((C.member x R hx s).trans (r' _ _ (C.low _ hx) low'
      (constants h pairedW low' defs' (C.low _ hx))))

end Certificate
end WA0Beeper.DoughertyJech.Embeddings.Relations
