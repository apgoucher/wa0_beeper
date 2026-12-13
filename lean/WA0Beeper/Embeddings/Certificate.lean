import WA0Beeper.Embeddings.Relations
import WA0Beeper.Theory.Ordinals

/-!
# A first-order certificate on a graph

The input sets U and W may be proper initial segments of the model.
Only the values of g at subsets of U are used. In particular a restriction
of a larger elementary map can serve directly as this certificate.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename)
open WA0Beeper.Choice (Hierarchy)
open WA0Beeper.Theory (TransitiveSet transitiveFormula eval_transitive)

variable {V : Type} {m : V → V → Prop} {j : V → V} {h : SatisfiesZFWA0 m j}
  {H : Hierarchy m} {n : Nat}

namespace Relations

def subF (U A : Fin n) : HF.Formula n := .all (.imp (.mem 0 A.succ) (.mem 0 U.succ))

theorem sub_spec (U A : Fin n) (ρ : Fin n → V) :
    Holds m (subF U A) ρ ↔ Sub m (ρ U) (ρ A) := by
  simp only [subF,eval_all,eval_imp,eval_mem]
  rfl

private def iffF (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

private theorem iff_spec (p q : HF.Formula n) (ρ : Fin n → V) :
    Holds m (iffF p q) ρ ↔ (Holds m p ρ ↔ Holds m q ρ) := by
  rw [iffF,eval_and]
  exact ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩

def resultF (op : Basic) (U A B R : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 R.succ) (andF (.mem 0 U.succ)
    (rename (Fin.cases 0 (three U.succ A.succ B.succ)) (formula op))))

theorem result_spec (op : Basic) (U A B R : Fin n) (ρ : Fin n → V) :
    Holds m (resultF op U A B R) ρ ↔ Result m (ρ U) op (ρ A) (ρ B) (ρ R) := by
  have eq (x : V) : (Fin.cases x ρ : Fin (n+1) → V) ∘ Fin.cases 0 (three U.succ A.succ B.succ) =
      Fin.cases x (three (ρ U) (ρ A) (ρ B)) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl
      (fun j => Fin.cases rfl (fun _ => rfl) j) i)
  simp only [resultF,eval_all,iff_spec,eval_and,eval_mem,holds_rename,eq,formula_spec]
  rfl

private def domain (m : V → V → Prop) (U W g : V) :=
  ∀ A, Sub m U A → ∃ Y, Entry m g A Y ∧ Sub m W Y ∧ (m A U → m Y W) ∧
    ∀ Z, Entry m g A Z → Y = Z

private def membership (m : V → V → Prop) (U _W g : V) :=
  ∀ x y A B, m x U → Sub m U A → Entry m g x y → Entry m g A B → (m x A ↔ m y B)

private def law (m : V → V → Prop) (U W g : V) (op : Basic) :=
  ∀ A B R X Y Z, Sub m U A → Sub m U B → Result m U op A B R →
    Entry m g A X → Entry m g B Y → Entry m g R Z → Result m W op X Y Z

private def domainF : HF.Formula 3 :=
  .all (.imp (subF 1 0) <| ex <|
    andF (entry 4 1 0) <| andF (subF 3 0) <| andF (.imp (.mem 1 2) (.mem 0 3))
      (.all (.imp (entry 5 2 0) (.eq 1 0))))

private def membershipF : HF.Formula 3 :=
  .all <| .all <| .all <| .all <| .imp (.mem 3 4) <| .imp (subF 4 1) <|
    .imp (entry 6 3 2) <| .imp (entry 6 1 0) (iffF (.mem 3 1) (.mem 2 0))

private def lawF (op : Basic) : HF.Formula 3 :=
  .all <| .all <| .all <| .all <| .all <| .all <|
    .imp (subF 6 5) <| .imp (subF 6 4) <| .imp (resultF op 6 5 4 3) <|
    .imp (entry 8 5 2) <| .imp (entry 8 4 1) <| .imp (entry 8 3 0) (resultF op 7 2 1 0)

private theorem domain_spec (U W g : V) :
    Holds m domainF (three U W g) ↔ domain m U W g := by
  simp only [domainF,eval_all,eval_ex,eval_and,eval_imp,eval_eq,eval_mem,sub_spec,eval_entry]
  rfl

private theorem membership_spec (U W g : V) :
    Holds m membershipF (three U W g) ↔ membership m U W g := by
  simp only [membershipF,eval_all,eval_imp,iff_spec,eval_mem,sub_spec,eval_entry]
  rfl

private theorem law_spec (op : Basic) (U W g : V) :
    Holds m (lawF op) (three U W g) ↔ law m U W g op := by
  simp only [lawF,eval_all,eval_imp,sub_spec,result_spec,eval_entry]
  rfl

private def allOps (p : Basic → HF.Formula n) : HF.Formula n :=
  andF (p .bot) <| andF (p .imp) <| andF (p .eq) <| andF (p .mem) <|
    andF (p .all) <| andF (p .first) <| andF (p .lift) (p .const)

private theorem allOps_spec (p : Basic → HF.Formula n) (ρ : Fin n → V) :
    Holds m (allOps p) ρ ↔ ∀ op, Holds m (p op) ρ := by
  simp only [allOps,eval_and]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩ op
    cases op <;> assumption
  · exact fun t => ⟨t _,t _,t _,t _,t _,t _,t _,t _⟩

/-- In slots 0, 1 and 2 are U, W and the graph g. -/
def certificateFormula : HF.Formula 3 :=
  andF (transitiveFormula 0) (andF domainF (andF membershipF (allOps lawF)))

private theorem certificate_spec (U W g : V) :
    Holds m certificateFormula (three U W g) ↔ TransitiveSet m U ∧ domain m U W g ∧
      membership m U W g ∧ ∀ op, law m U W g op := by
  simp only [certificateFormula,eval_and,eval_transitive,domain_spec,membership_spec,
    allOps_spec,law_spec]
  rfl

variable {U W : V} {e : V → V}

/-- Give arbitrary values off the power set of U. The graph can already
have values there, and these play no role in the certificate. -/
theorem certificate_of_formula (U W g : V)
    (evidence : Holds m certificateFormula (three U W g)) :
    ∃ e, Certificate m U W e ∧ ∀ x, Sub m U x → ∀ y, Entry m g x y ↔ e x = y := by
  classical
  obtain ⟨tr,d,mem,pres⟩ := (certificate_spec U W g).mp evidence
  let e (x : V) := if hx : Sub m U x then (d x hx).choose else x
  have spec (x : V) (hx : Sub m U x) : Entry m g x (e x) ∧ Sub m W (e x) ∧
      (m x U → m (e x) W) ∧ ∀ z, Entry m g x z → e x = z := by
    simp only [e,dif_pos hx]
    exact (d x hx).choose_spec
  have sub (x) (hx : m x U) : Sub m U x := tr x hx
  refine ⟨e,⟨fun x hx => (spec x (sub x hx)).2.2.1 hx,fun x hx => (spec x hx).2.1,?_,?_⟩,
    fun x hx z => ⟨(spec x hx).2.2.2 z, fun eq => eq ▸ (spec x hx).1⟩⟩
  · intro x A hx hA
    exact mem x _ A _ hx hA (spec x (sub x hx)).1 (spec A hA).1
  · intro op A B R hA hB hr
    exact pres op A B R _ _ _ hA hB hr (spec A hA).1 (spec B hB).1 (spec R hr.sub).1

theorem formula_of_certificate (C : Certificate m U W e)
    (trans : ∀ {x y}, m y U → m x y → m x U)
    (g : V) (graph : ∀ x, Sub m U x → ∀ y, Entry m g x y ↔ e x = y) :
    Holds m certificateFormula (three U W g) := by
  have tr : TransitiveSet m U := fun _ hx _ => trans hx
  apply (certificate_spec U W g).mpr
  refine ⟨tr,?_,?_,?_⟩
  · intro x hx
    exact ⟨_,(graph x hx _).mpr rfl,C.sub _ hx,C.low _,fun y => (graph x hx y).mp⟩
  · intro x y A B hx hA xy ab
    rw [← (graph x (tr x hx) y).mp xy,← (graph A hA B).mp ab]
    exact C.member _ _ hx hA
  · intro op A B R X Y Z hA hB hr a b r
    rw [← (graph A hA X).mp a,← (graph B hB Y).mp b,← (graph R hr.sub Z).mp r]
    exact C.preserve op A B R hA hB hr

end Relations

open Relations

/-- Every elementary map of the model supplies certificates on all
sets, in particular on any chosen rank. -/
theorem Map.certificate (a : Map h H) (U : V) : Certificate m U (a.fn U) a.fn where
  low := fun _ => (a.member ..).mp
  sub := by
    intro A hA
    have d := (a.elem (subF 0 1) (two U A)).mp ((sub_spec ..).mpr hA)
    exact (sub_spec ..).mp d
  member := fun _ _ _ _ => a.member ..
  preserve := by
    intro op A B R _ _ hr
    let ρ : Fin 4 → V := Fin.cases U (three A B R)
    have d := (a.elem (resultF op 0 1 2 3) ρ).mp ((result_spec ..).mpr hr)
    exact (result_spec ..).mp d

end WA0Beeper.DoughertyJech.Embeddings
