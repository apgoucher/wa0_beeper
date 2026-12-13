import WA0Beeper.Theory.Arithmetic

/-! A concrete pure-set reading of the numerical consequences. Membership
in every inductive set defines a natural number. Addition and multiplication
use finite Kuratowski-pair graphs, with the second operand as the iteration
length. Extracted from `laver_wa0/VonNeumannArithmetic.lean`. -/
namespace LaverWA0.VonNeumannArithmetic

open SetArithmetic (Symbols Form Holds two three rename)

private def neg {n} (a : Form n) : Form n := .imp a .bot
def andF {n} (a b : Form n) : Form n := neg (.imp a (neg b))
def orF {n} (a b : Form n) : Form n := .imp (neg a) b
private def iffF {n} (a b : Form n) : Form n := andF (.imp a b) (.imp b a)
def ex {n} (a : Form (n+1)) : Form n := neg (.all (neg a))

def empty {n} (a : Fin n) : Form n := .all (neg (.mem 0 a.succ))
def successor {n} (x y : Fin n) : Form n :=
  .all (iffF (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))

private def inductiveSet {n} (a : Fin n) : Form n :=
  andF (ex (andF (empty 0) (.mem 0 a.succ)))
    (.all (.imp (.mem 0 a.succ) (ex (andF (successor 1 0) (.mem 0 a.succ.succ)))))

def number {n} (x : Fin n) : Form n :=
  .all (.imp (inductiveSet 0) (.mem x.succ 0))

def doubleton {n} (x y p : Fin n) : Form n :=
  .all (iffF (.mem 0 p.succ) (orF (.eq 0 x.succ) (.eq 0 y.succ)))

/-- p={{x},{x,y}}. Singleton and unordered pair are witnesses in this formula. -/
def ordered {n} (x y p : Fin n) : Form n :=
  ex (ex (andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 p.succ.succ))))

def entry {n} (g x y : Fin n) : Form n :=
  ex (andF (ordered x.succ y.succ 0) (.mem 0 g.succ))

def functional {n} (g : Fin n) : Form n :=
  .all (.all (.all (.imp (entry g.succ.succ.succ 2 1) (.imp (entry g.succ.succ.succ 2 0) (.eq 1 0)))))

private def steps {n} (step : Form 3) (g x y : Fin n) : Form n :=
  .all (.imp (.mem 0 y.succ) (ex (ex (ex
    (andF (entry g.succ.succ.succ.succ 3 2) (andF (successor 3 1)
      (andF (rename (three x.succ.succ.succ.succ 2 0) step) (entry g.succ.succ.succ.succ 1 0))))))))

private def iterate {n} (base : Form 2) (step : Form 3) (x y z : Fin n) : Form n :=
  ex (ex (ex (andF (empty 1) (andF (rename (two x.succ.succ.succ 0) base)
    (andF (entry 2 1 0) (andF (entry 2 y.succ.succ.succ z.succ.succ.succ)
      (andF (functional 2) (steps step 2 x.succ.succ.succ y.succ.succ.succ))))))))

private def arithmetic {n} (base : Form 2) (step : Form 3) (x y z : Fin n) : Form n :=
  andF (number x) (andF (number y) (andF (number z) (iterate base step x y z)))

def plus {n} (x y z : Fin n) : Form n := arithmetic (.eq 0 1) (successor 1 2) x y z
private def times {n} (x y z : Fin n) : Form n := arithmetic (empty 1) (plus 1 0 2) x y z

def symbols : Symbols := ⟨number 0,empty 0,successor 0 1,plus 0 1 2,times 0 1 2⟩

variable {A : Type*} (m : A → A → Prop)

def Empty (a : A) := ∀ u, ¬ m u a
def Succ (a b : A) := ∀ u, m u b ↔ m u a ∨ u = a
def InductiveSet (a : A) := (∃ z, Empty m z ∧ m z a) ∧ ∀ x, m x a → ∃ y, Succ m x y ∧ m y a
def Number (x : A) := ∀ a, InductiveSet m a → m x a
def Doubleton (x y p : A) := ∀ a, m a p ↔ a = x ∨ a = y
def Ordered (x y p : A) := ∃ s t, Doubleton m x x s ∧ Doubleton m x y t ∧ Doubleton m s t p
def Entry (g x y : A) := ∃ p, Ordered m x y p ∧ m p g
def Functional (g : A) := ∀ x y z, Entry m g x y → Entry m g x z → y = z
def Steps (step : A → A → A → Prop) (g x y : A) :=
  ∀ i, m i y → ∃ v k w, Entry m g i v ∧ Succ m i k ∧ step x v w ∧ Entry m g k w

def Iterates (base : A → A → Prop) (step : A → A → A → Prop) (x y z : A) :=
  ∃ g q initial, Empty m q ∧ base x initial ∧ Entry m g q initial ∧ Entry m g y z ∧
    Functional m g ∧ Steps m step g x y

def Sum (x y z : A) :=
  Number m x ∧ Number m y ∧ Number m z ∧ Iterates m Eq (fun _ => Succ m) x y z
def Product (x y z : A) :=
  Number m x ∧ Number m y ∧ Number m z ∧ Iterates m (fun _ => Empty m) (fun a v w => Sum m v a w) x y z

private theorem first_second {m : A → A → Prop} {x y u v t : A} (a : Ordered m x y t) (b : Ordered m u v t) :
    x = u ∧ (y = u ∨ y = v) := by
  obtain ⟨s,r,hs,hr,ht⟩ := a
  obtain ⟨w,k,hw,hk,hu⟩ := b
  have single := (hu s).mp ((ht s).mpr (Or.inl rfl))
  have pair := (hu r).mp ((ht r).mpr (Or.inr rfl))
  constructor
  · have h : m u s := single.elim (fun e => e.symm ▸ (hw _).mpr (Or.inl rfl))
      (fun e => e.symm ▸ (hk _).mpr (Or.inl rfl))
    exact (((hs _).mp h).elim id id).symm
  · have h := (hr y).mpr (Or.inr rfl)
    rcases pair with rfl | rfl
    · exact Or.inl (((hw _).mp h).elim id id)
    · exact (hk _).mp h

/-- A Kuratowski code determines its two coordinates for any membership relation. -/
theorem Ordered.injective {m : A → A → Prop} {x y u v t : A} (a : Ordered m x y t) (b : Ordered m u v t) :
    x = u ∧ y = v := by
  obtain ⟨rfl,h⟩ := first_second a b
  refine ⟨rfl,?_⟩
  rcases h with rfl | e
  · exact ((first_second b a).2.elim id id).symm
  · exact e

theorem eval_and {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (andF p q) ρ ↔ Holds m p ρ ∧ Holds m q ρ := by change (¬ (_ → ¬ _)) ↔ _; tauto
theorem eval_or {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (orF p q) ρ ↔ Holds m p ρ ∨ Holds m q ρ := by change (¬ _ → _) ↔ _; tauto
private theorem eval_iff {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (iffF p q) ρ ↔ (Holds m p ρ ↔ Holds m q ρ) := by
  rw [iffF,eval_and]; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem eval_ex {n} (p : Form (n+1)) (ρ : Fin n → A) :
    Holds m (ex p) ρ ↔ ∃ x, Holds m p (Fin.cases x ρ) := by
  change (¬ ∀ x, True → ¬ Holds m p (Fin.cases x ρ)) ↔ _; simp
theorem eval_all {n} (p : Form (n+1)) (ρ : Fin n → A) :
    Holds m (.all p) ρ ↔ ∀ x, Holds m p (Fin.cases x ρ) := by
  change (∀ x, True → _) ↔ _; simp
theorem eval_imp {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (.imp p q) ρ ↔ (Holds m p ρ → Holds m q ρ) := Iff.rfl
theorem eval_eq {n} (x y : Fin n) (ρ : Fin n → A) : Holds m (.eq x y) ρ ↔ ρ x = ρ y := Iff.rfl
theorem eval_mem {n} (x y : Fin n) (ρ : Fin n → A) : Holds m (.mem x y) ρ ↔ m (ρ x) (ρ y) := Iff.rfl
theorem eval_empty {n} (x : Fin n) (ρ : Fin n → A) : Holds m (empty x) ρ ↔ Empty m (ρ x) := by
  rw [empty,eval_all]; rfl
theorem eval_succ {n} (x y : Fin n) (ρ : Fin n → A) : Holds m (successor x y) ρ ↔ Succ m (ρ x) (ρ y) := by
  simp only [successor,eval_all,eval_iff,eval_or,eval_mem,eval_eq,Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_number {n} (x : Fin n) (ρ : Fin n → A) : Holds m (number x) ρ ↔ Number m (ρ x) := by
  simp only [number,inductiveSet,eval_all,eval_imp,eval_and,eval_ex,eval_mem,eval_empty,eval_succ,
    Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_doubleton {n} (x y p : Fin n) (ρ : Fin n → A) :
    Holds m (doubleton x y p) ρ ↔ Doubleton m (ρ x) (ρ y) (ρ p) := by
  simp only [doubleton,eval_all,eval_iff,eval_or,eval_mem,eval_eq,Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_ordered {n} (x y p : Fin n) (ρ : Fin n → A) :
    Holds m (ordered x y p) ρ ↔ Ordered m (ρ x) (ρ y) (ρ p) := by
  simp only [ordered,eval_ex,eval_and,eval_doubleton,Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_entry {n} (g x y : Fin n) (ρ : Fin n → A) :
    Holds m (entry g x y) ρ ↔ Entry m (ρ g) (ρ x) (ρ y) := by
  simp only [entry,ordered,eval_ex,eval_and,eval_doubleton,eval_mem,Fin.cases_zero,Fin.cases_succ]; rfl

theorem eval_functional {n} (g : Fin n) (ρ : Fin n → A) :
    Holds m (functional g) ρ ↔ Functional m (ρ g) := by
  simp only [functional,eval_all,eval_imp,eval_eq,eval_entry,Fin.cases_zero,Fin.cases_succ]; rfl
private theorem eval_steps {n} (step : Form 3) (g x y : Fin n) (ρ : Fin n → A) :
    Holds m (steps step g x y) ρ ↔ Steps m (fun a b c => Holds m step (three a b c)) (ρ g) (ρ x) (ρ y) := by
  simp only [steps,eval_all,eval_imp,eval_mem,eval_ex,eval_and,eval_entry,eval_succ,SetArithmetic.holds_rename,
    Fin.cases_zero,Fin.cases_succ]
  unfold Steps
  apply forall_congr'; intro i
  apply imp_congr_right; intro _
  repeat' (apply exists_congr; intro _)
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_left; intro _
  apply Iff.of_eq; apply congrArg (Holds m step); funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

private theorem eval_iter {n} (base : Form 2) (step : Form 3) (x y z : Fin n) (ρ : Fin n → A) :
    Holds m (iterate base step x y z) ρ ↔ Iterates m (fun a b => Holds m base (two a b))
      (fun a b c => Holds m step (three a b c)) (ρ x) (ρ y) (ρ z) := by
  simp only [iterate,eval_ex,eval_and,eval_entry,eval_empty,eval_functional,eval_steps,SetArithmetic.holds_rename,
    Fin.cases_zero,Fin.cases_succ]
  unfold Iterates
  repeat' (apply exists_congr; intro _)
  apply and_congr_right; intro _
  apply and_congr_left; intro _
  apply Iff.of_eq; apply congrArg (Holds m base); funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem eval_sum {n} (x y z : Fin n) (ρ : Fin n → A) : Holds m (plus x y z) ρ ↔ Sum m (ρ x) (ρ y) (ρ z) := by
  simp only [plus, arithmetic,eval_and,eval_number,eval_iter,eval_succ,eval_eq]; rfl

/-- The five formulas read the standard set concepts and the indicated
iteration order in every membership structure. -/
theorem symbols_spec :
    (∀ x, Holds m symbols.domain (fun _ => x) ↔ Number m x) ∧
    (∀ x, Holds m symbols.zero (fun _ => x) ↔ Empty m x) ∧
    (∀ x y, Holds m symbols.succ (two x y) ↔ Succ m x y) ∧
    (∀ x y z, Holds m symbols.add (three x y z) ↔ Sum m x y z) ∧
    (∀ x y z, Holds m symbols.mul (three x y z) ↔ Product m x y z) := by
  refine ⟨fun x => eval_number ..,fun x => eval_empty ..,fun x y => eval_succ ..,
    fun x y z => eval_sum ..,?_⟩
  intro x y z
  simp only [symbols,times,arithmetic,eval_and,eval_number,eval_iter,eval_empty,eval_sum]; rfl

end LaverWA0.VonNeumannArithmetic

namespace LaverWA0.ArithmeticPath
abbrev canonical := VonNeumannArithmetic.symbols
end LaverWA0.ArithmeticPath
