import WA0Beeper.Compiler.Execution

/-! Introduction of a closed implication with a formal argument and caller.
The raw membership projection returns the smallness mark of its receipt. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily signature)
open MovePullFunding (Base)
open MoveEntryOwner (Obj rename)
open MoveEntryReserve (Image Save Paid idle save)
open MoveEntryPort (Rows)
open MoveFundedCutRows (budget)
open MoveStructuralCutTransport (Program)

variable {A : BinaryFamily} {m V : Nat} {Q : Obj m → Obj m → Prop} {s t u : Base m V}
    {E : Evidence m V} {k : Cell} {S T : Ty m}
    {body : Op} {L R : Program} {a : Nat} {i : Fin (V+1)}

def Implements (A : BinaryFamily) (Q : Obj m → Obj m → Prop) (s : Base m V) (T : Ty m) (L : Program)
    (body : Op) (caps : Caps m) :=
  ∀ gs w, Image A gs s w → Paid A L w →
    ∀ G : Evidence m V, Keeps A G →
    (∀ z ∈ caps, G w (z.1.map A gs) z.2) →
    ∀ args, Supply G w (T.map A gs) args → Checked A Q G w body (args ++ cells caps)

/-- Compile an allocation under abstract references. Closure creation
checks the body once. The tail gets its actual slot as a new reference. -/
theorem allocate {xs : List Cell} {next : Op} {caps : Caps m} {ids : List Nat}
    (keep : Keeps A E) (push : Save A s t u i a L R (fun _ => True))
    (rank : i.val = T.rank) (mode : Callable T)
    (lookup : fetch xs ids = some (cells caps))
    (captures : ∀ z ∈ caps, E s z.1 z.2)
    (good : Implements A Q u T R body caps)
    (tail : ∀ G : Evidence m V, Keeps A G → (∀ w P b, E w P b → G w P b) →
      G t T (.fn s.budget.val body (cells caps)) →
      Checked A Q G t next (.fn s.budget.val body (cells caps) :: xs)) :
    Checked A Q E s (.alloc body ids next) xs := by
  have rows : Rows A [a] s t V := fun j _ => push.leftRows j
  apply Checked.alloc (S := T) (caps := caps) R push.leftDrop rows mode rank
    ⟨push.edge,push.low⟩ push.saved lookup _ good tail
  intro z hz
  have cap := keep.move (t := u) (fs := []) (captures z hz) (fun j _ => push.rightRows j)
  rwa [Ty.map_nil] at cap

/-- With the receipt and the result continuation formal, this body
only issues a mark and returns it. No descriptor occurs in the rule. -/
theorem projectBody (A : BinaryFamily) (s : Base m V) (x c : Obj m) :
    Implements A Q s (.arr (.mem x c) (.small x c)) idle project [] := by
  intro gs w _ _ G _ _ args supplied
  change Supply G w (.arr (.mem (rename A gs x) (rename A gs c))
    (.small (rename A gs x) (rename A gs c))) args at supplied
  cases supplied with
  | imp token caller =>
    apply Checked.rawSmall rfl token
    intro H _ old mark
    exact Checked.call rfl rfl (old _ _ _ caller) (.ret mark)

/-- Allocate a closed function and deliver it to the actual caller.
The body is typed in a separate reserve with both inputs formal. -/
theorem implication (keep : Keeps A E) (wide : (Ty.arr S T).rank ≤ V)
    (paid : Paid A (budget idle R) s) (caller : E s (.kont (.arr S T)) k)
    (fixed : ∀ a, (s.coords 0).val ≤ signature m a → (Ty.arr S T).map A [a] = .arr S T)
    (inner : ∀ u : Base m V, u.coords = s.coords → Implements A Q u (.arr S T) R body []) :
    Checked A Q E s (.alloc body [] (.call 1 [0])) [k] := by
  let i : Fin (V+1) := ⟨(Ty.arr S T).rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,g,push⟩ := save paid i
  have rows : Rows A [g] s t V := fun j _ => push.leftRows j
  apply Checked.alloc (S := .arr S T) (caps := []) R push.leftDrop rows trivial
    (show i.val = _ from rfl) ⟨push.edge,push.low⟩ push.saved rfl
  · simp
  · exact inner u (funext push.rightRows)
  · intro G _ old value
    have k' := keep.move (t := t) (fs := [g]) caller (fun j _ => push.leftRows j)
    change E t (.kont ((Ty.arr S T).map A [g])) k at k'
    rw [fixed g (lower push)] at k'
    exact Checked.call rfl rfl (old _ _ _ k') (.ret value)

abbrev arrow (x c : Obj m) := Ty.arr (.mem x c) (.small x c)

end LaverWA0.MoveLive

/-! The declaration laws in curried form. At every future live subject
the two projections consume a formal receipt. The reverse implication
takes the smallness proof first and saves it while waiting for the
payload. None of these programs depends on the syntax of the descriptor. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Within rename)
open MoveEntryReserve (Image Paid idle)
open MovePullFunding (Base)
open MoveFundedCutRows (budget)
open MoveStructuralCutTransport (Program)

variable {A : BinaryFamily} {m V : Nat} {s t : Base m V} {Q : Obj m → Obj m → Prop}
    {fs : List Nat}

theorem atImage {c : Obj m} (h : Within (s.coords 0) c) (image : Image A fs s t) :
    Within (t.coords 0) (rename A fs c) := by
  rw [image.row]
  apply h.keep
  rw [← image.row]
  exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside

def issueCode : Op := .pack 0 (.call 2 [0])
def saveGuard : Op := .alloc issueCode [0] (.call 2 [0])
def issueProfile := budget idle idle
def guardProfile := budget idle issueProfile

/-- A producer receives just its caller. Its grade is a finite program
profile that may be chosen before the caller and the assignment. -/
def Produces (A : BinaryFamily) (Q : Obj m → Obj m → Prop) (s : Base m V)
    (T : Ty m) (L : Program) (op : Op) : Prop :=
  ∀ (E : Evidence m V) (k : Cell), Keeps A E → Paid A L s → E s (.kont T) k →
    Checked A Q E s op [k]

def give (body : Op) := Op.alloc body [] (.call 1 [0])

def Laws (A : BinaryFamily) (Q : Obj m → Obj m → Prop) (s : Base m V) (x c : Obj m)
    (P : Ty m) : Prop :=
  Produces A Q s (.arr (.mem x c) (.small x c)) (budget idle idle) (give project) ∧
  Produces A Q s (.arr (.mem x c) P) (budget idle idle) (give (.unpack 0 1)) ∧
  Produces A Q s (.arr (.small x c) (.arr P (.mem x c))) (budget idle guardProfile) (give saveGuard)

end LaverWA0.MoveLive

/-! Translation preserves the arithmetic fragment. -/
namespace LaverWA0.MoveDynamicNumericalExit

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open Item1SchemaChallenge (sig)

theorem translatedArithmetic {B F} (p : Formula sig B F)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic p) : Arithmetic (NumericalEndpoint.translate p) := by
  induction p with
  | truth | falsum => trivial
  | rel => exact ar.elim
  | equal => cases ar; rfl
  | neg _ ih => exact ih ar
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih ar.1,jh ar.2⟩
  | forallE s p ih | existsE s p ih => obtain ⟨rfl,h⟩ := ar; exact ⟨rfl,ih h⟩

end LaverWA0.MoveDynamicNumericalExit

/-! Arithmetic PA leaves and numerical challengers use opposite signs
of the same type reader. The signatures precede the choice of table. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness
open Item1SchemaChallenge (sig fullModel)
open NumericalEndpoint (standardModel)

/-- PA induction is evaluated over all standard numbers. Its arithmetical
instance, including the closure of its parameters, has a positive sign. -/
theorem pa_positive {m : Nat} {p : Sentence language} (h : ScopeArithmetic.PA p) :
    Positive (read p (empty m) (empty m)) := by
  apply positive_sentence p (ScopeArithmetic.supported h)
  cases h with
  | nonzero => exact Nat.succ_ne_zero
  | injective => exact fun _ _ h => Nat.succ.inj h
  | predecessor =>
    rintro (_ | n)
    · exact .inl rfl
    · exact .inr ⟨n,rfl⟩
  | addZero => exact Nat.add_zero
  | addSucc => exact Nat.add_succ
  | mulZero => exact Nat.mul_zero
  | mulSucc => exact Nat.mul_succ
  | induction p _ _ =>
    exact @ScopeArithmetic.induction_standard standardModel id Function.surjective_id rfl
      (fun _ => rfl) _ p

/-- A false numerical conclusion supplies a refutation at its exact
three-sorted translation, including an empty leading existential block. -/
theorem numerical_negative {m : Nat} {e : Sentence sig} (a : RawEndpoint.SigmaOne e)
    (h : ¬ e.TrueIn fullModel) :
    Negative (read (NumericalEndpoint.translate e) (empty m) (empty m)) :=
  negative_sentence _ (MoveDynamicNumericalExit.translatedArithmetic e a.arithmetic)
    (fun truth => h ((NumericalEndpoint.standard_truth e).mp truth))

end LaverWA0.MoveLive

/-! The numerical test is chosen at the type of the translated
conclusion. A closed producer need only accept a formal caller. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness
open Item1SchemaChallenge (sig fullModel)
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj)
open MoveEntryReserve (Paid idle)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)

variable {m V : Nat} {s : Base m V} {A : BinaryFamily} {Q : Obj m → Obj m → Prop}
    {S : Ty m} {L : Program} {op : Op}

def returnFact : Op := .grant (.call 1 [0])

theorem returnPositive (h : Positive S) : Produces A Q s S idle returnFact := by
  intro E k _ _ caller
  refine Checked.grant h ?_
  intro G _ old proof
  exact .call rfl rfl (old _ _ _ caller) (.ret proof)

/-- A canonical refutation is available at every world. It can be
passed through the same continuation slot as an allocated procedure. -/
theorem reject (bad : Negative S) (paid : Paid A L s)
    (d : Produces A (fun _ _ => False) s S L op) : False := by
  let goal : Obj m → Obj m → Prop := fun _ _ => False
  have caller : Stored A goal s (.kont S) .arith := .arith (positive_kont.mpr bad)
  have cmd := d (Stored A goal) .arith (preserve A goal) paid caller
  obtain ⟨_,_,_,_,_,_,_,_,_,contra⟩ := sound cmd
  exact contra

/-- Program, width and reserve are fixed before the table. Only
assignments and formal caller slots depend on the funded state. -/
def ClosedProducer (p : Sentence language) : Prop :=
  ∃ (V : Nat) (L : Program) (code : Op), ∀ m (s : Base m V),
    Produces WA0Beeper.tables (fun _ _ => False) s (read p (empty m) (empty m)) L code

theorem reply {e : Sentence sig} (a : RawEndpoint.SigmaOne e)
    (d : ClosedProducer (NumericalEndpoint.translate e)) :
    ∃ h, ∀ m, (WA0Beeper.tables m).Meets h → e.TrueIn fullModel := by
  obtain ⟨v,l,code,run⟩ := d
  obtain ⟨h,fund⟩ := MoveEntryRoot.threshold WA0Beeper.tables 0 v l
  refine ⟨h,?_⟩
  intro m large
  obtain ⟨w,paid,_⟩ := fund m large
  by_contra no
  exact reject (numerical_negative a no) paid (run m w)

end LaverWA0.MoveLive
