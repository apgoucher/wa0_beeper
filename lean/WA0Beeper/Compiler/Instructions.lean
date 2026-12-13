import WA0Beeper.Compiler.Operands

/-! Open code checks under a list of formal slots. A continuation
accepts one argument. An implication accepts a premise and a result
continuation. A universal binder receives its value at the call site.

Proof cells retain finite code, earlier captures and an allocation
stamp. The instruction evaluator sees no predicate semantics. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Value Obj Tuple Within env)
open MovePullFunding (Base)
open MoveEntryReserve (Image Paid Save idle)
open MoveEntryDecoder (VectorAt Handle)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)
open MoveStructuralCutTransport (Program)

inductive Op where
  | call (address : Nat) (arguments : List Nat)
  | alloc (body : Op) (captures : List Nat) (next : Op)
  | rawSmall (receipt : Nat) (next : Op)
  | declare (next : Op)
  | pack (field : Nat) (next : Op)
  | unpack (receipt caller : Nat)
  | shuffle (indices : List Nat) (drop : Nat) (next : Op)
  | join (next : Op)
  | fields (next : Op)
  | inl (next : Op)
  | inr (next : Op)
  | cases (left right : Op)
  | wrap (next : Op)
  | openWitness (next : Op)
  | grant (next : Op)
  | mark (next : Op)
  | literal (next : Op)
  | challenge (target : Nat)
  | finish (receipt mark : Nat)

inductive Cell where
  | fn (stamp : Nat) (body : Op) (captures : List Cell)
  | numeral (i j : Nat)
  | token (stamp : Nat) (field : Cell)
  | mark (receipt : Cell)
  | fact
  | arith
  | pair (l r : Cell)
  | left (v : Cell)
  | right (v : Cell)
  | witness (v : Cell)

abbrev Evidence (m V : Nat) := Base m V → Ty m → Cell → Prop
abbrev Caps (m : Nat) := List (Ty m × Cell)
def cells {m} (c : Caps m) := c.map Prod.snd

def fetch (xs : List Cell) (is : List Nat) := is.mapM (fun i => xs[i]?)

variable {m V : Nat} {A : BinaryFamily} {s t : Base m V} {S T : Ty m}
    {E G : Evidence m V} {v : Cell} {fs : List Nat} {xs : List Cell}

structure Keeps (A : BinaryFamily) (E : Evidence m V) : Prop where
  move : ∀ {s t : Base m V} {S : Ty m} {v fs}, E s S v → Rows A fs s t S.rank → E t (S.map A fs) v
  convert : ∀ {s : Base m V} {S T : Ty m} {v}, E s S v → Conv A S T → E s T v

/-- Only the signatures of actual arguments are required. The raw
argument is supplied at specialisation, without an origin requirement. -/
inductive Supply (E : Evidence m V) (s : Base m V) : Ty m → List Cell → Prop where
  | ret {S : Ty m} {v : Cell} : E s S v → Supply E s (.kont S) [v]
  | imp {S T : Ty m} {v k : Cell} : E s S v → E s (.kont T) k → Supply E s (.arr S T) [v,k]
  | spec {B F : Ctx} {i : Kind} {p : Formula language (i::B) F}
      {β : Tuple m B} {σ : Tuple m F} {k} (y : Value m i) :
      Live s y → E s (.kont (read p (cons y β) σ)) k →
      Supply E s (.all i p β σ) [k]

theorem Supply.universal {i : Kind} {B F : Ctx} {p : Formula language (i::B) F} {E : Evidence m V} {s : Base m V}
    {b : Tuple m B} {f : Tuple m F} {args : List Cell}
    (input : Supply E s (.all i p b f) args) :
    ∃ (y : Value m i) (k : Cell), args = [k] ∧ Live s y ∧
      E s (.kont (read p (cons y b) f)) k := by
  generalize eq : Ty.all i p b f = W at input
  cases input with
  | ret | imp => contradiction
  | @spec B' F' i' p' b' f' k y live caller =>
    simp only [Ty.all.injEq] at eq
    obtain ⟨rfl,rfl,rfl,hp,hb,hf⟩ := eq
    cases eq_of_heq hp
    have same := congrArg₂ (fun (b : Tuple m _) (f : Tuple m _) => Ty.kont (read p (cons y b) f))
      (eq_of_heq hb) (eq_of_heq hf)
    exact ⟨y,k,rfl,live,same.symm ▸ caller⟩

theorem Supply.convert (keep : Keeps A E) (args : Supply E s S xs) (eq : Conv A S T) :
    Supply E s T xs := by
  cases eq with
  | same => exact args
  | kont h =>
    cases args with
    | ret a => exact .ret (keep.convert a h)
  | arr h k =>
    cases args with
    | imp a b => exact .imp (keep.convert a h) (keep.convert b (.kont k))
  | all _ _ inst =>
    obtain ⟨y,k,rfl,live,caller⟩ := args.universal
    have h := inst [] y
    simp only [atBody_nil] at h
    exact .spec y live (keep.convert caller (.kont h))
  | pair | either | someValue | suspended => cases args

theorem Supply.enter {j : Fin (V+1)} (keep : Keeps A E)
    (h : Supply E s S xs) (r : j.val = S.rank) (atSlot : Entry s t j) :
    Supply E t S xs := by
  have one {T v} (a : E s T v) (low : T.rank < j.val) : E t T v := by
    have rows : Rows A [] s t T.rank :=
      fun i hi => (atSlot.low i (Fin.lt_def.mpr (lt_of_le_of_lt hi low))).symm
    simpa only [Ty.map_nil] using keep.move a rows
  cases h with
  | ret v =>
    simp only [Ty.rank] at r
    exact .ret (one v (by omega))
  | imp v k =>
    simp only [Ty.rank] at r
    exact .imp (one v (by omega)) (one k (by simp only [Ty.rank]; omega))
  | spec y good k =>
    simp only [Ty.rank] at r
    have low : Rows A [] s t 1 := fun i hi => (atSlot.low i (Fin.lt_def.mpr (by omega))).symm
    have here := good.move low (by cases ‹Kind› <;> decide)
    rw [MoveEntryOwner.rename_nil] at here
    exact .spec y here
      (one k (by simp only [Ty.rank,read_rank]; omega))

def Callable : Ty m → Prop
  | .kont .. | .arr .. | .all .. => True
  | _ => False

theorem callable_pos (h : Callable S) : 0 < S.rank := by
  cases S <;> simp [Callable,Ty.rank] at *

theorem Live.any {i : Kind} {x : Value m i} (h : ∀ z, Within z x) (s : Base m V) : Live s x := by
  cases x with
  | number => trivial
  | raw | marked | graph => exact h (s.coords 0)
  | classOf => exact fun {_} j => h (s.coords (high V)) j

theorem Callable.carry {S : Ty m} (a : Callable S) (A : BinaryFamily) (fs : List Nat) :
    Callable (S.map A fs) := by cases S <;> exact a

/-- At pack the smallness mark may be a scope fact, or a proof
supplied to this function as an ordinary formal argument. -/
inductive Guard (E : Evidence m V) (s : Base m V) (xs : List Cell)
    (x : Obj m) (q : VectorAt m V) {F : Ctx} (D : Desc F) (σ : Tuple m F) : Prop where
  | scope : Within (q 0) x → Guard E s xs x q D σ
  | argument {i : Nat} {b : Cell} :
      xs[i]? = some b → E s (.small x (.marked q D σ)) b → Guard E s xs x q D σ

/-- The syntax of an allocation comes with code checked at every
future image, assuming formal references for the captures and inputs.
The identity of the stored body is fixed before any of these inputs. -/
inductive Checked (A : BinaryFamily) {m V : Nat} (Q : Obj m → Obj m → Prop) :
    Evidence m V → Base m V → Op → List Cell → Prop where
  | call {E : Evidence m V} {s : Base m V} {S : Ty m} {f : Cell} {i : Nat} {is : List Nat} {args xs : List Cell} :
      xs[i]? = some f → fetch xs is = some args → E s S f → Supply E s S args →
      Checked A Q E s (.call i is) xs
  | shuffle {E : Evidence m V} {s : Base m V} {xs ys : List Cell}
      {ids : List Nat} {n : Nat} {next : Op} :
      fetch xs ids = some ys → Checked A Q E s next (ys ++ xs.drop n) →
      Checked A Q E s (.shuffle ids n next) xs
  | join {E : Evidence m V} {s : Base m V} {S T : Ty m} {v w : Cell}
      {next : Op} {xs : List Cell} :
      E s S v → E s T w →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.pair S T) (.pair v w) → Checked A Q G s next (.pair v w :: xs)) →
      Checked A Q E s (.join next) (v :: w :: xs)
  | fields {E : Evidence m V} {s : Base m V} {S T : Ty m} {v : Cell}
      {next : Op} {xs : List Cell} :
      E s (.pair S T) v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        ∀ l r, G s S l → G s T r → Checked A Q G s next (l :: r :: xs)) →
      Checked A Q E s (.fields next) (v :: xs)
  | inl {E : Evidence m V} {s : Base m V} {S T : Ty m} {v : Cell}
      {next : Op} {xs : List Cell} :
      E s S v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.either S T) (.left v) → Checked A Q G s next (.left v :: xs)) →
      Checked A Q E s (.inl next) (v :: xs)
  | inr {E : Evidence m V} {s : Base m V} {S T : Ty m} {v : Cell}
      {next : Op} {xs : List Cell} :
      E s T v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.either S T) (.right v) → Checked A Q G s next (.right v :: xs)) →
      Checked A Q E s (.inr next) (v :: xs)
  | cases {E : Evidence m V} {s : Base m V} {S T : Ty m} {v : Cell}
      {left right : Op} {xs : List Cell} :
      E s (.either S T) v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        ∀ u, G s S u → Checked A Q G s left (u :: xs)) →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        ∀ u, G s T u → Checked A Q G s right (u :: xs)) →
      Checked A Q E s (.cases left right) (v :: xs)
  | wrap {E : Evidence m V} {s : Base m V} {B F : Ctx} {i : Kind}
      {p : Formula language (i::B) F} {β : Tuple m B} {σ : Tuple m F}
      {next : Op} {xs : List Cell} {v : Cell} (y : Value m i) :
      Live s y → E s (read p (cons y β) σ) v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.someValue i p β σ) (.witness v) → Checked A Q G s next (.witness v :: xs)) →
      Checked A Q E s (.wrap next) (v :: xs)
  | openWitness {E : Evidence m V} {s : Base m V} {B F : Ctx} {i : Kind}
      {p : Formula language (i::B) F} {β : Tuple m B} {σ : Tuple m F}
      {next : Op} {xs : List Cell} {v : Cell} :
      E s (.someValue i p β σ) v →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        ∀ (y : Value m i) w, Live s y → G s (read p (cons y β) σ) w →
          Checked A Q G s next (w :: xs)) →
      Checked A Q E s (.openWitness next) (v :: xs)
  | grant {E : Evidence m V} {s : Base m V} {T : Ty m} {next : Op} {xs : List Cell} :
      Positive T →
      (∀ G : Evidence m V, Keeps A G → (∀ w U v, E w U v → G w U v) →
        G s T .arith → Checked A Q G s next (.arith :: xs)) →
      Checked A Q E s (.grant next) xs
  | mark {E : Evidence m V} {s : Base m V} {x c : Obj m} {next : Op} {xs : List Cell} :
      MoveLiveNest.IsSmallAt V x c → Within (s.coords 0) c →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.small x c) .fact → Checked A Q G s next (.fact :: xs)) →
      Checked A Q E s (.mark next) xs
  | certify {E : Evidence m V} {s : Base m V} {T : Ty m} {next : Op} {xs : List Cell} :
      Atom A T →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s T .fact → Checked A Q G s next (.fact :: xs)) →
      Checked A Q E s (.mark next) xs
  | consult {E : Evidence m V} {s : Base m V} {B F : Ctx} {p : Formula language B F}
      {β : Tuple m B} {σ : Tuple m F} {j : Nat} {v : Cell} {next : Op} {xs : List Cell} :
      xs[j]? = some v → E s (.suspended p β σ) v →
      (Atom A (.suspended p β σ) ∨ Positive (.suspended p β σ) → Checked A Q E s next xs) →
      Checked A Q E s (.shuffle [] 0 next) xs
  | refl {E : Evidence m V} {s : Base m V} {B F : Ctx} {i : Kind}
      {β : Tuple m B} {σ : Tuple m F} {next : Op} {xs : List Cell} (t : YesMetaZFC.Logic.FirstOrder.Term language B F i) :
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (read (.equal t t) β σ) .fact → Checked A Q G s next (.fact :: xs)) →
      Checked A Q E s (.mark next) xs
  | dataEq {E : Evidence m V} {s : Base m V} {B F : Ctx} {i : Kind}
      {β : Tuple m B} {σ : Tuple m F} {next : Op} {xs : List Cell}
      (t u : YesMetaZFC.Logic.FirstOrder.Term language B F i) :
      valueTerm t = true → valueTerm u = true → t.eval (dataEnv β σ) = u.eval (dataEnv β σ) →
      (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (read (.equal t u) β σ) .fact → Checked A Q G s next (.fact :: xs)) →
      Checked A Q E s (.mark next) xs
  | reveal {E : Evidence m V} {s : Base m V} {x c : Obj m}
      {next : Op} {xs : List Cell} {j : Nat} {v : Cell} :
      xs[j]? = some v → E s (.small x c) v → (MoveLiveNest.IsSmallAt V x c → Checked A Q E s next xs) →
      Checked A Q E s (.shuffle [] 0 next) xs
  | literal {E : Evidence m V} {s : Base m V} {i j : Nat} {next : Op} {xs : List Cell} :
      i < j → (∀ G : Evidence m V, Keeps A G → (∀ w U b, E w U b → G w U b) →
        G s (.mem (.raw (.numeral i)) (.raw (.numeral j))) (.numeral i j) →
          Checked A Q G s next (.numeral i j :: xs)) →
      Checked A Q E s (.literal next) xs
  | memberOfNumeral {E : Evidence m V} {s : Base m V} {x : Obj m} {j : Nat}
      {next : Op} {xs : List Cell} {k : Nat} {v : Cell} :
      xs[k]? = some v → E s (.mem x (.raw (.numeral j))) v →
      (∀ i : Nat, x = .raw (.numeral i) → i < j → Checked A Q E s next xs) →
      Checked A Q E s (.shuffle [] 0 next) xs
  | equate {E : Evidence m V} {s : Base m V} {B F : Ctx} {i : Kind}
      {β : Tuple m B} {σ : Tuple m F} {next : Op} {xs : List Cell} {v : Cell} {j : Nat}
      (t u : YesMetaZFC.Logic.FirstOrder.Term language B F i) :
      valueTerm t = true → valueTerm u = true → xs[j]? = some v →
      E s (read (.equal t u) β σ) v →
      (t.eval (dataEnv β σ) = u.eval (dataEnv β σ) → Checked A Q E s next xs) →
      Checked A Q E s (.shuffle [] 0 next) xs
  | challenge {E : Evidence m V} {s : Base m V} {T : Ty m} {v : Cell} {i : Nat} {xs : List Cell} :
      xs[i]? = some v → E s T v → Negative T →
      Checked A Q E s (.challenge i) xs
  | finish {E : Evidence m V} {s : Base m V} {x c : Obj m} {v proof : Cell} {i j : Nat} {xs : List Cell} :
      xs[i]? = some v → xs[j]? = some proof →
      E s (.mem x c) v → E s (.small x c) proof → Q x c →
      Checked A Q E s (.finish i j) xs
  | rawSmall {E : Evidence m V} {s : Base m V} {x c : Obj m} {v : Cell} {i : Nat} {xs : List Cell} {next : Op} :
      xs[i]? = some v → E s (.mem x c) v →
      (∀ G : Evidence m V, Keeps A G → (∀ u T a, E u T a → G u T a) →
        G s (.small x c) (.mark v) → Checked A Q G s next (.mark v :: xs)) →
      Checked A Q E s (.rawSmall i next) xs
  | declare {E : Evidence m V} {s t : Base m V} {next : Op} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {a : Nat} :
      t.budget < s.budget → Handle A s.coords (formulaRank D) t a →
      Within (t.coords 0) (.marked s.coords D σ) →
      Checked A Q E t next xs → Checked A Q E s (.declare next) xs
  | advance {E : Evidence m V} {s t : Base m V} {next : Op} {xs : List Cell} :
      t.budget < s.budget → Checked A Q E t next xs → Checked A Q E s (.declare next) xs
  | packClass {E : Evidence m V} {s t u : Base m V} {next : Op} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V} {x : Obj m}
      {i a f : Nat} {v : Cell} {L : Program} :
      xs[i]? = some v → E s (payload D σ x) v →
      ClassHandle A q (formulaRank D) s a → Within (s.coords (high V)) (classKey q D σ) →
      Within (s.coords 0) x → Save A s t u (high V) f L idle (fun _ => True) →
      (∀ G : Evidence m V, Keeps A G → (∀ w T b, E w T b → G w T b) →
        G t (.bel x (classKey q D σ)) (.token s.budget.val v) →
        Checked A Q G t next (.token s.budget.val v :: xs)) →
      Checked A Q E s (.pack i next) xs
  | unpackClass {E : Evidence m V} {s : Base m V} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V} {x : Obj m}
      {i j a : Nat} {v k : Cell} :
      xs[i]? = some v → xs[j]? = some k →
      ClassHandle A q (formulaRank D) s a → Within (s.coords (high V)) (classKey q D σ) →
      E s (.bel x (classKey q D σ)) v → E s (.kont (payload D σ x)) k →
      Checked A Q E s (.unpack i j) xs
  | packNested {E : Evidence m V} {s t u : Base m V} {next : Op} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {p : ScopeSupportFibres.Position m} {x : Obj m}
      {i a l f : Nat} {v mark : Cell} {L : Program} :
      xs[i]? = some v → E s (payload D ((env A m F).act [a] σ) x) v →
      MoveLiveNest.Handle A p q (formulaRank D) s a →
      Within (s.coords 0) (MoveLiveNest.nested p q D σ) →
      xs[l]? = some mark → E s (.small x (MoveLiveNest.nested p q D σ)) mark →
      Save A s t u 0 f L idle (fun _ => True) →
      (∀ G : Evidence m V, Keeps A G → (∀ w T b, E w T b → G w T b) →
        G t (.mem x (MoveLiveNest.nested p q D σ)) (.token s.budget.val v) →
        Checked A Q G t next (.token s.budget.val v :: xs)) →
      Checked A Q E s (.pack i next) xs
  | unpackNested {E : Evidence m V} {s : Base m V} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {p : ScopeSupportFibres.Position m} {x : Obj m}
      {i j a : Nat} {v k : Cell} :
      xs[i]? = some v → xs[j]? = some k →
      MoveLiveNest.Handle A p q (formulaRank D) s a →
      Within (s.coords 0) (MoveLiveNest.nested p q D σ) →
      E s (.mem x (MoveLiveNest.nested p q D σ)) v →
      E s (.kont (payload D ((env A m F).act [a] σ) x)) k →
      Checked A Q E s (.unpack i j) xs
  | pack {E : Evidence m V} {s t u : Base m V} {next : Op} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V} {x : Obj m}
      {i a f : Nat} {v : Cell} {L : Program} :
      xs[i]? = some v → E s (payload D σ x) v →
      Handle A q (formulaRank D) s a → Within (s.coords 0) (.marked q D σ) →
      Guard E s xs x q D σ → Save A s t u 0 f L idle (fun _ => True) →
      (∀ G : Evidence m V, Keeps A G → (∀ w T b, E w T b → G w T b) →
        G t (.mem x (.marked q D σ)) (.token s.budget.val v) →
        Checked A Q G t next (.token s.budget.val v :: xs)) →
      Checked A Q E s (.pack i next) xs
  | unpack {E : Evidence m V} {s : Base m V} {xs : List Cell}
      {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V} {x : Obj m}
      {i j a : Nat} {v k : Cell} :
      xs[i]? = some v → xs[j]? = some k →
      Handle A q (formulaRank D) s a → Within (s.coords 0) (.marked q D σ) →
      E s (.mem x (.marked q D σ)) v → E s (.kont (payload D σ x)) k →
      Checked A Q E s (.unpack i j) xs
  | alloc {E : Evidence m V} {s t u : Base m V} {S : Ty m} {xs : List Cell} {body : Op} {ids : List Nat} {next : Op} {caps : Caps m} {j : Fin (V+1)}
      {fs : List Nat} (L : Program) :
      t.budget < s.budget → Rows A fs s t V →
      Callable S → j.val = S.rank → Entry t u j → Paid A L u →
      fetch xs ids = some (cells caps) →
      (∀ z ∈ caps, E u z.1 z.2) →
      (∀ gs w, Image A gs u w → Paid A L w →
        ∀ G : Evidence m V, Keeps A G →
        (∀ z ∈ caps, G w (z.1.map A gs) z.2) →
        ∀ args, Supply G w (S.map A gs) args → Checked A Q G w body (args ++ cells caps)) →
      (∀ G : Evidence m V, Keeps A G → (∀ u T a, E u T a → G u T a) →
        G t S (.fn s.budget.val body (cells caps)) →
        Checked A Q G t next (.fn s.budget.val body (cells caps) :: xs)) →
      Checked A Q E s (.alloc body ids next) xs

end LaverWA0.MoveLive

/-! An open command receives exactly the cells assigned to its formal
slots. Saving a frame preserves order and each individual cell, even
when several slots have the same type. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

variable {m V : Nat} {A : BinaryFamily} {s t : Base m V}
    {E G : Evidence m V} {T : Ty m} {Ts : List (Ty m)}
    {v : Cell} {vs : List Cell} {fs : List Nat}

def Frame (E : Evidence m V) (s : Base m V) (Ts : List (Ty m)) (vs : List Cell) : Prop :=
  List.Forall₂ (E s) Ts vs

theorem Frame.nil : Frame E s [] [] := List.Forall₂.nil

theorem Frame.cons (head : E s T v) (tail : Frame E s Ts vs) :
    Frame E s (T :: Ts) (v :: vs) := List.Forall₂.cons head tail

theorem Frame.uncons (h : Frame E s (T :: Ts) vs) :
    ∃ v vs', vs = v :: vs' ∧ E s T v ∧ Frame E s Ts vs' := by
  cases h with
  | cons head tail => exact ⟨_,_,rfl,head,tail⟩

theorem Frame.length (h : Frame E s Ts vs) : Ts.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Frame.keep (h : Frame E s Ts vs) (keep : Keeps A E) (rows : Rows A fs s t V) :
    Frame E t (Ts.map (Ty.map A fs)) vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (keep.move head (fun i _ => rows i (Nat.le_of_lt_succ i.isLt))) ih

theorem Frame.mono (h : Frame E s Ts vs) (old : ∀ w T v, E w T v → G w T v) :
    Frame G s Ts vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (old _ _ _ head) ih

/-- Each new entry of a saved body transports all the captured types
by the same route. The body receives the exact original cells. -/
theorem Frame.capture (h : Frame E s Ts vs) (A : BinaryFamily) :
    ∃ caps : Caps m, cells caps = vs ∧ (∀ z ∈ caps, E s z.1 z.2) ∧
      (∀ (G : Evidence m V) (w : Base m V) (fs : List Nat),
        (∀ z ∈ caps, G w (z.1.map A fs) z.2) → Frame G w (Ts.map (Ty.map A fs)) vs) := by
  induction h with
  | nil => exact ⟨[],rfl,by simp,fun _ _ _ _ => .nil⟩
  | @cons T v _ _ head _ ih =>
    obtain ⟨caps,e,good,later⟩ := ih
    refine ⟨(T,v) :: caps, congrArg (v :: ·) e, ?_, ?_⟩
    · intro z member
      rcases List.mem_cons.mp member with rfl | tail
      · exact head
      · exact good z tail
    · intro G w fs refs
      exact .cons (refs _ (.head _)) (later G w fs (fun z hz => refs z (.tail _ hz)))

private theorem fetch_shift (x : Cell) (xs : List Cell) (is : List Nat) :
    fetch (x :: xs) (is.map Nat.succ) = fetch xs is := by
  simp [fetch, Function.comp_def]

theorem fetch_all (xs : List Cell) : fetch xs (List.range xs.length) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    have step := (fetch_shift x xs (List.range xs.length)).trans ih
    unfold fetch at step ⊢
    rw [List.mapM_cons,step]
    rfl

end LaverWA0.MoveLive
