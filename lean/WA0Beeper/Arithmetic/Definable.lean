import WA0Beeper.Arithmetic.ModelOrder

/-!
# Pure definitions of numerical predicates with arbitrary set parameters

An assignment ρ describes how to read an external tuple X as a list of sets.
All definitions must work uniformly in X. In particular the quantifiers
range over the entire internal ω, even when it is nonstandard.
-/
namespace WA0Beeper.Arithmetic.Model.Definable
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}
open SetArithmetic (Holds rename holds_rename three)
open VonNeumannArithmetic (ex andF eval_ex eval_and eval_all eval_imp eval_eq eval_mem symbols)

variable {X : Type*} {n : Nat} {ρ : X → Fin n → V}

/-- Graph of a numerical expression. -/
def Val (ρ : X → Fin n → V) (t : X → N h F) : Prop :=
  ∃ p : HF.Formula (n+1), ∀ a z, Holds m p (Fin.cases z (ρ a)) ↔ z = F.name (t a)

def Pred (m : V → V → Prop) (ρ : X → Fin n → V) (P : X → Prop) : Prop :=
  ∃ p : HF.Formula n, ∀ a, Holds m p (ρ a) ↔ P a

def push (ρ : X → Fin n → V) (a : N h F × X) : Fin (n+1) → V :=
  Fin.cases (F.name a.1) (ρ a.2)

variable {s t : X → N h F} {P Q : X → Prop}

theorem Val.slot (i : Fin n) (he : ∀ a, ρ a i = F.name (s a)) : Val ρ s :=
  ⟨.eq 0 i.succ,fun a z => (show z = ρ a i ↔ z = F.name (s a) by rw [he])⟩

theorem Val.head : Val (push (h := h) (F := F) ρ) Prod.fst :=
  .slot 0 fun _ => rfl

theorem Val.up (hs : Val ρ s) : Val (push (h := h) (F := F) ρ) (fun a => s a.2) := by
  obtain ⟨p,hp⟩ := hs
  refine ⟨rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) p,fun a z => ?_⟩
  rw [holds_rename, ← hp]
  apply iff_of_eq
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem name_eq (F : Numbers m I) : F.presentation.name = F.name := by
  unfold Choice.Numbers.presentation NumberCalibration.presentation
  generalize VonNeumannArithmetic.symbols_spec m = aux
  rcases aux with ⟨_,_,_,_,_⟩
  rfl

theorem Val.one : Val ρ (fun _ => (1 : N h F)) := by
  refine ⟨ex (andF (rename (fun _ => 0) symbols.zero)
    (rename (SetArithmetic.two 0 1) symbols.succ)), fun a z => ?_⟩
  simp only [eval_ex,eval_and,holds_rename]
  change (∃ x, Holds m symbols.zero (fun _ => x) ∧ Holds m symbols.succ (SetArithmetic.two x z)) ↔ _
  have z0 := F.presentation.zero
  have sc := F.presentation.succ
  rw [name_eq] at sc z0
  simp only [z0, exists_eq_left]
  exact sc _ _

theorem Val.binary (hs : Val ρ s) (ht : Val ρ t) (u : N h F → N h F → N h F)
    (op : HF.Formula 3) (spec : ∀ x y z,
      Holds m op (three (F.name x) (F.name y) z) ↔ z = F.name (u x y)) :
    Val ρ (fun a => u (s a) (t a)) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  let tail : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  refine ⟨ex (ex (andF (rename (Fin.cases 1 tail) p) (andF (rename (Fin.cases 0 tail) q)
    (rename (three 1 0 2) op)))), fun a z => ?_⟩
  have eq (x y : V) (i : Fin (n+3)) :
      Fin.cases y (Fin.cases x (Fin.cases z (ρ a))) ∘ Fin.cases i tail =
      Fin.cases (Fin.cases y (Fin.cases x (Fin.cases z (ρ a))) i) (ρ a) := by
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  have tri (x y : V) : Fin.cases y (Fin.cases x (Fin.cases z (ρ a))) ∘ three 1 0 2 =
      three x y z := by
    funext l
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) l
  simp only [eval_ex,eval_and,holds_rename,eq,tri,hp,hq,Fin.cases_zero]
  constructor
  · rintro ⟨_,_,rfl,rfl,e⟩
    exact (spec _ _ _).mp e
  · exact fun e => ⟨_,_,rfl,rfl,(spec _ _ _).mpr e⟩

theorem Val.add (hs : Val ρ s) (ht : Val ρ t) : Val ρ (fun a => s a + t a) := by
  have add := F.presentation.add
  rw [name_eq] at add
  exact hs.binary ht (· + ·) symbols.add add

theorem Val.mul (hs : Val ρ s) (ht : Val ρ t) : Val ρ (fun a => s a * t a) := by
  have mul := F.presentation.mul
  rw [name_eq] at mul
  exact hs.binary ht (· * ·) symbols.mul mul

theorem Val.eq (hs : Val ρ s) (ht : Val ρ t) : Pred m ρ (fun a => s a = t a) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  refine ⟨ex (andF p q),fun a => ?_⟩
  simp only [eval_ex,eval_and,hp,hq,exists_eq_left]
  exact F.injective.eq_iff

theorem Val.lt (hs : Val ρ s) (ht : Val ρ t) : Pred m ρ (fun a => s a < t a) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  let tail : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  refine ⟨ex (ex (andF (rename (Fin.cases 1 tail) p)
    (andF (rename (Fin.cases 0 tail) q) (.mem 1 0)))),fun a => ?_⟩
  have eq (x y : V) (i : Fin (n+2)) : Fin.cases y (Fin.cases x (ρ a)) ∘ Fin.cases i tail =
      Fin.cases (Fin.cases y (Fin.cases x (ρ a)) i) (ρ a) := by
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  simp only [eval_ex,eval_and,holds_rename,eq,hp,hq,eval_mem,Fin.cases_zero]
  exact ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem Pred.and (hp : Pred m ρ P) (hq : Pred m ρ Q) : Pred m ρ (fun a => P a ∧ Q a) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨andF p q,fun a => (eval_and ..).trans (and_congr (hp a) (hq a))⟩

theorem Pred.imp (hp : Pred m ρ P) (hq : Pred m ρ Q) : Pred m ρ (fun a => P a → Q a) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q,fun a => imp_congr (hp a) (hq a)⟩

theorem Pred.neg (hp : Pred m ρ P) : Pred m ρ (fun a => ¬ P a) :=
  hp.imp (Q := fun _ => False) ⟨.bot,fun _ => Iff.rfl⟩

variable {R : X → N h F → Prop}

theorem Pred.all (hp : Pred m (push ρ) (fun a => R a.2 a.1)) :
    Pred m ρ (fun a => ∀ x, R a x) := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨.all (.imp (rename (fun _ => 0) symbols.domain) p),fun a => ?_⟩
  have dom := F.presentation.domain
  rw [name_eq] at dom
  simp only [eval_all,eval_imp,holds_rename]
  change (∀ z, Holds m symbols.domain (fun _ => z) → Holds m p (Fin.cases z (ρ a))) ↔ _
  constructor
  · intro ha x
    exact (hp (x,a)).mp (ha _ ((dom _).mpr ⟨_,rfl⟩))
  · intro ha z hz
    obtain ⟨x,rfl⟩ := (dom _).mp hz
    exact (hp (x,a)).mpr (ha x)

theorem Pred.some (hp : Pred m (push ρ) (fun a => R a.2 a.1)) :
    Pred m ρ (fun a => ∃ x, R a x) := by
  have aux := Pred.neg (Pred.all (R := fun a x => ¬ R a x) hp.neg)
  simpa only [not_forall,not_not] using aux

end WA0Beeper.Arithmetic.Model.Definable
