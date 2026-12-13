import WA0Beeper.Embeddings.Certificate
import WA0Beeper.Embeddings.Stage
import WA0Beeper.Embeddings.Fragment

/-!
# Stages correct for a finite fragment

The ground cut supplies completely correct stages. In a local calculation
it suffices to keep the finitely many formulas being used, together with
one fixed test for closure. These conditions transport to the image of a
stage under a certified map.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds two)
open WA0Beeper.Choice (CriticalRank)
open WA0Beeper.Theory (transitiveFormula eval_transitive)

variable {V : Type} {m : V → V → Prop} {j : V → V} {L : Fragment}

structure Window (m : V → V → Prop) (L : Fragment) (U : V) : Prop where
  trans : ∀ {x y}, m y U → m x y → m x U
  sub : ∀ {x y}, m y U → (∀ w, m w x → m w y) → m x U
  paired : Relations.Paired m U
  inh : ∃ x, m x U
  correct : ∀ {n} (φ : HF.Formula n), (⟨n,φ⟩ : Σ n, HF.Formula n) ∈ L → Correct m U φ

private def closureF : HF.Formula 1 :=
  let sub : HF.Formula 1 :=
    .all (.imp (.mem 0 1) (.all (.imp (Relations.subF 1 0) (.mem 0 2))))
  let pairs : HF.Formula 1 := .all <| .all <| .all <|
    .imp (.mem 2 3) <| .imp (.mem 1 3) <| .imp (ordered 2 1 0) (.mem 0 3)
  andF (transitiveFormula 0) (andF sub (andF pairs (ex (.mem 0 1))))

private theorem closure_spec (U : V) :
    Holds m closureF (fun _ => U) ↔ Window m [] U := by
  simp only [closureF,eval_and,eval_transitive,eval_all,eval_imp,eval_mem,
    Relations.sub_spec,eval_ordered,eval_ex]
  constructor
  · rintro ⟨tr,sub,pairs,inh⟩
    exact ⟨fun hy hx => tr _ hy _ hx,fun hy s => sub _ hy _ s,
      fun hx hy p => pairs _ _ _ hx hy p,inh,fun _ h => (List.not_mem_nil h).elim⟩
  · intro u
    exact ⟨fun _ hy _ => u.trans hy,fun _ hy _ => u.sub hy,
      fun _ _ _ => u.paired,u.inh⟩

def windowTests : Fragment := [⟨1,closureF⟩]

def windowF : Fragment → HF.Formula 1
  | [] => closureF
  | ⟨_,φ⟩ :: rest => andF (correctF φ) (windowF rest)

theorem window_spec (L : Fragment) (U : V) :
    Holds m (windowF L) (fun _ => U) ↔ Window m L U := by
  induction L with
  | nil => exact closure_spec U
  | cons p rest ih =>
    obtain ⟨n,φ⟩ := p
    rw [windowF,eval_and,correct_spec,ih]
    constructor
    · rintro ⟨first,b⟩
      refine ⟨b.trans,b.sub,b.paired,b.inh,?_⟩
      intro k ψ inside
      rcases List.mem_cons.mp inside with eq | tail
      · cases eq
        exact first
      · exact b.correct ψ tail
    · intro b
      exact ⟨b.correct φ List.mem_cons_self,b.trans,b.sub,b.paired,b.inh,
        fun ψ h => b.correct ψ (List.mem_cons_of_mem _ h)⟩

namespace Window

variable {B U W : V} {e : V → V}

theorem respects (u : Window m L U) (w : Window m L W)
    (h : SatisfiesZFWA0 m j) (cert : Relations.Certificate m U W e) :
    Respects m U e L := by
  intro n φ hp ρ low holds
  have step := cert.elementary h u.trans u.paired w.paired u.inh φ ρ low
  exact (w.correct φ hp _ (fun i => cert.low _ (low i))).mpr
    (step.mp ((u.correct φ hp ρ low).mp holds))

theorem image (u : Window m L U) (w : Window m L W) (b : Window m L B)
    (tests : ∀ p ∈ windowTests, p ∈ L)
    (h : SatisfiesZFWA0 m j) (cert : Relations.Certificate m U W e) (low : m B U) :
    Window m L (e B) := by
  have base : Window m [] B := ⟨b.trans,b.sub,b.paired,b.inh,
    fun _ h => (List.not_mem_nil h).elim⟩
  have moved := u.respects w h cert closureF (tests _ List.mem_cons_self)
    (fun _ => B) (fun _ => low) ((closure_spec _).mpr base)
  have c := (closure_spec (e B)).mp moved
  refine ⟨c.trans,c.sub,c.paired,c.inh,?_⟩
  intro n φ inside
  exact (u.correct φ inside).transfer (w.correct φ inside) (b.correct φ inside)
    u.trans w.trans low cert.low (cert.elementary h u.trans u.paired w.paired u.inh)

end Window

/-- A completely correct set contains each doubleton of its elements.
Correctness first supplies a witness inside the set and then identifies
its elements in the whole model. -/
private theorem doubleton_closed (h : SatisfiesZFWA0 m j) {U : V}
    (correct : ∀ {n} (φ : HF.Formula n), Correct m U φ) {x y z : V}
    (hx : m x U) (hy : m y U) (hz : Doubleton m x y z) : m z U := by
  let q : HF.Formula 3 := doubleton 1 2 0
  have found : Holds m (ex q) (two x y) :=
    (eval_ex ..).mpr ⟨z,(eval_doubleton ..).mpr hz⟩
  have inside := (correct (ex q) _ (Fin.cases hx fun _ => hy)).mp found
  have exists' : ∃ v, m v U ∧ CutoffReflection.Eval Eq m (fun x => m x U)
      q (Fin.cases v (two x y)) := by
    by_contra no
    apply inside
    intro v hv e
    exact no ⟨v,hv,e⟩
  obtain ⟨v,hv,eq⟩ := exists'
  have hd : Doubleton m x y v :=
    (eval_doubleton ..).mp ((correct q _ (Fin.cases hv (Fin.cases hx fun _ => hy))).mpr eq)
  have same : v = z :=
    ((PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality))
      _ trivial _ trivial fun w _ => (hd w).trans (hz w).symm
  rwa [← same]

theorem windows (C : CriticalRank m j) (L : Fragment) :
    ∀ x, ∃ U, C.mem x U ∧ Window C.mem L U := by
  intro x
  obtain ⟨i,hi⟩ := x.property
  let U : C.W := ⟨C.stage i,i+1,C.higher_stage i⟩
  refine ⟨U,hi,fun hy hx => C.transitive_cut i hy hx,?_,?_,⟨x,hi⟩,
    fun φ _ => correct_stage C i φ⟩
  · intro y z hz sub
    apply C.subsets_cut i hz
    intro w hw
    exact sub ⟨w,C.below_live y.property hw⟩ hw
  · rintro y z p hy hz ⟨s,t,hs,ht,hp⟩
    have close := @doubleton_closed C.W C.mem C.shift C.wholeness U (correct_stage C i)
    exact close (close hy hy hs) (close hy hz ht) hp

end WA0Beeper.DoughertyJech.Embeddings
