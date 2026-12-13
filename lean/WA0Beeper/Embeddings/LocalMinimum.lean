import WA0Beeper.Embeddings.Cofinal
import WA0Beeper.DoughertyJechTrace
import WA0Beeper.Arithmetic.ModelOrder

/-!
# Descent for traces of local embeddings

Only positive powers are used by the descent. The graph code p supplies
their traces, while the local embedding g itself may vary with the height
α through which it has to be defined. No sequence of full class embeddings
indexed by nonstandard natural numbers is required here.
-/

namespace WA0Beeper.DoughertyJech.Embeddings

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename)
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers Hierarchy)
open Arithmetic.Model (N)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
  (h : SatisfiesZFWA0 m j) (H : Hierarchy m) (F : Numbers m I)
  (T : Ordinal h H → V → Prop) (len : V → Ordinal h H) (p t : V)

/-- A local graph through α with the trace of some positive power. -/
def Good (α : Ordinal h H) (g : V) : Prop :=
  T α g ∧ ∃ i x, m i F.omegaSet ∧ i ≠ F.name (0 : N h F) ∧ Entry m p i x ∧
    ∀ w, m w x ↔ m w t ∧ RankCut.Reads m g w

namespace LocalMinimum

private def traceF {n} (g ω z p t : Fin n) : HF.Formula n :=
  let read := andF (.mem (0 : Fin (n+3)) t.succ.succ.succ)
    (RankCut.readsF g.succ.succ.succ 0)
  ex <| ex <| andF (.mem 1 ω.succ.succ) <| andF (.imp (.eq 1 z.succ.succ) .bot) <|
    andF (VonNeumannArithmetic.entry p.succ.succ 1 0)
      (.all (andF (.imp (.mem 0 1) read) (.imp read (.mem 0 1))))

private theorem trace_spec {n} (g ω z p t : Fin n) (η : Fin n → V) :
    Holds m (traceF g ω z p t) η ↔
      ∃ i x, m i (η ω) ∧ i ≠ η z ∧ Entry m (η p) i x ∧
        ∀ w, m w x ↔ m w (η t) ∧ RankCut.Reads m (η g) w := by
  simp only [traceF,eval_ex,eval_and,eval_imp,eval_mem,eval_eq,eval_entry,
    eval_all,RankCut.reads_spec,Fin.cases_succ]
  exact ⟨fun ⟨i,x,hi,nz,e,f⟩ => ⟨i,x,hi,nz,e,fun w => ⟨(f w).1,(f w).2⟩⟩,
    fun ⟨i,x,hi,nz,e,f⟩ => ⟨i,x,hi,nz,e,fun w => ⟨(f w).mp,(f w).mpr⟩⟩⟩

private theorem definable
    (tdef : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
      Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g)
    (lendef : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ g y,
      Holds m q (Fin.cases y (Fin.cases g ρ)) ↔ y = (len g).val) :
    ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α β : Ordinal h H,
      Holds m q (Fin.cases β.val (Fin.cases α.val ρ)) ↔
        ∃ g, Good h H F T p t α g ∧ β = len g := by
  obtain ⟨n,r,ρ,hr⟩ := tdef
  obtain ⟨k,s,σ,hs⟩ := lendef
  let env : Fin (n+k) → V := Fin.addCases (motive := fun _ => V) ρ σ
  let params : Fin (n+k+4) → V := Fin.cases F.omegaSet
    (Fin.cases (F.name (0 : N h F)) (Fin.cases p (Fin.cases t env)))
  let tail : Fin (n+k) → Fin (n+k+7) :=
    fun i => i.succ.succ.succ.succ.succ.succ.succ
  let u : Fin (n+2) → Fin (n+k+7) := Fin.cases 0 (Fin.cases 2 (tail ∘ Fin.castAdd k))
  let v : Fin (k+2) → Fin (n+k+7) := Fin.cases 1 (Fin.cases 0 (tail ∘ Fin.natAdd n))
  refine ⟨n+k+4,ex (andF (andF (rename u r) (traceF 0 3 4 5 6)) (rename v s)),
    params,fun α β => ?_⟩
  rw [eval_ex]
  apply exists_congr
  intro g
  let η : Fin (n+k+7) → V := Fin.cases g (Fin.cases β.val (Fin.cases α.val params))
  have hu : η ∘ u = Fin.cases g (Fin.cases α.val ρ) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j =>
      show env (Fin.castAdd k j) = ρ j from Fin.addCases_left ..) i)
  have hv : η ∘ v = Fin.cases β.val (Fin.cases g σ) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j =>
      show env (Fin.natAdd n j) = σ j from Fin.addCases_right ..) i)
  rw [eval_and,eval_and,trace_spec,holds_rename,holds_rename,hu,hv,hr,hs]
  exact and_congr Iff.rfl ⟨Ordinal.ext,congrArg Ordinal.val⟩

end LocalMinimum

/-- Local realizations whose lengths descend at every positive power
cannot exist through arbitrarily high stages. -/
theorem no_local_descent
    (tdef : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ α g,
      Holds m q (Fin.cases g (Fin.cases α.val ρ)) ↔ T α g)
    (lendef : ∃ n, ∃ q : HF.Formula (n+2), ∃ ρ : Fin n → V, ∀ g y,
      Holds m q (Fin.cases y (Fin.cases g ρ)) ↔ y = (len g).val)
    (start : Ordinal h H) (original : V)
    (allOriginal : ∀ α, start ≤ α → Good h H F T p t α original)
    (down : ∀ α δ g, start ≤ α → α ≤ δ → T δ g → T α g)
    (step : Ordinal h H → Ordinal h H)
    (high : ∀ α, start ≤ α → start ≤ step α)
    (drop : ∀ α g, start ≤ α → Good h H F T p t (step α) g →
      ∃ g', len g' < len g ∧ Good h H F T p t α g') : False := by
  obtain ⟨n,q,ρ,spec⟩ := LocalMinimum.definable h H F T len p t tdef lendef
  apply no_cofinal_descent h H q ρ spec start _ _ step high
  · rintro α _ ge ⟨g,good,rfl⟩
    obtain ⟨g',lt,next⟩ := drop α g ge good
    exact ⟨_,lt,g',next,rfl⟩
  · exact ⟨len original,fun α ge => ⟨_,le_rfl,original,allOriginal α ge,rfl⟩⟩
  · rintro α δ _ ge le ⟨g,⟨valid,trace⟩,rfl⟩
    exact ⟨g,⟨down α δ g ge le valid,trace⟩,rfl⟩

end WA0Beeper.DoughertyJech.Embeddings
