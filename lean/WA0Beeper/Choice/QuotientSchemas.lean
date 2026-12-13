import WA0Beeper.Choice.NameBuilder

/-!
# Separation, Power Set and Collection in the generic quotient

Separation produces a name with a bound depending only on the name of
the set being separated. Every subset can itself be separated using the
subset as a parameter. Thus a single ground-model power set provides
names for all the subsets appearing in the extension.

For Collection the ground model collects possible witnesses indexed by
a pair consisting of a condition and a child name. There is no appeal to
the existence of maximal antichains or to any form of Choice in the model.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic Certificate WA0Beeper.Theory
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}
  (h : SatisfiesZFWA0 m j) (G : P.Generic)

theorem representatives {n} (ρ : Fin n → Obj h G) : ∃ τ, val h G ∘ τ = ρ := by
  obtain ⟨τ,e⟩ := Classical.axiomOfChoice (fun i => rep h G (ρ i))
  exact ⟨τ,funext e⟩

private theorem push {n} (x : V) (τ : Fin n → V) :
    val h G ∘ Fin.cases x τ = Fin.cases (val h G x) (val h G ∘ τ) :=
  funext (Fin.cases rfl fun _ => rfl)

private def sepSlots {r} : Fin (r+1) → Fin (r+5) :=
  Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ)

theorem bounded_separation {u c b} (tr : Transitive m c) (hu : m u c) (bound : Bounds P c b)
    {r} (φ : HF.Formula (r+1)) (ρ : Fin r → Obj h G) :
    ∃ a, (∀ t, m t a → m t b) ∧ ∀ z, mem h G z (val h G a) ↔
      mem h G z (val h G u) ∧ Holds (mem h G) φ (Fin.cases z ρ) := by
  obtain ⟨τ,rfl⟩ := representatives h G ρ
  -- Slots [p,x,u,carrier,relation,parameters].
  let ψ : HF.Formula (r+5) := andF (activeF 0 1 2 3 4) (atomic.translate φ 0 3 4 sepSlots)
  let η : Fin (r+3) → V := Fin.cases u (Atomic.args P τ)
  let R (p x : V) := P.Active p x u ∧ atomic.Forces P φ (Fin.cases x τ) p
  obtain ⟨a,sub,ha⟩ := realize h G bound ψ η R (by
    intro p x
    rw [eval_and,active_spec (P := P) _ _ _ _ _ _ rfl rfl,
      Atomic.translate_spec (P := P) _ _ _ _ _ _ _ rfl rfl]
    have e : Fin.cases p (Fin.cases x η) ∘ sepSlots = Fin.cases x τ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl)
  refine ⟨a,sub,fun z => (ha z).trans ?_⟩
  constructor
  · rintro ⟨p,hp,x,_,⟨hx,hφ⟩,rfl⟩
    refine ⟨direct h G hp hx,?_⟩
    rw [← push]
    exact ((laws h P).truth G h φ _).mpr ⟨p,hp,hφ⟩
  · rintro ⟨hz,hφ⟩
    obtain ⟨p,hp,x,hx,rfl⟩ := (mem_iff_active h G z u).mp hz
    rw [← push] at hφ
    obtain ⟨q,hq,e⟩ := ((laws h P).truth G h φ _).mp hφ
    obtain ⟨s,hs,sp,sq⟩ := G.directed hp hq
    exact ⟨s,hs,x,child tr hu hx,⟨act_mono sp hx,(laws h P).descend _ _ (G.valid hq) sq e⟩,rfl⟩

theorem separation {r} (φ : HF.Formula (r+1)) (ρ : Fin r → Obj h G) (x : Obj h G) :
    ∃ a, ∀ z, mem h G z a ↔ mem h G z x ∧ Holds (mem h G) φ (Fin.cases z ρ) := by
  obtain ⟨u,rfl⟩ := rep h G x
  obtain ⟨c,tr,hu,_,_⟩ := hull h u u u
  obtain ⟨b,bound⟩ := bounds h P c
  obtain ⟨a,_,ha⟩ := bounded_separation h G tr hu bound φ ρ
  exact ⟨val h G a,ha⟩

theorem powerSet (x : Obj h G) :
    ∃ a, ∀ y, mem h G y a ↔ ∀ z, mem h G z y → mem h G z x := by
  obtain ⟨u,rfl⟩ := rep h G x
  obtain ⟨c,tr,hu,_,_⟩ := hull h u u u
  obtain ⟨b,bound⟩ := bounds h P c
  obtain ⟨pow,hpow⟩ := Theory.Sets.power h b
  obtain ⟨r,hr⟩ := range h G pow
  let subset : HF.Formula 2 := .all (.imp (.mem 0 1) (.mem 0 2))
  obtain ⟨a,ha⟩ := separation h G subset (fun _ => val h G u) r
  have holds (y : Obj h G) :
      Holds (mem h G) subset (two y (val h G u)) ↔ ∀ z, mem h G z y → mem h G z (val h G u) := by
    unfold subset
    rw [eval_all]
    rfl
  refine ⟨a,fun y => (ha y).trans ?_⟩
  constructor
  · exact fun k => (holds y).mp k.2
  · intro sub
    refine ⟨(hr y).mpr ?_,(holds y).mpr sub⟩
    obtain ⟨v,hv,e⟩ := bounded_separation h G tr hu bound (r := 1) (.mem 0 1) (fun _ => y)
    refine ⟨v,(hpow v).mpr hv,extensional h G (fun z => (e z).trans ?_)⟩
    exact ⟨fun k => k.2,fun k => ⟨sub z k,k⟩⟩

private def outputs {r} (w : Fin (r+6)) : Fin (r+2) → Fin (r+6) :=
  Fin.cases w (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ.succ))

private def existsSlots {r} : Fin (r+2) → Fin (r+7) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ.succ.succ))

include h in
/-- Collect a witness for each pair (p,x) for which any witness can be
forced at p. If no witness exists, the collected value is irrelevant. -/
private theorem collectNames {r} (P : Order m) (φ : HF.Formula (r+2)) (τ : Fin r → V) (b : V) :
    ∃ a, ∀ t, m t b → ∀ p u, Ordered m p u t →
      (∃ v, atomic.Forces P φ (Fin.cases v (Fin.cases u τ)) p) →
      ∃ w, m w a ∧ atomic.Forces P φ (Fin.cases w (Fin.cases u τ)) p := by
  -- After the two universal quantifiers: [u,p,w,t,carrier,relation,parameters].
  let ψ : HF.Formula (r+4) := .all (.all (.imp (ordered 1 0 3)
    (.imp (ex (atomic.translate φ 2 5 6 existsSlots)) (atomic.translate φ 1 4 5 (outputs 2)))))
  let η := Atomic.args P τ
  let D (t w : V) := ∀ p u, Ordered m p u t →
    (∃ v, atomic.Forces P φ (Fin.cases v (Fin.cases u τ)) p) →
      atomic.Forces P φ (Fin.cases w (Fin.cases u τ)) p
  have spec (w t : V) : Holds m ψ (Fin.cases w (Fin.cases t η)) ↔ D t w := by
    simp only [ψ,eval_all,eval_imp,eval_ordered,eval_ex]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro u
    apply imp_congr Iff.rfl
    let ρ : Fin (r+6) → V := Fin.cases u (Fin.cases p (Fin.cases w (Fin.cases t η)))
    apply imp_congr
    · apply exists_congr
      intro v
      have e : Fin.cases v ρ ∘ existsSlots = Fin.cases v (Fin.cases u τ) :=
        funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
      exact (atomic.translate_spec P φ 2 5 6 existsSlots (Fin.cases v ρ) rfl rfl).trans
        (by rw [e])
    · have e : ρ ∘ outputs 2 = Fin.cases w (Fin.cases u τ) :=
        funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
      exact (atomic.translate_spec P φ 1 4 5 (outputs 2) ρ rfl rfl).trans (by rw [e]; rfl)
  obtain ⟨a,ha⟩ := h.collection ψ b η (by
    intro t _
    by_cases some : ∃ p u v, Ordered m p u t ∧ atomic.Forces P φ (Fin.cases v (Fin.cases u τ)) p
    · obtain ⟨p,u,v,ot,hv⟩ := some
      refine ⟨v,(spec v t).mpr ?_⟩
      intro q x ox _
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ot ox
      exact hv
    · refine ⟨t,(spec t t).mpr ?_⟩
      rintro q x ox ⟨v,hv⟩
      exact False.elim (some ⟨q,x,v,ox,hv⟩))
  refine ⟨a,?_⟩
  intro t ht p u ot yes
  obtain ⟨w,hw,e⟩ := ha t ht
  exact ⟨w,hw,(spec w t).mp e p u ot yes⟩

theorem collection {r} (φ : HF.Formula (r+2)) (x : Obj h G) (ρ : Fin r → Obj h G)
    (total : ∀ y, mem h G y x → ∃ z, Holds (mem h G) φ (Fin.cases z (Fin.cases y ρ))) :
    ∃ a, ∀ y, mem h G y x → ∃ z, mem h G z a ∧
      Holds (mem h G) φ (Fin.cases z (Fin.cases y ρ)) := by
  obtain ⟨τ,rfl⟩ := representatives h G ρ
  obtain ⟨u,rfl⟩ := rep h G x
  obtain ⟨c,tr,hu,hp,_⟩ := hull h u P.carrier u
  obtain ⟨b,_,_,pairs⟩ := doublePower h c tr
  obtain ⟨a,ha⟩ := collectNames h P φ τ b
  obtain ⟨s,hs⟩ := range h G a
  refine ⟨s,?_⟩
  intro y hy
  obtain ⟨z,e⟩ := total y hy
  obtain ⟨q,_,v,hv,rfl⟩ := (mem_iff_active h G y u).mp hy
  obtain ⟨w,rfl⟩ := rep h G z
  rw [← push,← push] at e
  obtain ⟨p,pg,hφ⟩ := ((laws h P).truth G h φ _).mp e
  obtain ⟨t,ot,ht⟩ := pairs p v (tr _ hp _ (G.valid pg)) (child tr hu hv)
  obtain ⟨w',hw',e'⟩ := ha t ht p v ot ⟨w,hφ⟩
  refine ⟨val h G w',(hs _).mpr ⟨w',hw',rfl⟩,?_⟩
  rw [← push,← push]
  exact ((laws h P).truth G h φ _).mpr ⟨p,pg,e'⟩

end WA0Beeper.Choice.SetForcing.Extension
