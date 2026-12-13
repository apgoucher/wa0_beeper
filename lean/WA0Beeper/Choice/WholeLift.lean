import WA0Beeper.Choice.EnumeratedChoice

/-!
# Lifting a finite iterate to an entire generic extension

If the iterate transports the order and sends the first generic into
the second, its action on names descends to an elementary embedding of
the two extensions. The target can evaluate the lifted action on any
ground set of names, with the checked names as inputs. This works even
for names whose unused tags become conditions in the larger forcing.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension
open SetArithmetic (Holds two three)
open CheckName (check)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P Q : Order m}

/-- Lifting criterion for the nth iterate of the ground embedding. -/
structure WholeLift (h : SatisfiesZFWA0 m j) (G : P.Generic) (F : Q.Generic) (n : Nat) : Prop where
  carrier : j^[n] P.carrier = Q.carrier
  relation : j^[n] P.relation = Q.relation
  carry : ∀ p, G.holds p → F.holds (j^[n] p)

namespace WholeLift
variable {h : SatisfiesZFWA0 m j} {G : P.Generic} {F : Q.Generic} {n : Nat}
  (L : WholeLift h G F n)

include L

theorem transfer {r} (φ : HF.Formula r) (ρ : Fin r → V) (p : V) :
    atomic.Forces P φ ρ p ↔ atomic.Forces Q φ (j^[n] ∘ ρ) (j^[n] p) := by
  have elem (k : Nat) {a} (ψ : HF.Formula a) (η : Fin a → V) :
      Holds m ψ η ↔ Holds m ψ (j^[k] ∘ η) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ',Function.comp_assoc]
      exact ih.trans (h.elementary ψ _)
  have eq : j^[n] ∘ Fin.cases p (Atomic.args P ρ) =
      Fin.cases (j^[n] p) (Atomic.args Q (j^[n] ∘ ρ)) :=
    funext (Fin.cases rfl fun i => Fin.cases L.carrier
      (fun k => Fin.cases L.relation (fun _ => rfl) k) i)
  rw [← atomic.ground_spec P,← atomic.ground_spec Q,elem n,eq]

private theorem forward {r} (φ : HF.Formula r) (ρ : Fin r → V)
    (e : Holds (mem h G) φ (val h G ∘ ρ)) :
    Holds (mem h F) φ (val h F ∘ j^[n] ∘ ρ) := by
  obtain ⟨p,hp,a⟩ := ((laws h P).truth G h φ ρ).mp e
  exact ((laws h Q).truth F h φ _).mpr ⟨_,L.carry p hp,(L.transfer φ ρ p).mp a⟩

/-- The lift is defined directly on the quotient. -/
def map : Obj h G → Obj h F :=
  Quotient.lift (s := (laws h P).setoid G) (fun x => val h F (j^[n] x)) (by
    intro x y eq
    obtain ⟨p,hp,e⟩ := eq
    exact ((laws h Q).obj_eq F _ _).mpr ⟨_,L.carry p hp,
      (L.transfer (r := 2) (.eq 0 1) (two x y) p).mp e⟩)

theorem action (x : V) : L.map (val h G x) = val h F (j^[n] x) := rfl

theorem elementary {r} (φ : HF.Formula r) (ρ : Fin r → Obj h G) :
    Holds (mem h G) φ ρ ↔ Holds (mem h F) φ (L.map ∘ ρ) := by
  choose τ hτ using fun i => rep h G (ρ i)
  have eq : val h G ∘ τ = ρ := funext hτ
  rw [← eq]
  exact ⟨L.forward φ τ,fun e => Classical.byContradiction fun no =>
    L.forward (.imp φ .bot) τ no e⟩

theorem injective : Function.Injective L.map :=
  fun x y => (L.elementary (r := 2) (.eq 0 1) (two x y)).mpr

omit L in
private theorem checked_pairs (h : SatisfiesZFWA0 m j) (S : V) (n : Nat) :
    ∃ b, (∀ x, m x S → Entry m b (check h x) (j^[n] x)) ∧
      ∀ t, m t b → ∃ x, m x S ∧ Ordered m (check h x) (j^[n] x) t := by
  obtain ⟨g,hg,_⟩ := h.amenable S n
  let φ : HF.Formula 3 := ex (ex (andF (CheckName.formula h 3 0)
    (andF (VonNeumannArithmetic.entry 4 3 1) (ordered 0 1 2))))
  have spec (t x) : Holds m φ (three t x g) ↔
      m x S ∧ Ordered m (check h x) (j^[n] x) t := by
    simp only [φ,eval_ex,eval_and,CheckName.formula_spec,eval_entry,eval_ordered]
    change (∃ v u, u = check h x ∧ Entry m g x v ∧ Ordered m u v t) ↔ _
    constructor
    · rintro ⟨v,u,rfl,ev,o⟩
      obtain ⟨hx,rfl⟩ := (hg _ _).mp ev
      exact ⟨hx,o⟩
    · rintro ⟨hx,o⟩
      exact ⟨_,_,rfl,(hg _ _).mpr ⟨hx,rfl⟩,o⟩
  obtain ⟨a,ha⟩ := h.collection (n := 1) φ S (fun _ => g) (by
    intro x hx
    obtain ⟨s,hs⟩ := Theory.Omega.doubleton h (check h x) (check h x)
    obtain ⟨r,hr⟩ := Theory.Omega.doubleton h (check h x) (j^[n] x)
    obtain ⟨t,ht⟩ := Theory.Omega.doubleton h s r
    exact ⟨t,(spec t x).mpr ⟨hx,s,r,hs,hr,ht⟩⟩)
  let ψ : HF.Formula 2 := ex (SetArithmetic.rename (three 1 0 2) φ)
  obtain ⟨b,hb⟩ := h.separation ψ (fun _ => g) a
  have pairs (t) : m t b ↔ m t a ∧ ∃ x, m x S ∧ Ordered m (check h x) (j^[n] x) t := by
    apply (hb t).trans
    apply and_congr Iff.rfl
    change Holds m ψ _ ↔ _
    unfold ψ
    rw [eval_ex]
    apply exists_congr
    intro x
    rw [SetArithmetic.holds_rename]
    have eq : three x t g ∘ three (1 : Fin 3) 0 2 = three t x g :=
      funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
    exact (congrArg (Holds m φ) eq).to_iff.trans (spec t x)
  refine ⟨b,fun x hx => ?_,fun t ht => ((pairs t).mp ht).2⟩
  obtain ⟨t,ht,e⟩ := ha x hx
  have k := (spec t x).mp e
  exact ⟨t,k.2,(pairs t).mpr ⟨ht,x,k⟩⟩

/-- In the target, a set gives the lifted evaluation of every checked
ground name in S. Different codes for an old value give the same result. -/
theorem checked_graph (S : V) :
    ∃ g, (∀ x y, Entry (mem h F) g (val h F (check h x)) y ↔
        m x S ∧ L.map (val h G x) = y) ∧
      ∀ t, mem h F t g → ∃ x, m x S ∧
        Ordered (mem h F) (val h F (check h x)) (L.map (val h G x)) t := by
  obtain ⟨b,hb,clean⟩ := checked_pairs h S n
  obtain ⟨g,hg,good⟩ := graph_values h F b (fun t ht => by
    obtain ⟨x,_,o⟩ := clean t ht
    exact ⟨_,_,o⟩)
  have read {u v} (e : Entry m b u v) : ∃ x, m x S ∧ check h x = u ∧ j^[n] x = v := by
    obtain ⟨t,o,ht⟩ := e
    obtain ⟨x,hx,o'⟩ := clean t ht
    exact ⟨x,hx,Theory.Omega.ordered_injective o' o⟩
  refine ⟨g,fun x y => (hg _ _).trans ?_,?_⟩
  · constructor
    · rintro ⟨u,v,e,eq,rfl⟩
      obtain ⟨z,hz,rfl,rfl⟩ := read e
      have f : z = x := ((atomic_equations h Q).checkMap h F).inj trivial trivial eq
      subst z
      exact ⟨hz,L.action x⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨_,_,hb _ hx,rfl,(L.action x).symm⟩
  · intro t ht
    obtain ⟨u,v,e,o⟩ := good t ht
    obtain ⟨x,hx,rfl,rfl⟩ := read e
    exact ⟨x,hx,o⟩

theorem map_check (a : V) :
    L.map (val h G (check h a)) = val h F (check h (j^[n] a)) := by
  have shift (k : Nat) : j^[k] (check h a) = check h (j^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,CheckName.shift h]
  rw [L.action,shift]

theorem fixed_check (a : V) (fixed : j^[n] a = a) :
    L.map (val h G (check h a)) = val h F (check h a) := by rw [L.map_check,fixed]

/-- Form the image set without interpreting any old tags as new ones.
In the target, attach p to the lifted child exactly when p is an old
condition activating that child in the old order. -/
theorem image_set (x S : V) (cover : ∀ y c, Entry m x y c → m y S)
    (agree : ∀ p, P.Valid p → (G.holds p ↔ F.holds p)) :
    ∃ Y, ∀ z, mem h F z Y ↔ ∃ y, mem h G y (val h G x) ∧ z = L.map y := by
  obtain ⟨g,hg,_⟩ := h.amenable S n
  obtain ⟨_,bound⟩ := bounds h Q (j^[n] S)
  -- The innermost slots are [child,p,lifted child,x,graph,carrier,relation].
  let η : Fin 4 → V := Fin.cases x (three g P.carrier P.relation)
  let φ : HF.Formula 6 := ex (andF (.mem 1 5)
    (andF (VonNeumannArithmetic.entry 4 0 2) (Certificate.activeF 1 0 3 5 6)))
  let R (p t : V) := ∃ u, P.Valid p ∧ Entry m g u t ∧ P.Active p u x
  obtain ⟨a,_,ha⟩ := realize h F bound φ η R (by
    intro p t
    unfold φ
    rw [eval_ex]
    apply exists_congr
    intro u
    rw [eval_and,eval_mem,eval_and,eval_entry,active_spec (P := P) _ _ _ _ _ _ rfl rfl]
    rfl)
  refine ⟨val h F a,fun z => (ha z).trans ?_⟩
  constructor
  · rintro ⟨p,hp,t,_,⟨u,vp,ut,active⟩,rfl⟩
    obtain ⟨_,rfl⟩ := (hg u t).mp ut
    exact ⟨_,direct h G ((agree _ vp).mpr hp) active,(L.action u).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,u,active,rfl⟩ := (mem_iff_active h G y x).mp hy
    have us := cover u _ active.choose_spec.1
    have low (k : Nat) : m (j^[k] u) (j^[k] S) := by
      induction k with
      | zero => exact us
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact (h.elementary (n := 2) (.mem 0 1) (two (j^[k] u) (j^[k] S))).mp ih
    exact ⟨p,(agree _ (G.valid hp)).mp hp,_,low n,⟨u,G.valid hp,(hg _ _).mpr ⟨us,rfl⟩,active⟩,
      (L.action u).symm⟩

omit L in
/-- A partial composition restricted to source i and target Y. -/
theorem compose (Z : BasicSets m) (i Y f g : V)
    (hf : Functional m f) (hg : Functional m g) :
    ∃ k, Functional m k ∧ ∀ d, m d i → ∀ z, m z Y → ∀ c,
      Entry m f d c → Entry m g c z → Entry m k d z := by
  obtain ⟨a,_,ha⟩ := Z.core .pairing i trivial Y trivial
  obtain ⟨b,_,hb⟩ := Z.core .union a trivial
  obtain ⟨c,_,hc⟩ := Z.core .powerSet b trivial
  obtain ⟨A,_,hA⟩ := Z.core .powerSet c trivial
  let φ : HF.Formula 3 := ex (ex (ex (andF (ordered 2 0 3)
    (andF (VonNeumannArithmetic.entry 4 2 1) (VonNeumannArithmetic.entry 5 1 0)))))
  obtain ⟨k,hk⟩ := Z.sep φ (two f g) A
  have spec (t) : m t k ↔ m t A ∧ ∃ d u z,
      Ordered m d z t ∧ Entry m f d u ∧ Entry m g u z := by
    apply (hk t).trans
    simp only [φ,eval_ex,eval_and,eval_entry,eval_ordered]
    rfl
  have read {d z} (e : Entry m k d z) : ∃ u, Entry m f d u ∧ Entry m g u z := by
    obtain ⟨t,o,ht⟩ := e
    obtain ⟨_,d',u,z',o',rest⟩ := (spec t).mp ht
    obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective o o'
    exact ⟨u,rest⟩
  refine ⟨k,?_,?_⟩
  · intro d z w ez ew
    obtain ⟨u,fu,uz⟩ := read ez
    obtain ⟨v,fv,vw⟩ := read ew
    obtain rfl := hf d u v fu fv
    exact hg u z w uz vw
  · intro d hd z hz u fu uz
    obtain ⟨s,_,hs⟩ := Z.core .pairing d trivial d trivial
    obtain ⟨r,_,hr⟩ := Z.core .pairing d trivial z trivial
    obtain ⟨t,_,ht⟩ := Z.core .pairing s trivial r trivial
    have o : Ordered m d z t := ⟨s,r,fun v => hs v trivial,fun v => hr v trivial,fun v => ht v trivial⟩
    refine ⟨t,o,(spec t).mpr ⟨(hA t trivial).mpr ?_,d,u,z,o,fu,uz⟩⟩
    intro v _ hv
    apply (hc v trivial).mpr
    intro w _ hw
    have a : w = d ∨ w = z := by
      rcases (ht v trivial).mp hv with rfl|rfl
      · exact .inl (((hs w trivial).mp hw).elim id id)
      · exact (hr w trivial).mp hw
    apply (hb w trivial).mpr
    rcases a with rfl|rfl
    · exact ⟨i,trivial,(ha _ trivial).mpr (.inl rfl),hd⟩
    · exact ⟨Y,trivial,(ha _ trivial).mpr (.inr rfl),hz⟩

theorem image_of_agree (X : Obj h G) (x S : V) (eq : X = val h G x)
    (cover : ∀ y c, Entry m x y c → m y S)
    (agree : ∀ p, P.Valid p → (G.holds p ↔ F.holds p)) :
    ∃ Y : Obj h F, (∀ z, mem h F z Y ↔ ∃ y, mem h G y X ∧ z = L.map y) ∧
      (Enumerated h F S → ∃ i f, Theory.IsOrdinal (mem h F) i ∧ Functional (mem h F) f ∧
        ∀ z, mem h F z Y → ∃ d, mem h F d i ∧ Entry (mem h F) f d z) := by
  subst X
  obtain ⟨Y,spec⟩ := L.image_set x S cover agree
  refine ⟨Y,spec,?_⟩
  rintro ⟨i,f,oi,hf,listed⟩
  obtain ⟨g,read,clean⟩ := L.checked_graph S
  have hg : Functional (mem h F) g := by
    rintro t y z ⟨w,o,hw⟩ e
    obtain ⟨u,hu,o'⟩ := clean w hw
    obtain ⟨rfl,rfl⟩ := Theory.Omega.ordered_injective o o'
    exact ((read u z).mp e).2
  obtain ⟨k,hk,apply⟩ := compose (modelsZF h F).toBasicSets i Y f g hf hg
  refine ⟨i,k,oi,hk,fun z hz => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (spec z).mp hz
  obtain ⟨_,_,t,⟨c,he,_⟩,rfl⟩ := (mem_iff_active h G y x).mp hy
  have ht := cover t c he
  obtain ⟨d,hd,e⟩ := listed t ht
  exact ⟨d,hd,apply d hd _ hz _ e ((read _ _).mpr ⟨ht,rfl⟩)⟩

end WholeLift
end WA0Beeper.Choice.SetForcing
