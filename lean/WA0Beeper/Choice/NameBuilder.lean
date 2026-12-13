import WA0Beeper.Choice.QuotientSets

/-!
# Bounded names

For a fixed set c of possible child names, one set b suffices to contain
every pair (x,{p}) with x in c and p a condition. Separation on b constructs
the name for any definable relation between conditions and children. The
bound is uniform in the relation, which will be important for Power Set.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic Certificate WA0Beeper.Theory
open SetArithmetic (Holds rename holds_rename two three)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P : Order m}
  (h : SatisfiesZFWA0 m j) (G : P.Generic)

def Bounds (P : Order m) (c b : V) :=
  ∀ x p, m x c → P.Valid p → ∃ t s, Doubleton m p p s ∧ Ordered m x s t ∧ m t b

include h in
theorem bounds (P : Order m) (c : V) : ∃ b, Bounds P c b := by
  obtain ⟨a,ha⟩ := Theory.Sets.power h P.carrier
  obtain ⟨d,tr,hd,hc,_⟩ := hull h a c c
  obtain ⟨b,_,_,hb⟩ := doublePower h d tr
  refine ⟨b,fun x p hx hp => ?_⟩
  obtain ⟨s,hs⟩ := Omega.doubleton h p p
  have sa : m s a := (ha s).mpr (fun z hz => (((hs z).mp hz).elim id id).symm ▸ hp)
  obtain ⟨t,ht,hb'⟩ := hb x s (tr c hc x hx) (tr a hd s sa)
  exact ⟨t,s,hs,ht,hb'⟩

private def skip {r} : Fin (r+2) → Fin (r+6) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ.succ))

include h in
/-- Given a formula in slots [p,x,parameters], form the set of pairs
(x,{p}) satisfying it. -/
theorem build {r} {c b : V} (bound : Bounds P c b) (φ : HF.Formula (r+2))
    (ρ : Fin r → V) (R : V → V → Prop)
    (eval : ∀ p x, Holds m φ (Fin.cases p (Fin.cases x ρ)) ↔ R p x) :
    ∃ a, (∀ t, m t a → m t b) ∧
      ∀ x s, Entry m a x s ↔ ∃ p, Doubleton m p p s ∧ m x c ∧ P.Valid p ∧ R p x := by
  -- After the existential quantifiers: [p,x,s,t,c,carrier,parameters].
  let ψ : HF.Formula (r+3) := ex (ex (ex
    (andF (ordered 1 2 3) (andF (doubleton 0 0 2) (andF (.mem 1 4)
      (andF (.mem 0 5) (rename skip φ)))))))
  let η : Fin (r+2) → V := Fin.cases c (Fin.cases P.carrier ρ)
  obtain ⟨a,ha⟩ := h.separation ψ η b
  have member (t : V) : m t a ↔ m t b ∧ ∃ s x p,
      Ordered m x s t ∧ Doubleton m p p s ∧ m x c ∧ P.Valid p ∧ R p x := by
    apply (ha t).trans
    apply and_congr Iff.rfl
    change Holds m ψ _ ↔ _
    simp only [ψ,eval_ex,eval_and,eval_ordered,eval_doubleton,eval_mem,holds_rename]
    apply exists_congr
    intro s
    apply exists_congr
    intro x
    apply exists_congr
    intro p
    have e : Fin.cases p (Fin.cases x (Fin.cases s (Fin.cases t η))) ∘ skip =
        Fin.cases p (Fin.cases x ρ) := funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [e,eval]
    rfl
  refine ⟨a,fun t ht => ((member t).mp ht).1,fun x s => ?_⟩
  constructor
  · rintro ⟨t,ht,hm⟩
    obtain ⟨_,s',x',p,hp,hs,hx,k,e⟩ := (member t).mp hm
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ht hp
    exact ⟨p,hs,hx,k,e⟩
  · rintro ⟨p,hs,hx,hp,hr⟩
    obtain ⟨t,s',hs',ht,htb⟩ := bound x p hx hp
    have e : s = s' := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
      s trivial s' trivial (fun u _ => (hs u).trans (hs' u).symm)
    subst s'
    exact ⟨t,ht,(member t).mpr ⟨htb,s,x,p,ht,hs,hx,hp,hr⟩⟩

/-- Evaluate a bounded name in any generic. No monotonicity condition
on the defining relation is necessary. -/
theorem realize {r} {c b : V} (bound : Bounds P c b) (φ : HF.Formula (r+2))
    (ρ : Fin r → V) (R : V → V → Prop)
    (eval : ∀ p x, Holds m φ (Fin.cases p (Fin.cases x ρ)) ↔ R p x) :
    ∃ a, (∀ t, m t a → m t b) ∧ ∀ z, mem h G z (val h G a) ↔
      ∃ p, G.holds p ∧ ∃ x, m x c ∧ R p x ∧ val h G x = z := by
  obtain ⟨a,sub,entries⟩ := build h bound φ ρ R eval
  refine ⟨a,sub,fun z => ?_⟩
  rw [mem_iff_active]
  constructor
  · rintro ⟨q,hq,x,⟨s,he,tag⟩,e⟩
    obtain ⟨p,hs,hx,hp,k⟩ := (entries _ _).mp he
    have ps := (hs p).mpr (Or.inl rfl)
    rcases tag with empty|⟨u,hu,_,qu⟩
    · exact (empty p ps).elim
    · have eq : p = u := ((hu p).mp ps).elim id id
      subst u
      exact ⟨p,G.upward hq hp qu,x,hx,k,e⟩
  · rintro ⟨p,hp,x,hx,k,e⟩
    obtain ⟨s,hs⟩ := Omega.doubleton h p p
    exact ⟨p,hp,x,⟨s,(entries _ _).mpr ⟨p,hs,hx,G.valid hp,k⟩,
      Or.inr ⟨p,hs,G.valid hp,P.self (G.valid hp)⟩⟩,e⟩

/-- Evaluate all elements of an arbitrary ground set of names. -/
theorem range (c : V) :
    ∃ a, ∀ z, mem h G z a ↔ ∃ x, m x c ∧ val h G x = z := by
  obtain ⟨b,bound⟩ := bounds h P c
  obtain ⟨a,_,ha⟩ := realize h G bound (.eq 0 0) Fin.elim0 (fun _ _ => True)
    (fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩)
  obtain ⟨q,hq⟩ := G.nonempty
  exact ⟨val h G a,fun z => (ha z).trans
    ⟨fun ⟨_,_,x,hx,_,e⟩ => ⟨x,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨q,hq,x,hx,trivial,e⟩⟩⟩

theorem pairing (x y : Obj h G) : ∃ a, ∀ z, mem h G z a ↔ z = x ∨ z = y := by
  obtain ⟨u,rfl⟩ := rep h G x
  obtain ⟨v,rfl⟩ := rep h G y
  obtain ⟨c,hc⟩ := Omega.doubleton h u v
  obtain ⟨a,ha⟩ := range h G c
  refine ⟨a,fun z => (ha z).trans ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact Or.imp (congrArg (val h G)) (congrArg (val h G)) ((hc w).mp hw)
  · rintro (rfl|rfl)
    · exact ⟨u,(hc _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨v,(hc _).mpr (Or.inr rfl),rfl⟩

theorem union (x : Obj h G) :
    ∃ a, ∀ z, mem h G z a ↔ ∃ y, mem h G y x ∧ mem h G z y := by
  obtain ⟨u,rfl⟩ := rep h G x
  obtain ⟨c,tr,hc,_,_⟩ := hull h u u u
  obtain ⟨b,bound⟩ := bounds h P c
  let φ : HF.Formula 5 := ex (andF (activeF 1 0 3 4 5) (activeF 1 2 0 4 5))
  obtain ⟨a,_,ha⟩ := realize h G bound φ (three u P.carrier P.relation)
    (fun p z => ∃ y, P.Active p y u ∧ P.Active p z y) (by
      intro p z
      rw [eval_ex]
      apply exists_congr
      intro y
      rw [eval_and,active_spec (P := P) _ _ _ _ _ _ rfl rfl,active_spec (P := P) _ _ _ _ _ _ rfl rfl]
      rfl)
  refine ⟨val h G a,fun z => (ha z).trans ?_⟩
  constructor
  · rintro ⟨p,hp,t,_,⟨y,hy,ht⟩,rfl⟩
    exact ⟨val h G y,direct h G hp hy,direct h G hp ht⟩
  · rintro ⟨y,hy,hz⟩
    obtain ⟨p,hp,v,hv,rfl⟩ := (mem_iff_active h G y u).mp hy
    obtain ⟨q,hq,t,ht,rfl⟩ := (mem_iff_active h G z v).mp hz
    obtain ⟨s,hs,sp,sq⟩ := G.directed hp hq
    exact ⟨s,hs,t,child tr (child tr hc hv) ht,⟨v,act_mono sp hv,act_mono sq ht⟩,rfl⟩

end WA0Beeper.Choice.SetForcing.Extension
