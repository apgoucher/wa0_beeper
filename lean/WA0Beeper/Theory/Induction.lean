import WA0Beeper.Theory.Recursion

/-!
# Membership induction in an arbitrary model of ZF + WA₀

First put x in a transitive set. For each internal natural n we construct
a set G of pairs (i,B). At level i, every member of every such B counts
as covered. At level zero we cover x. Up to n we require the next level
to cover all members of everything covered at the preceding level.

These covers need neither be unique nor be functions. Collection bounds
one cover for each n. A point belongs to the transitive set when some n
forces it to be covered at level n in *every* n-cover. This construction
works even for nonstandard n, without external well-foundedness.
-/

namespace WA0Beeper.Theory
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds three two)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace MembershipInduction

private theorem core (h : SatisfiesZFWA0 m j) (a : PureZFCore.Axiom) :
    PureZFCore.Law Eq m (fun _ => True) a :=
  (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core a)

private theorem fourUnions (h : SatisfiesZFWA0 m j) (a : V) :
    ∃ b, ∀ {r s t z y}, m r a → m s r → m t s → m z t → m y z → m y b := by
  obtain ⟨u,_,hu⟩ := core h .union a trivial
  obtain ⟨v,_,hv⟩ := core h .union u trivial
  obtain ⟨w,_,hw⟩ := core h .union v trivial
  obtain ⟨b,_,hb⟩ := core h .union w trivial
  refine ⟨b,?_⟩
  intro r s t z y hr hs ht hz hy
  have su := (hu s trivial).mpr ⟨r,trivial,hr,hs⟩
  have tv := (hv t trivial).mpr ⟨s,trivial,su,ht⟩
  have zw := (hw z trivial).mpr ⟨t,trivial,tv,hz⟩
  exact (hb y trivial).mpr ⟨z,trivial,zw,hy⟩

private def At (m : V → V → Prop) (g i y : V) := ∃ b, Entry m g i b ∧ m y b

private def Cover (m : V → V → Prop) (g n x zero : V) :=
  At m g zero x ∧ ∀ i, m i n → ∀ k, Succ m i k →
    ∀ y, At m g i y → ∀ z, m z y → At m g k z

private def atF {r} (g i y : Fin r) : HF.Formula r :=
  ex (andF (entry g.succ i.succ 0) (.mem y.succ 0))

private def coverF {r} (g n x zero : Fin r) : HF.Formula r :=
  andF (atF g zero x) (.all (.imp (.mem 0 n.succ) (.all (.imp (successor 1 0)
    (.all (.imp (atF g.succ.succ.succ 2 0) (.all (.imp (.mem 0 1)
      (atF g.succ.succ.succ.succ 2 0)))))))))

private theorem at_spec {r} (g i y : Fin r) (ρ : Fin r → V) :
    Holds m (atF g i y) ρ ↔ At m (ρ g) (ρ i) (ρ y) := by
  simp only [atF,eval_ex,eval_and,eval_entry,eval_mem,Fin.cases_zero,Fin.cases_succ]
  rfl

private theorem cover_spec {r} (g n x zero : Fin r) (ρ : Fin r → V) :
    Holds m (coverF g n x zero) ρ ↔ Cover m (ρ g) (ρ n) (ρ x) (ρ zero) := by
  simp only [coverF,eval_and,at_spec,eval_all,eval_imp,eval_mem,eval_succ,
    Fin.cases_zero,Fin.cases_succ]
  rfl

private theorem covers (h : SatisfiesZFWA0 m j) (O : Omega m) (x : V) :
    ∀ n, m n O.omegaSet → ∃ g, Cover m g n x O.zero := by
  refine O.induct (ex (coverF 0 1 2 3)) (two x O.zero) (fun n => ∃ g, Cover m g n x O.zero)
    (fun n => ?_) ?_ ?_
  · rw [eval_ex]
    exact exists_congr fun g => cover_spec _ _ _ _ _
  · obtain ⟨s,hs⟩ := Omega.doubleton h x x
    obtain ⟨p,hp⟩ := Sets.orderedPair h O.zero s
    obtain ⟨g,hg⟩ := Omega.doubleton h p p
    exact ⟨g,⟨s,⟨p,hp,(hg _).mpr (Or.inl rfl)⟩,(hs _).mpr (Or.inl rfl)⟩,
      fun i hi => False.elim (O.empty i hi)⟩
  · rintro n _ ⟨g,start,step⟩
    obtain ⟨b,hb⟩ := fourUnions h g
    obtain ⟨p,hp⟩ := Sets.orderedPair h (O.succ n) b
    obtain ⟨G,hG⟩ := Sets.adjoin h g p
    have keep {i y} : At m g i y → At m G i y := by
      rintro ⟨v,⟨q,hq,hg⟩,hv⟩
      exact ⟨v,⟨q,hq,(hG _).mpr (Or.inl hg)⟩,hv⟩
    refine ⟨G,keep start,?_⟩
    rintro i hi k hk y ⟨v,⟨q,hq,hGq⟩,hv⟩ z hz
    have hg : m q g := by
      rcases (hG q).mp hGq with old|rfl
      · exact old
      · have eq := (Omega.ordered_injective hq hp).1
        rw [eq] at hi
        exact (O.asymmetric _ _ hi hi).elim
    rcases (O.successor n i).mp hi with old | rfl
    · exact keep (step i old k hk y ⟨v,⟨q,hq,hg⟩,hv⟩ z hz)
    · have eq := core h .extensionality k trivial (O.succ i) trivial
        (fun a _ => (hk a).trans (O.successor i a).symm)
      rw [eq]
      obtain ⟨u,t,_,ht,hq⟩ := hq
      exact ⟨b,⟨p,hp,(hG _).mpr (Or.inr rfl)⟩,
        hb hg ((hq _).mpr (Or.inr rfl)) ((ht _).mpr (Or.inr rfl)) hv hz⟩

/-- A point forced to occur by depth n in every cover belongs to
a fixed set, since Collection supplies at least one such cover per n. -/
theorem transitive_superset (h : SatisfiesZFWA0 m j) (x : V) :
    ∃ t, m x t ∧ ∀ y, m y t → ∀ z, m z y → m z t := by
  let O := omegaOfZF h
  let P (y : V) := ∃ n, m n O.omegaSet ∧ ∀ g, Cover m g n x O.zero → At m g n y
  obtain ⟨a,ha⟩ := h.collection (coverF 0 1 2 3) O.omegaSet (two x O.zero) (by
    intro n hn
    obtain ⟨g,hg⟩ := covers h O x n hn
    exact ⟨g,(cover_spec _ _ _ _ _).mpr hg⟩)
  obtain ⟨b,hb⟩ := fourUnions h a
  have bound {y} (hy : P y) : m y b := by
    obtain ⟨n,hn,hp⟩ := hy
    obtain ⟨g,hg,hc⟩ := ha n hn
    obtain ⟨v,⟨q,⟨s,u,_,hu,hq⟩,hqg⟩,hv⟩ := hp g ((cover_spec _ _ _ _ _).mp hc)
    exact hb hg hqg ((hq _).mpr (Or.inr rfl)) ((hu _).mpr (Or.inr rfl)) hv
  let φ : HF.Formula 4 := ex (andF (.mem 0 2)
    (.all (.imp (coverF 0 1 4 5) (atF 0 1 2))))
  obtain ⟨t,ht⟩ := h.separation φ (three O.omegaSet x O.zero) b
  have spec (y : V) : m y t ↔ P y := by
    apply (ht y).trans
    have s : Holds m φ (Fin.cases y (three O.omegaSet x O.zero)) ↔ P y := by
      simp only [φ,eval_ex,eval_and,eval_mem,eval_all,eval_imp,cover_spec,at_spec]
      rfl
    exact ⟨fun h => s.mp h.2,fun h => ⟨bound h,s.mpr h⟩⟩
  refine ⟨t,(spec x).mpr ⟨O.zero,O.zero_mem,fun _ c => c.1⟩,?_⟩
  intro y hy z hz
  obtain ⟨n,hn,hp⟩ := (spec y).mp hy
  refine (spec z).mpr ⟨O.succ n,O.succ_mem _ hn,fun g c => ?_⟩
  have prior : Cover m g n x O.zero :=
    ⟨c.1,fun i hi => c.2 i ((O.successor n i).mpr (Or.inl hi))⟩
  exact c.2 n ((O.successor n n).mpr (Or.inr rfl)) (O.succ n) (O.successor n) y (hp g prior) z hz

end MembershipInduction

/-- Internal ε-induction, including parameters. The restriction to pure
formulas is essential for the use of Separation in ZF + WA₀. -/
theorem epsilonInduction (h : SatisfiesZFWA0 m j) {n} (φ : HF.Formula (n+1))
    (ρ : Fin n → V) (P : V → Prop) (spec : ∀ x, Holds m φ (Fin.cases x ρ) ↔ P x)
    (step : ∀ x, (∀ y, m y x → P y) → P x) : ∀ x, P x := by
  intro x
  obtain ⟨t,hx,trans⟩ := MembershipInduction.transitive_superset h x
  obtain ⟨a,ha⟩ := h.separation (.imp φ .bot) ρ t
  have bad (z : V) : m z a ↔ m z t ∧ ¬P z := (ha z).trans (and_congr Iff.rfl (not_congr (spec z)))
  by_contra fail
  obtain ⟨u,_,hu,minimal⟩ := MembershipInduction.core h .foundation a trivial
    ⟨x,trivial,(bad x).mpr ⟨hx,fail⟩⟩
  obtain ⟨hut,failu⟩ := (bad u).mp hu
  apply failu
  apply step
  intro v hv
  by_contra failv
  exact minimal v trivial ((bad v).mpr ⟨trans u hut v hv,failv⟩) hv

end WA0Beeper.Theory
