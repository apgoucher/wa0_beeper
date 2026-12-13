import WA0Beeper.Choice.LongPaths

/-!
# Dependent choice and distributivity

For a family of dense sets indexed by k, build a descending sequence
meeting one row at a time below a prescribed starting condition. The
rule must be total on all histories, even on those that are not chains.
We show by internal Foundation that the fallback clause never applies.
A bound for the completed chain then witnesses distributivity.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic Theory
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop}

namespace Distributivity

private def Good (m : V → V → Prop) (R D x s d y : V) :=
  Entry m R y x ∧ Entry m D d y ∧
    ∀ i, m i d → ∀ z, Entry m s i z → Entry m R y z

private def Candidate (m : V → V → Prop) (U R D x s y : V) :=
  ∃ d, Seq m s d U ∧ Good m R D x s d y

private def goodF {n} (R D x s d y : Fin n) : HF.Formula n :=
  andF (entry R y x) (andF (entry D d y) (.all (.imp (.mem 0 d.succ) (.all
    (.imp (entry s.succ.succ 1 0) (entry R.succ.succ y.succ.succ 0))))))

private def candidateF {n} (U R D x s y : Fin n) : HF.Formula n :=
  ex (andF (seqFormula s.succ 0 U.succ)
    (goodF R.succ D.succ x.succ s.succ 0 y.succ))

private theorem good_spec {n} (R D x s d y : Fin n) (ρ : Fin n → V) :
    Holds m (goodF R D x s d y) ρ ↔ Good m (ρ R) (ρ D) (ρ x) (ρ s) (ρ d) (ρ y) := by
  simp only [goodF,eval_and,eval_entry,eval_all,eval_imp,eval_mem,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem candidate_spec {n} (U R D x s y : Fin n) (ρ : Fin n → V) :
    Holds m (candidateF U R D x s y) ρ ↔ Candidate m (ρ U) (ρ R) (ρ D) (ρ x) (ρ s) (ρ y) := by
  simp only [candidateF,eval_ex,eval_and,eval_seq,good_spec,Fin.cases_succ,Fin.cases_zero]
  rfl

variable {U R D x k d s t : V} (Z : ModelsZF m)

private theorem typed (seq : Seq m s d U) {i y} (e : Entry m s i y) : m i d ∧ m y U := by
  obtain ⟨p,o,hp⟩ := e
  obtain ⟨i',y',hi,hy,o'⟩ := seq.2.2 _ hp
  obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
  exact ⟨hi,hy⟩

include Z

private theorem domain {a} (u : Seq m s d U) (v : Seq m s a U) : d = a := by
  have spec {b} (w : Seq m s b U) (i) : m i b ↔ ∃ y, Entry m s i y :=
    ⟨fun h => (w.2.1 _ h).imp fun _ => And.right,fun ⟨_,e⟩ => (typed w e).1⟩
  exact Z.core .extensionality _ trivial _ trivial fun i _ => (spec u i).trans (spec v i).symm

private theorem pair (a b : V) : ∃ p, Doubleton m a b p := by
  obtain ⟨p,_,hp⟩ := Z.core .pairing a trivial b trivial
  exact ⟨p,fun z => hp z trivial⟩

private theorem bound (A B : V) :
    ∃ c, ∀ i y p, m i A → m y B → Ordered m i y p → m p c := by
  obtain ⟨a,ha⟩ := pair Z A B
  obtain ⟨u,_,hu⟩ := Z.core .union a trivial
  obtain ⟨b,_,hb⟩ := Z.core .powerSet u trivial
  obtain ⟨c,_,hc⟩ := Z.core .powerSet b trivial
  refine ⟨c,?_⟩
  rintro i y p hi hy ⟨s,t,hs,ht,hp⟩
  have iu := (hu i trivial).mpr ⟨A,trivial,(ha A).mpr (.inl rfl),hi⟩
  have yu := (hu y trivial).mpr ⟨B,trivial,(ha B).mpr (.inr rfl),hy⟩
  apply (hc p trivial).mpr
  intro v _ hv
  apply (hb v trivial).mpr
  intro w _ hw
  rcases (hp v).mp hv with rfl|rfl
  · rcases (hs w).mp hw with rfl|rfl <;> exact iu
  · rcases (ht w).mp hw with rfl|rfl
    · exact iu
    · exact yu

/-- A set-coded total rule. The fallback is allowed only if there is
no valid step, and no restriction is placed on that fallback. -/
private theorem rule (U R D x : V) (ok : IsOrdinal m k) :
    ∃ r, ∀ d, m d k → ∀ s, Seq m s d U → ∀ y, m y U →
      (Entry m r s y ↔ Candidate m U R D x s y ∨ ¬∃ z, m z U ∧ Candidate m U R D x s z) := by
  obtain ⟨b,hb⟩ := bound Z k U
  obtain ⟨a,_,ha⟩ := Z.core .powerSet b trivial
  obtain ⟨c,hc⟩ := bound Z a U
  -- [y,s,p,U,R,D,x] and an optional alternative z.
  let q : HF.Formula 5 := ex (ex (andF (ordered 1 0 2) (orF
    (candidateF 3 4 5 6 1 0) (.imp (ex (andF (.mem 0 4) (candidateF 4 5 6 7 2 0))) .bot))))
  obtain ⟨r,hr⟩ := Z.sep q (Fin.cases U (three R D x)) c
  have spec (p) : m p r ↔ m p c ∧ ∃ s y, Ordered m s y p ∧
      (Candidate m U R D x s y ∨ ¬∃ z, m z U ∧ Candidate m U R D x s z) := by
    apply (hr p).trans
    simp only [q,eval_ex,eval_and,eval_ordered,eval_or,eval_imp,eval_mem,candidate_spec]
    rfl
  refine ⟨r,fun d dk s seq y hy => ?_⟩
  constructor
  · rintro ⟨p,o,hp⟩
    obtain ⟨_,s',y',o',ans⟩ := (spec p).mp hp
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact ans
  · intro ans
    have sa : m s a := by
      apply (ha s trivial).mpr
      intro w _ hw
      obtain ⟨i,z,hi,hz,o⟩ := seq.2.2 _ hw
      exact hb i z w (ok.1 _ dk _ hi) hz o
    obtain ⟨u,hu⟩ := pair Z s s
    obtain ⟨v,hv⟩ := pair Z s y
    obtain ⟨p,hp⟩ := pair Z u v
    have o : Ordered m s y p := ⟨u,v,hu,hv,hp⟩
    exact ⟨p,o,(spec p).mpr ⟨hc _ _ _ sa hy o,s,y,o,ans⟩⟩

end Distributivity

open Distributivity

/-- With DC of length k, a preorder closed under chains of lengths ≤ k
meets k dense requirements simultaneously, in the sense of lying below
a member of each dense set. The sets need not be downward closed. -/
theorem distributive (Z : ModelsZF m) (U R k D : V) (ok : IsOrdinal m k) (dc : DC m k)
    (refl : ∀ x, m x U → Entry m R x x)
    (trans : ∀ a b c, m a U → m b U → m c U →
      Entry m R a b → Entry m R b c → Entry m R a c)
    (closed : ∀ d, (m d k ∨ d = k) → ∀ s, Seq m s d U →
      (∀ i j x y, m i j → m j d → Entry m s i x → Entry m s j y → Entry m R y x) →
      ∃ z, m z U ∧ ∀ i x, m i d → Entry m s i x → Entry m R z x)
    (dense : ∀ i, m i k → ∀ x, m x U → ∃ y, m y U ∧ Entry m R y x ∧ Entry m D i y) :
    ∀ x, m x U → ∃ z, m z U ∧ Entry m R z x ∧
      ∀ i, m i k → ∃ y, m y U ∧ Entry m R z y ∧ Entry m D i y := by
  intro x hx
  -- Keep the initial condition as an extra upper bound, even at length zero.
  have lower (d) (dk : m d k ∨ d = k) (s) (seq : Seq m s d U)
      (steps : ∀ a, m a d → ∀ y, Entry m s a y → Good m R D x s a y) :
      ∃ z, m z U ∧ Entry m R z x ∧ ∀ i v, m i d → Entry m s i v → Entry m R z v := by
    by_cases ne : ∃ i, m i d
    · obtain ⟨z,hz,low⟩ := closed d dk s seq
        (fun i j v w ij jd iv jw => (steps j jd w jw).2.2 i ij v iv)
      obtain ⟨i,hi⟩ := ne
      obtain ⟨v,hv,e⟩ := seq.2.1 i hi
      exact ⟨z,hz,trans _ _ _ hz hv hx (low _ _ hi e) (steps i hi v e).1,low⟩
    · exact ⟨x,hx,refl _ hx,fun i _ hi _ => (ne ⟨i,hi⟩).elim⟩
  obtain ⟨r,hr⟩ := rule Z U R D x ok
  obtain ⟨t,seq,legal⟩ := dc U r ⟨x,hx⟩ (by
    intro d dk s hs
    by_cases yes : ∃ y, m y U ∧ Candidate m U R D x s y
    · obtain ⟨y,hy,c⟩ := yes
      exact ⟨y,hy,(hr d dk s hs y hy).mpr (Or.inl c)⟩
    · exact ⟨x,hx,(hr d dk s hs x hx).mpr (Or.inr yes)⟩)
  -- At a first failure, the preceding chain has a bound. Density then
  -- gives a candidate, which excludes the fallback.
  let p : HF.Formula 5 := ex (andF (entry 5 1 0) (goodF 2 3 4 5 1 0))
  obtain ⟨b,hb⟩ := Z.sep (.imp p .bot) (Fin.cases R (three D x t)) k
  have spec (a) : m a b ↔ m a k ∧ ¬∃ y, Entry m t a y ∧ Good m R D x t a y := by
    apply (hb a).trans
    simp only [p,eval_imp,eval_ex,eval_and,eval_entry,good_spec]
    rfl
  have good (a) (ak : m a k) : ∃ y, Entry m t a y ∧ Good m R D x t a y := by
    by_contra fail
    obtain ⟨d,_,hd,least⟩ := Z.core .foundation b trivial ⟨a,trivial,(spec a).mpr ⟨ak,fail⟩⟩
    obtain ⟨dk,bad⟩ := (spec d).mp hd
    obtain ⟨s,y,hs,sub,atD,step⟩ := legal d dk
    have before (i) (hi : m i d) (v) (ev : Entry m s i v) : Good m R D x s i v := by
      have prev : ∃ w, Entry m t i w ∧ Good m R D x t i w :=
        Classical.byContradiction fun no => least i trivial ((spec i).mpr ⟨ok.1 _ dk _ hi,no⟩) hi
      obtain ⟨w,ew,wx,hit,prior⟩ := prev
      obtain rfl := seq.1 _ _ _ ew (sub i hi v ev)
      exact ⟨wx,hit,fun l li z ez => prior _ li _ (sub l (ok.2 _ dk _ hi _ li) z ez)⟩
    obtain ⟨z,hz,zx,low⟩ := lower d (.inl dk) s hs before
    obtain ⟨u,hu,uz,hit⟩ := dense _ dk _ hz
    have possible : Candidate m U R D x s u :=
      ⟨d,hs,trans _ _ _ hu hz hx uz zx,hit,
        fun i hi v ev => trans _ _ _ hu hz (typed hs ev).2 uz (low i v hi ev)⟩
    have chose := ((hr d dk s hs y (typed seq atD).2).mp step).resolve_right
      (fun no => no ⟨u,hu,possible⟩)
    obtain ⟨d',hs',yx,hit',prior⟩ := chose
    obtain rfl := domain Z hs' hs
    apply bad
    refine ⟨y,atD,yx,hit',fun i hi v ev => ?_⟩
    obtain ⟨w,_,ew⟩ := hs.2.1 i hi
    exact seq.1 _ _ _ (sub i hi w ew) ev ▸ prior i hi w ew
  have all (a) (ak : m a k) (y) (e : Entry m t a y) : Good m R D x t a y := by
    obtain ⟨v,ev,hv⟩ := good a ak
    exact seq.1 _ _ _ ev e ▸ hv
  obtain ⟨z,hz,zx,low⟩ := lower k (Or.inr rfl) t seq all
  refine ⟨z,hz,zx,fun i hi => ?_⟩
  obtain ⟨y,hy,e⟩ := seq.2.1 i hi
  exact ⟨y,hy,low i y hi e,(all i hi y e).2.1⟩

end WA0Beeper.Choice.SetForcing
