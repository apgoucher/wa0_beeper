import WA0Beeper.Choice.Projection

/-!
# The canonical name listing the values of a ground set of names

A single listing works for every stage, by giving every entry the empty
(unconditional) tag. Its definition is pure, hence respected by j.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two)
open Extension Certificate

variable {V : Type} {m : V → V → Prop} {j : V → V}
  (h : SatisfiesZFWA0 m j)

namespace Listing

private def Lists (m : V → V → Prop) (A t : V) :=
  ∀ z, m z t ↔ ∃ x c, m x A ∧ Empty m c ∧ Ordered m x c z

include h

private theorem ext {x y : V} (e : ∀ z, m z x ↔ m z y) : x = y :=
  (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality)
    x trivial y trivial (fun z _ => e z)

private theorem pair_unique {x y a b : V} (f : Ordered m x y a) (g : Ordered m x y b) : a = b := by
  obtain ⟨s,t,hs,ht,ha⟩ := f
  obtain ⟨u,v,hu,hv,hb⟩ := g
  have e := ext h (fun z => (hs z).trans (hu z).symm)
  have k := ext h (fun z => (ht z).trans (hv z).symm)
  subst u v
  exact ext h fun z => (ha z).trans (hb z).symm

private def listed {n} (z A : Fin n) : HF.Formula n :=
  ex (ex (andF (.mem 1 A.succ.succ) (andF (empty 0) (ordered 1 0 z.succ.succ))))

omit h in
private theorem listed_spec {n} (z A : Fin n) (ρ : Fin n → V) :
    Holds m (listed z A) ρ ↔ ∃ x c, m x (ρ A) ∧ Empty m c ∧ Ordered m x c (ρ z) := by
  simp only [listed,eval_ex,eval_and,eval_mem,eval_empty,eval_ordered,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem exists_listing (A : V) : ∃ t, Lists m A t := by
  let O := omegaOfZF h
  obtain ⟨c,tr,ha,he,_⟩ := hull h A O.zero A
  obtain ⟨b,_,_,pair⟩ := doublePower h c tr
  obtain ⟨t,ht⟩ := h.separation (n := 1) (listed 0 1) (fun _ => A) b
  refine ⟨t,fun z => (ht z).trans ?_⟩
  change (m z b ∧ Holds m _ _) ↔ _
  rw [listed_spec]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  obtain ⟨x,y,hx,hy,ord⟩ := a
  have e : y = O.zero := ext h fun u => iff_of_false (hy u) (O.empty u)
  subst y
  obtain ⟨u,hu,ub⟩ := pair x O.zero (tr A ha x hx) he
  exact (pair_unique h hu ord) ▸ ub

def name (A : V) := (exists_listing h A).choose

private theorem spec (A : V) : Lists m A (name h A) := (exists_listing h A).choose_spec

theorem membership (A z : V) :
    m z (name h A) ↔ ∃ x c, m x A ∧ Empty m c ∧ Ordered m x c z := spec h A z

theorem shift (A : V) : j (name h A) = name h (j A) := by
  let p : HF.Formula 2 := .all (andF (.imp (.mem 0 2) (listed 0 1))
    (.imp (listed 0 1) (.mem 0 2)))
  have eval (a t : V) : Holds m p (two a t) ↔ Lists m a t := by
    simp only [p,eval_all,eval_and,eval_imp,eval_mem,listed_spec]
    apply forall_congr'
    intro z
    exact ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩
  have e := (h.elementary p (two A (name h A))).mp ((eval _ _).mpr (spec h A))
  have eq : j ∘ two A (name h A) = two (j A) (j (name h A)) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at e
  exact ext h fun z => ((eval _ _).mp e z).trans (spec h (j A) z).symm

theorem entries (A x c : V) : Entry m (name h A) x c ↔ m x A ∧ Empty m c := by
  constructor
  · rintro ⟨z,oz,hz⟩
    obtain ⟨u,v,hu,hv,ou⟩ := (spec h A z).mp hz
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective oz ou
    exact ⟨hu,hv⟩
  · rintro ⟨hx,hc⟩
    obtain ⟨s,tr,hs,ht,_⟩ := hull h x c x
    obtain ⟨_,_,_,pair⟩ := doublePower h s tr
    obtain ⟨z,oz,_⟩ := pair x c hs ht
    exact ⟨z,oz,(spec h A z).mpr ⟨x,c,hx,hc,oz⟩⟩

theorem value {P : Order m} (G : P.Generic) (A : V) (z : Obj h G) :
    mem h G z (val h G (name h A)) ↔ ∃ x, m x A ∧ val h G x = z := by
  rw [mem_iff_active]
  constructor
  · rintro ⟨_,_,x,⟨c,k,_⟩,e⟩
    exact ⟨x,((entries h _ _ _).mp k).1,e⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨p,hp⟩ := G.nonempty
    let O := omegaOfZF h
    exact ⟨p,hp,x,⟨_,(entries h _ _ _).mpr ⟨hx,O.empty⟩,Or.inl O.empty⟩,e⟩

theorem adjoin {P Q : Order m} {A : V} (N : Early P Q A) :
    ∃ S, Early P Q S ∧ m (name h A) S ∧ ∀ x, m x A → m x S := by
  let t := name h A
  obtain ⟨u,hu⟩ := Omega.doubleton h t t
  obtain ⟨v,hv⟩ := Omega.doubleton h A u
  obtain ⟨S,_,hS⟩ := (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .union) v trivial
  have specS (x) : m x S ↔ m x A ∨ x = t := by
    apply (hS x trivial).trans
    constructor
    · rintro ⟨w,_,hw,hx⟩
      rcases (hv _).mp hw with rfl|rfl
      · exact Or.inl hx
      · exact Or.inr (((hu x).mp hx).elim id id)
    · rintro (hx|rfl)
      · exact ⟨A,trivial,(hv _).mpr (Or.inl rfl),hx⟩
      · exact ⟨u,trivial,(hv _).mpr (Or.inr rfl),(hu _).mpr (Or.inl rfl)⟩
  refine ⟨S,⟨?_,?_⟩,(specS _).mpr (Or.inr rfl),fun x hx => (specS _).mpr (Or.inl hx)⟩
  · intro x y c hx he
    apply (specS _).mpr
    left
    rcases (specS _).mp hx with k|rfl
    · exact N.down k he
    · exact ((entries h _ _ _).mp he).1
  · intro x y c d hx he tag hd
    rcases (specS _).mp hx with k|rfl
    · exact N.tags k he tag hd
    · exact (((entries h _ _ _).mp he).2 d ((tag d).mpr (Or.inl rfl))).elim

end Listing
end WA0Beeper.Choice.SetForcing
