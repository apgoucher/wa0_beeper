import WA0Beeper.Choice.GenericZF
import WA0Beeper.Theory.Amenability

/-!
# The graph of a lifted action is a set in the generic extension

For any ground set S of names, amenability supplies the graph of the
ground embedding on S. Replace each pair (τ,jτ) by a *name* for the pair
([τ],[jτ]) and take the range of these names in the extension. The result
is a set, with no need to choose one representative per equivalence class
or to assume the graph is already present. A final Separation restricts
to the source of the partial embedding.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P : Order m} (h : SatisfiesZFWA0 m j) (G : P.Generic)

namespace PairName

private def Unordered (m : V → V → Prop) (x y t : V) :=
  ∃ c a b, Empty m c ∧ Ordered m x c a ∧ Ordered m y c b ∧ Doubleton m a b t

private def unorderedF {r} (x y t : Fin r) : HF.Formula r :=
  ex (ex (ex (andF (empty 2) (andF (ordered x.succ.succ.succ 2 1)
    (andF (ordered y.succ.succ.succ 2 0) (doubleton 1 0 t.succ.succ.succ))))))

private theorem unordered_spec {r} (x y t : Fin r) (ρ : Fin r → V) :
    Holds m (unorderedF x y t) ρ ↔ Unordered m (ρ x) (ρ y) (ρ t) := by
  simp only [unorderedF,eval_ex,eval_and,eval_empty,eval_ordered,eval_doubleton,
    Fin.cases_zero,Fin.cases_succ]
  rfl

def Pair (m : V → V → Prop) (x y t : V) :=
  ∃ a b, Unordered m x x a ∧ Unordered m x y b ∧ Unordered m a b t

def pairF {r} (x y t : Fin r) : HF.Formula r :=
  ex (ex (andF (unorderedF x.succ.succ x.succ.succ 1)
    (andF (unorderedF x.succ.succ y.succ.succ 0) (unorderedF 1 0 t.succ.succ))))

theorem pair_spec {r} (x y t : Fin r) (ρ : Fin r → V) :
    Holds m (pairF x y t) ρ ↔ Pair m (ρ x) (ρ y) (ρ t) := by
  simp only [pairF,eval_ex,eval_and,unordered_spec,Fin.cases_zero,Fin.cases_succ]
  rfl

/-- A pure relation between a ground pair t and a name u for the pair
of its interpreted components. -/
private def Names (m : V → V → Prop) (t u : V) :=
  ∃ x y, Ordered m x y t ∧ Pair m x y u

private def namesF {r} (t u : Fin r) : HF.Formula r :=
  ex (ex (andF (ordered 1 0 t.succ.succ) (pairF 1 0 u.succ.succ)))

private theorem names_spec {r} (t u : Fin r) (ρ : Fin r → V) :
    Holds m (namesF t u) ρ ↔ Names m (ρ t) (ρ u) := by
  simp only [namesF,eval_ex,eval_and,eval_ordered,pair_spec,Fin.cases_zero,Fin.cases_succ]
  rfl

include h in
private theorem unordered (x y : V) : ∃ t, Unordered m x y t := by
  let O := omegaOfZF h
  obtain ⟨a,ha⟩ := Theory.Sets.orderedPair h x O.zero
  obtain ⟨b,hb⟩ := Theory.Sets.orderedPair h y O.zero
  obtain ⟨t,ht⟩ := Omega.doubleton h a b
  exact ⟨t,O.zero,a,b,O.empty,ha,hb,ht⟩

include h in
theorem pair (x y : V) : ∃ t, Pair m x y t := by
  obtain ⟨a,ha⟩ := unordered h x x
  obtain ⟨b,hb⟩ := unordered h x y
  obtain ⟨t,ht⟩ := unordered h a b
  exact ⟨t,a,b,ha,hb,ht⟩

private theorem unordered_val {x y t} (k : Unordered m x y t) :
    Doubleton (mem h G) (val h G x) (val h G y) (val h G t) := by
  obtain ⟨c,a,b,hc,ha,hb,ht⟩ := k
  intro z
  rw [mem_iff_active]
  constructor
  · rintro ⟨p,_,u,⟨d,⟨v,hv,hvt⟩,_⟩,rfl⟩
    rcases (ht v).mp hvt with rfl | rfl
    · exact Or.inl (congrArg (val h G) (Omega.ordered_injective hv ha).1)
    · exact Or.inr (congrArg (val h G) (Omega.ordered_injective hv hb).1)
  · obtain ⟨p,hp⟩ := G.nonempty
    rintro (rfl|rfl)
    · exact ⟨p,hp,x,⟨c,⟨a,ha,(ht _).mpr (.inl rfl)⟩,.inl hc⟩,rfl⟩
    · exact ⟨p,hp,y,⟨c,⟨b,hb,(ht _).mpr (.inr rfl)⟩,.inl hc⟩,rfl⟩

theorem pair_val {x y t} (k : Pair m x y t) :
    Ordered (mem h G) (val h G x) (val h G y) (val h G t) := by
  obtain ⟨a,b,ha,hb,ht⟩ := k
  exact ⟨_,_,unordered_val h G ha,unordered_val h G hb,unordered_val h G ht⟩

include h in
private theorem collect (g : V) (pairs : ∀ t, m t g → ∃ x y, Ordered m x y t) :
    ∃ b, (∀ t, m t g → ∃ u, m u b ∧ Names m t u) ∧ ∀ u, m u b → ∃ t, m t g ∧ Names m t u := by
  obtain ⟨a,ha⟩ := h.collection (n := 0) (namesF 1 0) g Fin.elim0 (by
    intro t ht
    obtain ⟨x,y,ot⟩ := pairs t ht
    obtain ⟨u,k⟩ := pair h x y
    exact ⟨u,(names_spec _ _ _).mpr ⟨x,y,ot,k⟩⟩)
  obtain ⟨b,hb⟩ := h.separation (n := 1) (ex (andF (.mem 0 2) (namesF 0 1))) (fun _ => g) a
  have spec (u : V) : m u b ↔ m u a ∧ ∃ t, m t g ∧ Names m t u := by
    apply (hb u).trans
    apply and_congr Iff.rfl
    change Holds m _ _ ↔ _
    simp only [eval_ex,eval_and,eval_mem,names_spec]
    rfl
  refine ⟨b,?_,fun u hu => ((spec u).mp hu).2⟩
  intro t ht
  obtain ⟨u,hu,k⟩ := ha t ht
  have p : Names m t u := (names_spec _ _ _).mp k
  exact ⟨u,(spec u).mpr ⟨hu,t,ht,p⟩,p⟩

end PairName

open PairName

/-- Evaluate the two coordinates of every pair of names in a set. -/
theorem graph_values (g : V) (pairs : ∀ t, m t g → ∃ x y, Ordered m x y t) :
    ∃ b, (∀ u v, Entry (mem h G) b u v ↔ ∃ x y, Entry m g x y ∧ val h G x = u ∧ val h G y = v) ∧
      ∀ t, mem h G t b → ∃ x y, Entry m g x y ∧ Ordered (mem h G) (val h G x) (val h G y) t := by
  obtain ⟨a,all,only⟩ := collect h g pairs
  obtain ⟨b,hb⟩ := range h G a
  have clean (t) (ht : mem h G t b) :
      ∃ x y, Entry m g x y ∧ Ordered (mem h G) (val h G x) (val h G y) t := by
    obtain ⟨u,hu,rfl⟩ := (hb _).mp ht
    obtain ⟨z,hz,x,y,oz,k⟩ := only u hu
    exact ⟨x,y,⟨z,oz,hz⟩,pair_val h G k⟩
  refine ⟨b,fun u v => ?_,clean⟩
  constructor
  · rintro ⟨t,ot,ht⟩
    obtain ⟨x,y,he,k⟩ := clean t ht
    exact ⟨x,y,he,Omega.ordered_injective k ot⟩
  · rintro ⟨x,y,⟨z,oz,hz⟩,rfl,rfl⟩
    obtain ⟨u,hu,x',y',oz',k⟩ := all z hz
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective oz oz'
    exact ⟨val h G u,pair_val h G k,(hb _).mpr ⟨u,hu,rfl⟩⟩

/-- Evaluating all pairs (τ,jτ) over S gives an actual set. The resulting
relation need not be functional until the lifting criterion is used. -/
theorem graph_action (S : V) :
    ∃ b, (∀ x y, Entry (mem h G) b x y ↔ ∃ τ, m τ S ∧ val h G τ = x ∧ val h G (j τ) = y) ∧
      ∀ t, mem h G t b → ∃ τ, m τ S ∧ Ordered (mem h G) (val h G τ) (val h G (j τ)) t := by
  obtain ⟨g,hg,clean⟩ := h.amenable S 1
  obtain ⟨b,hb,k⟩ := graph_values h G g (by
    intro t ht
    obtain ⟨x,_,hx⟩ := clean t ht
    exact ⟨_,_,hx⟩)
  refine ⟨b,fun x y => (hb _ _).trans ?_,?_⟩
  · constructor
    · rintro ⟨u,v,he,rfl,rfl⟩
      obtain ⟨hu,rfl⟩ := (hg u v).mp he
      exact ⟨u,hu,rfl,rfl⟩
    · rintro ⟨u,hu,rfl,rfl⟩
      exact ⟨u,j u,(hg _ _).mpr ⟨hu,rfl⟩,rfl,rfl⟩
  · intro t ht
    obtain ⟨u,v,he,ot⟩ := k t ht
    obtain ⟨hu,rfl⟩ := (hg u v).mp he
    exact ⟨u,hu,ot⟩

/-- Restrict the preceding relation to a source set D. Only names whose
values are in D have to obey the lifting criterion. In particular S may
be the set of first coordinates appearing in a name for D. -/
theorem graph_of_names (S : V) (D : Obj h G) (f : Obj h G → Obj h G)
    (cover : ∀ x, mem h G x D → ∃ τ, m τ S ∧ val h G τ = x)
    (action : ∀ τ, m τ S → mem h G (val h G τ) D → f (val h G τ) = val h G (j τ)) :
    ∃ g, (∀ x y, Entry (mem h G) g x y ↔ mem h G x D ∧ y = f x) ∧
      ∀ t, mem h G t g → ∃ x, mem h G x D ∧ Ordered (mem h G) x (f x) t := by
  obtain ⟨b,hb,_⟩ := graph_action h G S
  let φ : HF.Formula 2 := ex (ex (andF (.mem 1 3) (VonNeumannArithmetic.ordered 1 0 2)))
  obtain ⟨g,hg⟩ := separation h G φ (fun _ => D) b
  have spec (t : Obj h G) : mem h G t g ↔ mem h G t b ∧
      ∃ x y, mem h G x D ∧ Ordered (mem h G) x y t := by
    apply (hg t).trans
    apply and_congr Iff.rfl
    simp only [φ,eval_ex,eval_and,eval_mem,eval_ordered]
    rfl
  have clean (t : Obj h G) (ht : mem h G t g) :
      ∃ x, mem h G x D ∧ Ordered (mem h G) x (f x) t := by
    obtain ⟨htb,x,y,hx,ot⟩ := (spec t).mp ht
    obtain ⟨τ,hτ,rfl,rfl⟩ := (hb x y).mp ⟨t,ot,htb⟩
    exact ⟨_,hx,by rwa [action τ hτ hx]⟩
  refine ⟨g,fun x y => ?_,clean⟩
  constructor
  · rintro ⟨t,ot,ht⟩
    obtain ⟨u,hu,ou⟩ := clean t ht
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ot ou
    exact ⟨hu,rfl⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨τ,hτ,rfl⟩ := cover x hx
    obtain ⟨t,ot,ht⟩ := (hb _ _).mpr ⟨τ,hτ,rfl,(action τ hτ hx).symm⟩
    exact ⟨t,ot,(spec t).mpr ⟨ht,_,_,hx,ot⟩⟩

end WA0Beeper.Choice.SetForcing.Extension
