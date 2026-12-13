import WA0Beeper.Choice.DependentLift
import WA0Beeper.Choice.QuotientOrder

/-!
# Recovering a sequence from readings in the earlier forcing

Tag the name for the pair (check(i), a) by each old condition that
reads a at index i. Different representatives of the same value are
allowed. Functionality follows by applying the lift to these readings.
The lift fixes the checked domain and introduces no new indices, so the
lifted graph is exactly the requested sequence.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.WholeLift
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two three)
open Extension CheckName

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} {h : SatisfiesZFWA0 m j}
  {G : P.Generic} {F : Q.Generic} {n : ℕ}

/-- Two applications of Collection bound the pair names for k × S. -/
private theorem pair_bound (h : SatisfiesZFWA0 m j) (k S : V) :
    ∃ c, ∀ i, m i k → ∀ a, m a S → ∃ z, m z c ∧ PairName.Pair m (check h i) a z := by
  let q : HF.Formula 3 := ex (andF (formula h 3 0) (PairName.pairF 0 2 1))
  have qs (z a i) : Holds m q (three z a i) ↔ PairName.Pair m (check h i) a z := by
    simp only [q,eval_ex,eval_and,formula_spec,PairName.pair_spec]
    change (∃ u, u = check h i ∧ PairName.Pair m u a z) ↔ _
    rw [exists_eq_left]
  let p : HF.Formula 3 := .all (.imp (.mem 0 3)
    (ex (andF (.mem 0 2) (ex (andF (formula h 4 0) (PairName.pairF 0 2 1))))))
  have ps (b i) : Holds m p (three b i S) ↔
      ∀ a, m a S → ∃ z, m z b ∧ PairName.Pair m (check h i) a z := by
    simp only [p,eval_all,eval_imp,eval_mem,eval_ex,eval_and,formula_spec,PairName.pair_spec]
    change (∀ a, m a S → ∃ z, m z b ∧ ∃ u, u = check h i ∧ PairName.Pair m u a z) ↔ _
    simp only [exists_eq_left]
  obtain ⟨t,ht⟩ := h.collection p k (fun _ => S) (by
    intro i _
    obtain ⟨b,hb⟩ := h.collection q S (fun _ => i) (by
      intro a _
      obtain ⟨z,hz⟩ := PairName.pair h (check h i) a
      exact ⟨z,(qs z a i).mpr hz⟩)
    refine ⟨b,(ps b i).mpr ?_⟩
    intro a ha
    obtain ⟨z,hz,ok⟩ := hb a ha
    exact ⟨z,hz,(qs z a i).mp ok⟩)
  obtain ⟨c,_,hc⟩ := (PureZFCore.sentence_spec ..).mp (h.core .union) t trivial
  refine ⟨c,?_⟩
  intro i hi a ha
  obtain ⟨b,hb,e⟩ := ht i hi
  obtain ⟨z,hz,o⟩ := (ps b i).mp e a ha
  exact ⟨z,(hc z trivial).mpr ⟨b,trivial,hb,hz⟩,o⟩

private theorem pair_unique {x y w v : Obj h G}
    (o : Ordered (mem h G) x y w) (p : Ordered (mem h G) x y v) : w = v := by
  have dbl {a b s t} (u : Doubleton (mem h G) a b s) (v : Doubleton (mem h G) a b t) :
      s = t := extensional h G fun z => (u z).trans (v z).symm
  obtain ⟨a,b,ha,hb,hw⟩ := o
  obtain ⟨s,t,hs,ht,hv⟩ := p
  obtain rfl := dbl ha hs
  obtain rfl := dbl hb ht
  exact dbl hw hv

private def Read (G : P.Generic) (R i a : V) : Prop :=
  ∃ d, G.holds d ∧ ∃ w, Ordered m i a w ∧ Entry m R w d

private theorem old_graph (h : SatisfiesZFWA0 m j) (G : P.Generic) (k S R : V) :
    ∃ u, ∀ z, mem h G z u ↔ ∃ i a, m i k ∧ m a S ∧ Read G R i a ∧
      Ordered (mem h G) (checkedSet h G i) (val h G a) z := by
  obtain ⟨c,cover⟩ := pair_bound h k S
  obtain ⟨b,bound⟩ := bounds h P c
  -- Slots [check(i),w,a,i,d,z,k,S,R] at the innermost test.
  let test : HF.Formula 9 := andF (.mem 3 6) <| andF (.mem 2 7) <|
    andF (ordered 3 2 1) <| andF (entry 8 1 4) <| andF (formula h 3 0) (PairName.pairF 0 2 5)
  let q : HF.Formula 5 := ex (ex (ex (ex test)))
  let T (d z) := ∃ i a w, m i k ∧ m a S ∧ Ordered m i a w ∧ Entry m R w d ∧
    PairName.Pair m (check h i) a z
  obtain ⟨u,_,hu⟩ := realize h G bound q (three k S R) T (by
    intro d z
    simp only [q,test,eval_ex,eval_and,eval_mem,eval_ordered,eval_entry,formula_spec,PairName.pair_spec]
    change (∃ i a w v, m i k ∧ m a S ∧ Ordered m i a w ∧ Entry m R w d ∧
      v = check h i ∧ PairName.Pair m v a z) ↔ T d z
    simp only [T,exists_and_left,exists_eq_left])
  refine ⟨val h G u,fun z => (hu z).trans ?_⟩
  constructor
  · rintro ⟨d,hd,t,_,⟨i,a,w,hi,ha,o,e,p⟩,rfl⟩
    exact ⟨i,a,hi,ha,⟨d,hd,w,o,e⟩,PairName.pair_val h G p⟩
  · rintro ⟨i,a,hi,ha,⟨d,hd,w,o,e⟩,p⟩
    obtain ⟨t,ht,q⟩ := cover i hi a ha
    exact ⟨d,hd,t,ht,⟨i,a,w,hi,ha,o,e,q⟩,pair_unique (PairName.pair_val h G q) p⟩

theorem map_entry (L : WholeLift h G F n) {u i y : Obj h G} (e : Entry (mem h G) u i y) :
    Entry (mem h F) (L.map u) (L.map i) (L.map y) :=
  (eval_entry _ 0 1 2 (L.map ∘ three u i y)).mp
    ((L.elementary _ _).mp ((eval_entry _ _ _ _ _).mpr e))

theorem old_sequence (L : WholeLift h G F n)
    (k : V) (fixed : j^[n] k = k) (below : ∀ i, m i k → j^[n] i = i)
    (x S : V) (cover : ∀ y c, Entry m x y c → m y S)
    (Y : Obj h F) (image : ∀ z, mem h F z Y ↔ ∃ y, mem h G y (val h G x) ∧ z = L.map y)
    (t : Obj h F) (ht : Seq (mem h F) t (checkedSet h F k) Y)
    (R : V) (read : ∀ i, m i k → ∀ a, m a S →
      (Entry (mem h F) t (checkedSet h F i) (L.map (val h G a)) ↔
        ∃ b, m b S ∧ val h G b = val h G a ∧
          ∃ d, G.holds d ∧ ∃ w, Ordered m i b w ∧ Entry m R w d)) :
    ∃ u, L.map u = t := by
  obtain ⟨u,hu⟩ := old_graph h G k S R
  let C := (atomic_equations h P).checkMap h G
  let E := (atomic_equations h Q).checkMap h F
  have at_index (i) (hi : m i k) : L.map (checkedSet h G i) = checkedSet h F i :=
    L.fixed_check i (below i hi)
  have sound (d y) (e : Entry (mem h G) u d y) : Entry (mem h F) t (L.map d) (L.map y) := by
    obtain ⟨p,o,hp⟩ := e
    obtain ⟨i,a,hi,ha,r,o'⟩ := (hu p).mp hp
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    rw [at_index i hi]
    exact (read i hi a ha).mpr ⟨a,ha,rfl,r⟩
  have functional : Functional (mem h G) u :=
    fun d y z ey ez => L.injective (ht.1 _ _ _ (sound d y ey) (sound d z ez))
  have fn : Functional (mem h F) (L.map u) :=
    (eval_functional _ 0 (L.map ∘ (fun _ : Fin 1 => u))).mp
      ((L.elementary _ _).mp ((eval_functional _ _ _).mpr functional))
  have contains (p) (hp : mem h F p t) : mem h F p (L.map u) := by
    obtain ⟨d,y,hd,hy,o⟩ := ht.2.2 p hp
    obtain ⟨i,hi,rfl⟩ := (E.members (x := k) trivial d).mp hd
    obtain ⟨z,hz,rfl⟩ := (image y).mp hy
    obtain ⟨q,_,a,active,rfl⟩ := (mem_iff_active h G z x).mp hz
    have ha := cover a _ active.choose_spec.1
    obtain ⟨b,hb,eq,r⟩ := (read i hi a ha).mp ⟨p,o,hp⟩
    obtain ⟨s,hs⟩ := pairing h G (checkedSet h G i) (checkedSet h G i)
    obtain ⟨v,hv⟩ := pairing h G (checkedSet h G i) (val h G b)
    obtain ⟨w,hw⟩ := pairing h G s v
    have ow : Ordered (mem h G) (checkedSet h G i) (val h G b) w := ⟨s,v,hs,hv,hw⟩
    have e := L.map_entry (u := u) ⟨w,ow,(hu w).mpr ⟨i,b,hi,hb,r,ow⟩⟩
    rw [at_index i hi,eq] at e
    obtain ⟨p',o',hp'⟩ := e
    exact pair_unique o' o ▸ hp'
  -- The assertion that every row has an index in the domain transfers
  -- to the lift. This excludes stray rows even for ill-founded models.
  let φ : HF.Formula 2 := .all (.imp (.mem 0 1)
    (ex (ex (andF (.mem 1 4) (ordered 1 0 2)))))
  have spec {A : Type} (r : A → A → Prop) (g b : A) :
      Holds r φ (two g b) ↔ ∀ p, r p g → ∃ d y, r d b ∧ Ordered r d y p := by
    simp only [φ,eval_all,eval_imp,eval_mem,eval_ex,eval_and,eval_ordered]
    rfl
  have clean : Holds (mem h G) φ (two u (checkedSet h G k)) := by
    apply (spec ..).mpr
    intro p hp
    obtain ⟨i,a,hi,_,_,o⟩ := (hu p).mp hp
    exact ⟨_,_,C.forward trivial hi,o⟩
  have moved := (L.elementary _ _).mp clean
  rw [show L.map ∘ two u (checkedSet h G k) = two (L.map u) (checkedSet h F k) from
    funext (Fin.cases rfl fun _ => L.fixed_check _ fixed)] at moved
  refine ⟨u,extensional h F (fun p => ⟨?_,contains p⟩)⟩
  intro hp
  obtain ⟨d,y,hd,o⟩ := (spec ..).mp moved p hp
  obtain ⟨z,_,p',o',hp'⟩ := ht.2.1 d hd
  obtain rfl := fn d y z ⟨p,o,hp⟩ ⟨p',o',contains p' hp'⟩
  exact pair_unique o' o ▸ hp'

end WA0Beeper.Choice.SetForcing.WholeLift
