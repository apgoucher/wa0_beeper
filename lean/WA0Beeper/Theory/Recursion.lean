import WA0Beeper.Theory.Sets

/-!
# Recursion on the internal natural numbers

Separate from P(P(ω)) the ordered pairs belonging to every relation
containing the seed and closed under the given step. The least such
relation is total and single-valued by induction *inside* the model.
At a successor, discard all entries at that index except the prescribed
one. The remaining set is still closed, so minimality excludes any
competing entry in the original relation.
-/

namespace WA0Beeper.Theory.Omega
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds three three_map rename holds_rename)

variable {V : Type} {m : V → V → Prop} {j : V → V}

private def env (i y t w a b c : V) : Fin 7 → V :=
  Fin.cases i (Fin.cases y (Fin.cases t (Fin.cases w (three a b c))))

variable (O : Omega m)

/-- Comprehension for relations on ω. The formula has the two endpoints
in slots 0 and 1, the ordered pair in slot 2, ω in slot 3 and three
additional set parameters. -/
private theorem graph (h : SatisfiesZFWA0 m j) (q : HF.Formula 7) (a b c : V)
    (P : V → V → Prop) (spec : ∀ i y t, Holds m q (env i y t O.omegaSet a b c) ↔ P i y) :
    ∃ g, ∀ i y, Entry m g i y ↔ m i O.omegaSet ∧ m y O.omegaSet ∧ P i y := by
  -- The general graph rule has distinct slots for the domain and range.
  -- Both denote ω here, so skip the second slot.
  let slots : Fin 7 → Fin 8 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3
    (fun i => i.succ.succ.succ.succ.succ))))
  apply Sets.graph h O.omegaSet O.omegaSet (rename slots q) (three a b c) P
  intro i y t
  rw [holds_rename]
  have eq : Sets.env i y t O.omegaSet O.omegaSet (three a b c) ∘ slots =
      env i y t O.omegaSet a b c :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
  rw [eq]
  exact spec i y t

variable (seed : O.Elem) (f : O.Elem → O.Elem)

private def Closed (g : V) :=
  Entry m g O.zero seed.val ∧ ∀ i x : O.Elem, Entry m g i.val x.val →
    Entry m g (O.next i).val (f x).val

/-- Slot order under the four innermost quantifiers is
[k, y, x, i, g, _, _, _, ω, 0, seed, a]. -/
private def least (p : HF.Formula 3) : HF.Formula 7 :=
  let step : HF.Formula 12 := .imp (.mem 3 8) (.imp (.mem 2 8) (.imp (.mem 1 8)
    (.imp (entry 4 3 2) (.imp (VonNeumannArithmetic.successor 3 0)
      (.imp (rename (three 2 1 11) p) (entry 4 0 1))))))
  let closed : HF.Formula 8 := andF (entry 0 5 6) (.all (.all (.all (.all step))))
  .all (.imp closed (entry 0 1 2))

variable (p : HF.Formula 3) (a : V)
  (defn : ∀ x y : O.Elem, Holds m p (three x.val y.val a) ↔ f x = y)

include defn in
private theorem least_spec (h : SatisfiesZFWA0 m j) (i y t : V) :
    Holds m (least p) (env i y t O.omegaSet O.zero seed.val a) ↔
      ∀ g, O.Closed seed f g → Entry m g i y := by
  simp only [least,eval_all,eval_imp,eval_and,eval_entry,eval_mem,eval_succ,holds_rename,three_map]
  apply forall_congr'
  intro g
  apply imp_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro step u x hx
    exact step u.val x.val (f x).val (O.next u).val u.property x.property (f x).property hx
      (O.successor u.val) ((defn x (f x)).mpr rfl)
  · intro step u x z k hu hx hz he hs hp
    have e : O.succ u = k := by
      apply (PureZFCore.sentence_spec _ _ _ _ _).mp (h.core .extensionality) _ trivial _ trivial
      exact fun v _ => (O.successor u v).trans (hs v).symm
    have eq : f ⟨x,hx⟩ = ⟨z,hz⟩ := (defn _ _).mp hp
    have result := step ⟨u,hu⟩ ⟨x,hx⟩ he
    rw [eq] at result
    rw [← e]
    exact result

private def Single (g i : V) := ∃ y, Entry m g i y ∧ ∀ z, Entry m g i z → y = z

private theorem total (h : SatisfiesZFWA0 m j) (g : V)
    (spec : ∀ i y, Entry m g i y ↔ m i O.omegaSet ∧ m y O.omegaSet ∧
      ∀ r, O.Closed seed f r → Entry m r i y) :
    O.Closed seed f g ∧ ∀ i, m i O.omegaSet → Single (m := m) g i := by
  have closed : O.Closed seed f g := by
    refine ⟨(spec _ _).mpr ⟨O.zero_mem,seed.property,fun _ k => k.1⟩,?_⟩
    intro i x hx
    exact (spec _ _).mpr ⟨(O.next i).property,(f x).property,
      fun r k => k.2 i x (((spec _ _).mp hx).2.2 r k)⟩
  -- Remove all pairs at i other than (i,y). When every incoming step
  -- gives y, this smaller graph is closed and hence contains g.
  have single (i y : O.Elem) (he : Entry m g i.val y.val)
      (base : O.z = i → seed = y)
      (step : ∀ u x : O.Elem, Entry m g u.val x.val → O.next u = i → f x = y) :
      Single (m := m) g i.val := by
    let q : HF.Formula 7 := andF (entry 4 0 1) (.imp (.eq 0 5) (.eq 1 6))
    obtain ⟨b,hb⟩ := O.graph h q g i.val y.val
      (fun t z => Entry m g t z ∧ (t = i.val → z = y.val))
      (by intro t z _; simp only [q,eval_and,eval_entry,eval_imp,eval_eq]; rfl)
    have keep : O.Closed seed f b := by
      refine ⟨(hb _ _).mpr ⟨O.zero_mem,seed.property,closed.1,
        fun e => congrArg Subtype.val (base (Subtype.ext e))⟩,?_⟩
      intro u x hx
      have old := ((hb _ _).mp hx).2.2.1
      exact (hb _ _).mpr ⟨(O.next u).property,(f x).property,closed.2 u x old,
        fun e => congrArg Subtype.val (step u x old (Subtype.ext e))⟩
    refine ⟨y.val,he,fun z hz => ?_⟩
    have kept := ((spec _ _).mp hz).2.2 b keep
    exact (((hb _ _).mp kept).2.2.2 rfl).symm
  let φ : HF.Formula 2 := ex (andF (entry 2 1 0) (.all (.imp (entry 3 2 0) (.eq 1 0))))
  refine ⟨closed,O.induct φ (fun _ => g) (Single (m := m) g) ?_ ?_ ?_⟩
  · intro i
    simp only [φ,eval_ex,eval_and,eval_entry,eval_all,eval_imp,eval_eq]
    rfl
  · exact single O.z seed closed.1 (fun _ => rfl) (fun u _ _ hu => False.elim (O.next_ne_zero u hu))
  · rintro i hi ⟨y,hy,unique⟩
    let u : O.Elem := ⟨i,hi⟩
    let x : O.Elem := ⟨y,((spec _ _).mp hy).2.1⟩
    apply single (O.next u) (f x) (closed.2 u x hy) (fun e => False.elim (O.next_ne_zero u e.symm))
    intro v z hz hv
    have vu := O.next_injective hv
    rw [vu] at hz
    exact congrArg f (Subtype.ext (unique z.val hz).symm)

/-- A set-coded solution to recursion on the entire internal ω. A single
additional set parameter suffices to define the step relation. -/
theorem recursion (h : SatisfiesZFWA0 m j) (seed : O.Elem) (f : O.Elem → O.Elem)
    (p : HF.Formula 3) (a : V)
    (defn : ∀ x y : O.Elem, Holds m p (three x.val y.val a) ↔ f x = y) :
    ∃ (g : V) (s : O.Elem → O.Elem), Functional m g ∧
      (∀ k, Entry m g k.val (s k).val) ∧ s O.z = seed ∧ ∀ i, s (O.next i) = f (s i) := by
  obtain ⟨g,hg⟩ := O.graph h (least p) O.zero seed.val a
    (fun i y => ∀ r, O.Closed seed f r → Entry m r i y)
    (O.least_spec seed f p a defn h)
  obtain ⟨closed,unique⟩ := O.total seed f h g hg
  have funG : Functional m g := by
    intro i x y hx hy
    obtain ⟨_,_,same⟩ := unique i ((hg _ _).mp hx).1
    exact (same x hx).symm.trans (same y hy)
  have value (i : O.Elem) : ∃ x : O.Elem, Entry m g i.val x.val := by
    obtain ⟨x,hx,_⟩ := unique i.val i.property
    exact ⟨⟨x,((hg _ _).mp hx).2.1⟩,hx⟩
  let s (i : O.Elem) := (value i).choose
  have he (i : O.Elem) : Entry m g i.val (s i).val := (value i).choose_spec
  exact ⟨g,s,funG,he,Subtype.ext (funG _ _ _ (he O.z) closed.1),
    fun i => Subtype.ext (funG _ _ _ (he (O.next i)) (closed.2 i (s i) (he i)))⟩

end WA0Beeper.Theory.Omega
