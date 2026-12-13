import WA0Beeper.Choice.LongPaths

/-!
# Reflecting a path from a later extension

Only histories of length strictly below k have to be old. The completed
path can be new. To reflect its existence we use elementarity, after
regarding a path through the pointwise image as a path in the image set.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds three)

variable {A B : Type} {m : A → A → Prop} {q : B → B → Prop}

theorem widenSeq {X Y s d : B} (sub : ∀ y, q y Y → q y X)
    (seq : Seq q s d Y) : Seq q s d X := by
  refine ⟨seq.1,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,e⟩ := seq.2.1 i hi
    exact ⟨y,sub y hy,e⟩
  · intro p hp
    obtain ⟨i,y,hi,hy,e⟩ := seq.2.2 p hp
    exact ⟨i,y,hi,sub y hy,e⟩

/-- The order of the quantifiers matters. The target model and its
enumeration may depend on the particular set X and rule r. -/
theorem reflectPath (Z : ModelsZF q) (e : A → B)
    (elem : ∀ {n} (φ : HF.Formula n) (ξ : Fin n → A),
      Holds m φ ξ ↔ Holds q φ (e ∘ ξ))
    {k X r : A} {Y i f : B}
    (ord : IsOrdinal m k)
    (fixed : ∀ a, q a (e k) → ∃ d, m d k ∧ e d = a)
    (image : ∀ z, q z Y ↔ ∃ y, m y X ∧ z = e y)
    (oi : IsOrdinal q i) (func : Functional q f)
    (cover : ∀ z, q z Y → ∃ d, q d i ∧ Entry q f d z)
    (short : ∀ d, m d k → ∀ s, Seq q s (e d) Y → ∃ u, e u = s)
    (next : ∀ d, m d k → ∀ s, Seq m s d X → ∃ y, m y X ∧ Entry m r s y) :
    ∃ t, Seq m t k X ∧ Legal m r X t k := by
  have member (x y : A) : m x y ↔ q (e x) (e y) :=
    elem (n := 2) (.mem 0 1) (SetArithmetic.two x y)
  have sub (z) (hz : q z Y) : q z (e X) := by
    obtain ⟨y,hy,rfl⟩ := (image z).mp hz
    exact (member ..).mp hy
  have ok : IsOrdinal q (e k) :=
    (eval_ordinal q 0 (e ∘ (fun _ : Fin 1 => k))).mp
      ((elem _ _).mp ((eval_ordinal m _ _).mpr ord))
  have step (a) (ha : q a (e k)) (s) (seq : Seq q s a Y) :
      ∃ y, q y Y ∧ Entry q (e r) s y := by
    obtain ⟨d,hd,rfl⟩ := fixed _ ha
    obtain ⟨u,rfl⟩ := short d hd s seq
    have old : Seq m u d X := (eval_seq m 0 1 2 (three u d X)).mp
      ((elem _ _).mpr ((eval_seq q _ _ _ _).mpr (widenSeq sub seq)))
    obtain ⟨y,hy,ev⟩ := next d hd u old
    exact ⟨e y,(image _).mpr ⟨y,hy,rfl⟩,(eval_entry q 0 1 2 (e ∘ three r u y)).mp
      ((elem _ _).mp ((eval_entry m _ _ _ _).mpr ev))⟩
  obtain ⟨t,ht,path⟩ := longPath Z ok Y (e r) i f oi func cover step
  apply (solution_spec m r X k).mp
  apply (elem ..).mpr
  have eq : e ∘ three r X k = three (e r) (e X) (e k) :=
    funext (Fin.cases rfl fun l => Fin.cases rfl (fun _ => rfl) l)
  rw [eq]
  refine (solution_spec q _ _ _).mpr ⟨t,widenSeq sub ht,?_⟩
  intro d hd
  obtain ⟨s,y,hs,rest⟩ := path d hd
  exact ⟨s,y,widenSeq sub hs,rest⟩

end WA0Beeper.Choice.SetForcing
