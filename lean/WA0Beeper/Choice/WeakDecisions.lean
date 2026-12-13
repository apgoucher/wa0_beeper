import WA0Beeper.Choice.DependentLift
import WA0Beeper.Choice.Simultaneous

/-!
# Decisions from an enumeration in the projected extension

For each index, first read the value of the partial enumeration in
the earlier forcing. If the index lists a candidate name, decide its
membership in the later forcing. Requiring either a decision or a
certified gap makes every row meet the actual generic.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P Q : Order m}
  (π : Projection P Q) (h : SatisfiesZFWA0 m j) (F : Q.Generic)

namespace Projection

private def gap : HF.Formula 3 := .imp (ex (andF (.mem 0 3) (entry 1 2 0))) .bot
private def hit : HF.Formula 3 := entry 0 1 2
private def yes : HF.Formula 2 := .mem 0 1

private def Decision (Q : Order m) (r x y : V) :=
  atomic.Forces Q yes (two x y) r ∨ atomic.Forces Q (.imp yes .bot) (two x y) r

private def Row (P Q : Order m) (X y b i r : V) : Prop :=
  ∃ u, P.Valid u ∧ Q.Below r u ∧
    (atomic.Forces P gap (three b (check h i) (check h X)) u ∨
      ∃ x, m x X ∧ atomic.Forces P hit (three b (check h i) (check h x)) u ∧ Decision Q r x y)

private theorem force3 {n} (P : Order m) (φ : HF.Formula 3) (u c d x y z : Fin n)
    (η : Fin n → V) (hc : η c = P.carrier) (hd : η d = P.relation) :
    Holds m (atomic.translate φ u c d (three x y z)) η ↔
      atomic.Forces P φ (three (η x) (η y) (η z)) (η u) := by
  rw [atomic.translate_spec P _ _ _ _ _ _ hc hd]
  have e : η ∘ three x y z = three (η x) (η y) (η z) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)
  rw [e]

private theorem force2 {n} (P : Order m) (φ : HF.Formula 2) (u c d x y : Fin n)
    (η : Fin n → V) (hc : η c = P.carrier) (hd : η d = P.relation) :
    Holds m (atomic.translate φ u c d (two x y)) η ↔
      atomic.Forces P φ (two (η x) (η y)) (η u) := by
  rw [atomic.translate_spec P _ _ _ _ _ _ hc hd]
  have e : η ∘ two x y = two (η x) (η y) := funext (Fin.cases rfl fun _ => rfl)
  rw [e]

private theorem row_def (P Q : Order m) (X y b : V) :
    ∃ (φ : HF.Formula 10) (ξ : Fin 8 → V), ∀ i r,
      Holds m φ (Fin.cases i (Fin.cases r ξ)) ↔ Row h P Q X y b i r := by
  let ξ : Fin 8 → V := Fin.cases X (Fin.cases y (Fin.cases b
    (Atomic.five (check h X) P.carrier P.relation Q.carrier Q.relation)))
  -- Inside the second branch the slots are
  -- [check(x),x,check(i),u,i,r,X,y,b,check(X),P.carrier,P.relation,Q.carrier,Q.relation].
  let ans : HF.Formula 14 := orF (atomic.translate yes 5 12 13 (two 1 7))
    (atomic.translate (.imp yes .bot) 5 12 13 (two 1 7))
  let branch : HF.Formula 12 := ex (ex (andF (.mem 1 6) (andF (formula h 1 0)
    (andF (atomic.translate hit 3 10 11 (three 8 2 0)) ans))))
  let φ : HF.Formula 10 := ex (ex (andF (formula h 2 0) (andF (.mem 1 8)
    (andF (Certificate.belowF 3 1 10 11)
      (orF (atomic.translate gap 1 8 9 (three 6 0 7)) branch)))))
  refine ⟨φ,ξ,fun i r => ?_⟩
  unfold Row φ
  rw [eval_ex]
  apply exists_congr
  intro u
  rw [eval_ex]
  have second (v) : Holds m branch (Fin.cases v (Fin.cases u (Fin.cases i (Fin.cases r ξ)))) ↔
      ∃ x, m x X ∧ atomic.Forces P hit (three b v (check h x)) u ∧ Decision Q r x y := by
    unfold branch
    rw [eval_ex]
    apply exists_congr
    intro x
    rw [eval_ex]
    have e (w : V) := show Holds m (andF (.mem 1 6) (andF (formula h 1 0)
        (andF (atomic.translate hit 3 10 11 (three 8 2 0)) ans)))
        (Fin.cases w (Fin.cases x (Fin.cases v (Fin.cases u (Fin.cases i (Fin.cases r ξ)))))) ↔
        m x X ∧ w = check h x ∧ atomic.Forces P hit (three b v w) u ∧ Decision Q r x y from by
      unfold ans
      rw [eval_and,eval_mem,eval_and,formula_spec,eval_and,force3 P _ _ _ _ _ _ _ _ rfl rfl,
        eval_or,force2 Q _ _ _ _ _ _ _ rfl rfl,force2 Q _ _ _ _ _ _ _ rfl rfl]
      rfl
    simp only [e]
    exact ⟨fun ⟨_,hx,eq,t⟩ => ⟨hx,eq ▸ t⟩,fun ⟨hx,t⟩ => ⟨_,hx,rfl,t⟩⟩
  simp only [eval_and,formula_spec,eval_mem,Certificate.belowF,eval_entry,eval_or,second]
  have first (v) : Holds m (atomic.translate gap 1 8 9 (three 6 0 7))
      (Fin.cases v (Fin.cases u (Fin.cases i (Fin.cases r ξ)))) ↔
      atomic.Forces P gap (three b v (check h X)) u := force3 P _ _ _ _ _ _ _ _ rfl rfl
  simp only [first]
  exact ⟨fun ⟨_,eq,vu,ru,ans⟩ => ⟨vu,ru,eq ▸ ans⟩,fun ⟨vu,ru,a⟩ => ⟨_,rfl,vu,ru,a⟩⟩

private theorem truth_hit (A : P.Generic) (b i x : V) :
    Entry (mem h A) (val h A b) (checkedSet h A i) (checkedSet h A x) ↔
      ∃ u, A.holds u ∧ atomic.Forces P hit (three b (check h i) (check h x)) u := by
  rw [← (laws h P).truth A h]
  unfold hit
  rw [eval_entry]
  rfl

private theorem truth_gap (A : P.Generic) (b i X : V) :
    (¬∃ v, mem h A v (checkedSet h A X) ∧ Entry (mem h A) (val h A b) (checkedSet h A i) v) ↔
      ∃ u, A.holds u ∧ atomic.Forces P gap (three b (check h i) (check h X)) u := by
  rw [← (laws h P).truth A h]
  simp only [gap,eval_imp,eval_ex,eval_and,eval_mem,eval_entry]
  rfl

include π

private theorem row_mono (X y b i q t : V) (vq : Q.Valid q) (tq : Q.Below t q)
    (ans : Row h P Q X y b i q) : Row h P Q X y b i t := by
  obtain ⟨u,vu,qu,a⟩ := ans
  refine ⟨u,vu,Q.lower (π.tag vu vq).1 tq qu,a.imp_right ?_⟩
  rintro ⟨x,hx,e,d⟩
  exact ⟨x,hx,e,d.imp ((laws h Q).descend yes _ vq tq)
    ((laws h Q).descend (.imp yes .bot) _ vq tq)⟩

private theorem row_meets (X y b i : V) : ∃ r, F.holds r ∧ Row h P Q X y b i r := by
  let A := π.project h F
  have up {u} (hu : A.holds u) := (π.project_iff h F (A.valid hu)).mp hu
  by_cases a : ∃ v, mem h A v (checkedSet h A X) ∧ Entry (mem h A) (val h A b) (checkedSet h A i) v
  · obtain ⟨v,hv,e⟩ := a
    obtain ⟨x,hx,rfl⟩ := ((atomic_equations h P).members h A X v).mp hv
    obtain ⟨u,hu,forced⟩ := (truth_hit h A b i x).mp e
    obtain ⟨q,hq,d⟩ := (laws h Q).decide h F yes (two x y)
    obtain ⟨r,hr,ru,rq⟩ := F.directed (up hu) hq
    exact ⟨r,hr,u,A.valid hu,ru,.inr ⟨x,hx,forced,d.imp ((laws h Q).descend yes _ (F.valid hq) rq)
      ((laws h Q).descend (.imp yes .bot) _ (F.valid hq) rq)⟩⟩
  · obtain ⟨u,hu,forced⟩ := (truth_gap h A b i X).mp a
    exact ⟨u,up hu,u,A.valid hu,Q.self (F.valid (up hu)),.inl forced⟩

/-- A single later condition works for all names listed in the earlier
extension. Each name gets its own witness in the projected generic. -/
theorem weak_decisions [Countable V] (X k y : V) (ok : Theory.IsOrdinal m k)
    (dc : DC (mem h (π.project h F)) (checkedSet h (π.project h F) k))
    (closed : π.Closed h (π.project h F) k)
    (f : Obj h (π.project h F)) (hf : Functional (mem h (π.project h F)) f)
    (cover : ∀ x, m x X → ∃ d, mem h (π.project h F) d (checkedSet h (π.project h F) k) ∧
      Entry (mem h (π.project h F)) f d (checkedSet h (π.project h F) x)) :
    ∃ p, F.holds p ∧ ∀ x, m x X → ∃ d, (π.project h F).holds d ∧
      (RankNames.Positive Q p y x d ∨ RankNames.Negative Q p y x d) := by
  let A := π.project h F
  obtain ⟨b,rfl⟩ := rep h A f
  obtain ⟨φ,ξ,spec⟩ := row_def h P Q X y b
  obtain ⟨p,hp,all⟩ := π.simultaneous h F k ok dc closed φ ξ (Row h P Q X y b) spec
    (π.row_mono h X y b) (fun i _ => π.row_meets h F X y b i)
  refine ⟨p,hp,fun x hx => ?_⟩
  obtain ⟨a,ha,e⟩ := cover x hx
  obtain ⟨i,hi,rfl⟩ := ((atomic_equations h P).members h A k a).mp ha
  obtain ⟨r,hr,⟨d,hd,ext⟩,u,vu,ru,ans⟩ := all i hi
  have hu := (π.project_iff h F vu).mpr (F.upward hr (π.tag vu (F.valid hr)).1 ru)
  let C := (atomic_equations h P).checkMap h A
  rcases ans with no|⟨z,_,hit',dec⟩
  · exact ((truth_gap h A b i X).mpr ⟨u,hu,no⟩ ⟨C.send x,C.forward trivial hx,e⟩).elim
  have eq : x = z := C.inj trivial trivial
    (hf _ _ _ e ((truth_hit h A b i z).mpr ⟨u,hu,hit'⟩))
  subst z
  exact ⟨d,hd,dec.imp (fun pos t tp td => (laws h Q).mem_mono x y (F.valid hr) (ext t tp td) pos)
    (fun neg t tp td => neg t (ext t tp td))⟩

end Projection

namespace RankNames

theorem weak [Countable V] {G : Ground m j} {ρ : V} (P : Index G ρ → Order m)
    (δ s : Index G ρ) (π : Projection (P s) (P δ)) (F : (P δ).Generic)
    (lists : ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory), β < s.val →
      ∃ k f, m k s.val.val ∧ Functional (Extension.mem G.theory (π.project G.theory F)) f ∧
        ∀ x, m x β.level → ∃ d, Extension.mem G.theory (π.project G.theory F) d
          (checkedSet G.theory (π.project G.theory F) k) ∧
          Entry (Extension.mem G.theory (π.project G.theory F)) f d (checkedSet G.theory (π.project G.theory F) x))
    (dc : ∀ k, m k s.val.val → DC (Extension.mem G.theory (π.project G.theory F))
      (checkedSet G.theory (π.project G.theory F) k))
    (closed : ∀ k, m k s.val.val → π.Closed G.theory (π.project G.theory F) k)
    (β : Ordinal G.theory (Cumulative.ofModel G.theory)) (lt : β < s.val) (y : V) :
    ∃ p, F.holds p ∧ ∀ x, m x β.level → ∃ d, (π.project G.theory F).holds d ∧
      (Positive (P δ) p y x d ∨ Negative (P δ) p y x d) := by
  obtain ⟨k,f,hk,hf,cover⟩ := lists β lt
  exact π.weak_decisions G.theory F β.level k y (s.property.2.ord.descend hk)
    (dc k hk) (closed k hk) f hf cover

end RankNames
end WA0Beeper.Choice.SetForcing
