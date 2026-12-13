import WA0Beeper.Choice.Mixing
import WA0Beeper.Choice.Reading

/-!
# Closure of the quotient from mixing

A name for a descending sequence need not be a ground sequence. Record
instead the value q forced at i by a condition p, using (i,p) as the
index of a ground graph. Require p to force functionality as well. A
generic through p then shows that the record is single-valued even at
conditions outside the actual generic. In the actual generic the selected
values are exactly the range of the sequence, hence directed.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic Extension CheckName Theory
open SetArithmetic (Holds three)
open Atomic (five)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} {π : Projection P Q} {U : V}

private def readF : HF.Formula 3 := andF (functional 0) (entry 0 1 2)

private def Reads (h : SatisfiesZFWA0 m j) (P : Order m) (a i q p : V) :=
  atomic.Forces P readF (three a (check h i) (check h q)) p

private theorem read_spec (h : SatisfiesZFWA0 m j) (G : P.Generic) (a i q : V) :
    (∃ p, G.holds p ∧ Reads h P a i q p) ↔ Functional (mem h G) (val h G a) ∧
      Entry (mem h G) (val h G a) (val h G (check h i)) (val h G (check h q)) := by
  apply ((laws h P).truth G h readF (three a (check h i) (check h q))).symm.trans
  simp only [readF,eval_and,eval_functional,eval_entry]
  rfl

/-- The translation to the forcing language is used only for the
single fixed assertion that a particular row belongs to a function. -/
private theorem records (h : SatisfiesZFWA0 m j) (P Q : Order m) (X a : V) :
    ∃ f, (∀ w q, Entry m f w q → ∃ i p,
      m i X ∧ P.Valid p ∧ Q.Valid q ∧ Ordered m i p w ∧ Reads h P a i q p) ∧
      ∀ i p q, m i X → P.Valid p → Q.Valid q → Reads h P a i q p →
        ∃ w, Ordered m i p w ∧ Entry m f w q := by
  obtain ⟨c,ip⟩ := Theory.Sets.pairBound h X P.carrier
  obtain ⟨b,wq⟩ := Theory.Sets.pairBound h c Q.carrier
  let ξ := five X Q.carrier a P.carrier P.relation
  -- [check(q),check(i),q,w,p,i,z,X,Q.carrier,a,P.carrier,P.relation]
  let forced : HF.Formula 12 := andF (formula h 5 1) <| andF (formula h 2 0)
    (atomic.translate readF 4 10 11 (three 9 1 0))
  let row : HF.Formula 10 := andF (.mem 3 5) <| andF (.mem 2 8) <| andF (.mem 0 6) <|
    andF (ordered 3 2 1) <| andF (ordered 1 0 4) (ex (ex forced))
  let φ : HF.Formula 6 := ex (ex (ex (ex row)))
  obtain ⟨f,hf⟩ := h.separation φ ξ b
  have spec (z) : m z f ↔ m z b ∧ ∃ i p w q, m i X ∧ P.Valid p ∧ Q.Valid q ∧
      Ordered m i p w ∧ Ordered m w q z ∧ Reads h P a i q p := by
    apply (hf z).trans
    apply and_congr Iff.rfl
    simp only [φ,row,forced,eval_ex,eval_and,eval_mem,eval_ordered,formula_spec]
    apply exists_congr
    intro i
    apply exists_congr
    intro p
    apply exists_congr
    intro w
    apply exists_congr
    intro q
    iterate 5 apply and_congr Iff.rfl
    let env (v u : V) : Fin 12 → V :=
      Fin.cases v (Fin.cases u (Fin.cases q (Fin.cases w (Fin.cases p (Fin.cases i (Fin.cases z ξ))))))
    change (∃ u v, u = check h i ∧ v = check h q ∧ Holds m
      (atomic.translate readF 4 10 11 (three 9 1 0)) (env v u)) ↔ _
    simp only [exists_and_left,exists_eq_left]
    rw [Atomic.translate_spec (P := P) _ _ _ _ _ _ _ rfl rfl]
    have e : env (check h q) (check h i) ∘ three (9 : Fin 12) 1 0 = three a (check h i) (check h q) :=
      funext (Fin.cases rfl fun l => Fin.cases rfl (fun _ => rfl) l)
    rw [e]
    rfl
  refine ⟨f,?_,?_⟩
  · rintro w q ⟨z,o,hz⟩
    obtain ⟨_,i,p,w',q',hi,hp,hq,ow,oz,read⟩ := (spec z).mp hz
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o oz
    exact ⟨i,p,hi,hp,hq,ow,read⟩
  · intro i p q hi hp hq read
    obtain ⟨w,ow,hw⟩ := ip i p hi hp
    obtain ⟨z,oz,hz⟩ := wq w q hw hq
    exact ⟨w,ow,z,oz,(spec z).mpr ⟨hz,i,p,w,q,hi,hp,hq,ow,oz,read⟩⟩

variable [Countable V]

private theorem selected_range (h : SatisfiesZFWA0 m j) (G : P.Generic)
    (Q : Order m) (X : V) (s : Obj h G) (fn : Functional (mem h G) s) :
    ∃ f, Functional m f ∧ ∀ q, Selected G X f q ↔ Q.Valid q ∧
      ∃ i, m i X ∧ Entry (mem h G) s (val h G (check h i)) (val h G (check h q)) := by
  obtain ⟨a,rfl⟩ := rep h G s
  obtain ⟨f,decode,encode⟩ := records h P Q X a
  refine ⟨f,?_,?_⟩
  · intro w q r eq er
    obtain ⟨i,p,_,hp,_,o,rq⟩ := decode w q eq
    obtain ⟨i',p',_,_,_,o',rr⟩ := decode w r er
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    obtain ⟨A,ha⟩ := P.generic_below hp
    obtain ⟨fa,aq⟩ := (read_spec h A a i q).mp ⟨p,ha,rq⟩
    have ar := ((read_spec h A a i r).mp ⟨p,ha,rr⟩).2
    exact ((atomic_equations h P).checkMap h A).inj trivial trivial (fa _ _ _ aq ar)
  · intro q
    constructor
    · rintro ⟨i,p,w,hi,gp,o,e⟩
      obtain ⟨i',p',_,_,hq,o',rq⟩ := decode w q e
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
      exact ⟨hq,i,hi,((read_spec h G a i q).mp ⟨p,gp,rq⟩).2⟩
    · rintro ⟨hq,i,hi,e⟩
      obtain ⟨p,gp,rq⟩ := (read_spec h G a i q).mpr ⟨fn,e⟩
      obtain ⟨w,o,ew⟩ := encode i p q hi (G.valid gp) hq rq
      exact ⟨i,p,w,hi,gp,o,ew⟩

/-- The quotient is closed for sequences as long as k in the
P-extension, provided the ground family mixing property holds on U. -/
theorem Mixes.closed (mix : π.Mixes U) (h : SatisfiesZFWA0 m j)
    (G : P.Generic) (k : V) (hk : m k U) (ok : IsOrdinal m k)
    (tr : TransitiveSet m U) : π.Closed h G k := by
  intro A R carrier order d hd s seq descending
  let C := (atomic_equations h P).checkMap h G
  obtain ⟨X,hx,ord,rfl⟩ : ∃ X, m X U ∧ IsOrdinal m X ∧ d = C.send X := by
    rcases hd with lt|eq
    · obtain ⟨X,xk,e⟩ := (C.members (x := k) trivial d).mp lt
      exact ⟨X,tr k hk X xk,ok.descend xk,e.symm⟩
    · exact ⟨k,hk,ok,eq⟩
  obtain ⟨f,func,read⟩ := selected_range h G Q X s seq.1
  have active (q) (sel : Selected G X f q) : π.ActiveCond G q := by
    obtain ⟨_,i,hi,e⟩ := (read q).mp sel
    obtain ⟨y,hy,ey⟩ := seq.2.1 (C.send i) (C.forward trivial hi)
    obtain rfl := seq.1 _ _ _ e ey
    obtain ⟨r,hr,eq⟩ := (carrier _).mp hy
    exact (C.inj (x := q) (y := r) trivial trivial eq).symm ▸ hr
  have directed (q r) (sq : Selected G X f q) (sr : Selected G X f r) :
      ∃ t, Selected G X f t ∧ π.Extends G t q ∧ π.Extends G t r := by
    obtain ⟨_,i,hi,iq⟩ := (read q).mp sq
    obtain ⟨_,l,hl,lr⟩ := (read r).mp sr
    rcases IsOrdinal.compare h (ord.descend hi) (ord.descend hl) with lt|rfl|gt
    · exact ⟨r,sr,(order r q (active r sr) (active q sq)).mp
        (descending _ _ _ _ (C.forward trivial lt) (C.forward trivial hl) iq lr),π.extends_refl G r⟩
    · obtain rfl := C.inj (x := q) (y := r) trivial trivial (seq.1 _ _ _ iq lr)
      exact ⟨q,sq,π.extends_refl G q,π.extends_refl G q⟩
    · exact ⟨q,sq,π.extends_refl G q,(order q r (active q sq) (active r sr)).mp
        (descending _ _ _ _ (C.forward trivial gt) (C.forward trivial hi) lr iq)⟩
  obtain ⟨q,hq,bound⟩ := mix X hx f func G active directed
  refine ⟨C.send q,(carrier _).mpr ⟨q,hq,rfl⟩,?_⟩
  intro i y hi e
  obtain ⟨l,hl,rfl⟩ := (C.members (x := X) trivial i).mp hi
  obtain ⟨z,hz,ez⟩ := seq.2.1 (C.send l) (C.forward trivial hl)
  obtain rfl := seq.1 _ _ _ e ez
  obtain ⟨r,hr,rfl⟩ := (carrier y).mp hz
  exact (order q r hq hr).mpr (bound r ((read r).mpr ⟨hr.1,l,hl,e⟩))

end WA0Beeper.Choice.SetForcing.Projection
