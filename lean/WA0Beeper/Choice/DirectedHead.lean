import WA0Beeper.Choice.Mixing

/-!
# A common head for a directed family

Selection, activity and quotient comparison have witnesses in the head
filter. A condition below finitely many such witnesses records their
conjunction. For any two selected conditions, require a response
recording activity of the first and a common selected strengthening.
Genericity makes these responses dense below a single condition for
all requests, even requests made by a different generic containing it.
-/

namespace WA0Beeper.Choice.SetForcing.Projection
open LaverWA0 HereditaryModel VonNeumannArithmetic
open SetArithmetic (Holds)
open Certificate (belowF)

variable {V : Type} {m : V → V → Prop} {j : V → V} {P Q : Order m}

namespace Head

private def Hit (G : P.Generic) (D : V → Prop) := ∃ p, G.holds p ∧ D p

private def Witness (P : Order m) (D : V → Prop) (p : V) :=
  ∃ u, P.Valid u ∧ P.Below p u ∧ D u

private theorem mono (P : Order m) (D : V → Prop) : Descends P (Witness P D) := by
  rintro p q _ le ⟨u,hu,pu,d⟩
  exact ⟨u,hu,P.lower hu le pu,d⟩

private theorem hit (G : P.Generic) (D : V → Prop) : Hit G (Witness P D) ↔ Hit G D := by
  constructor
  · rintro ⟨p,hp,u,hu,le,d⟩
    exact ⟨u,G.upward hp hu le,d⟩
  · rintro ⟨p,hp,d⟩
    exact ⟨p,hp,p,G.valid hp,P.self (G.valid hp),d⟩

private theorem both (G : P.Generic) {D E : V → Prop} (d : Descends P D) (e : Descends P E) :
    Hit G (fun p => D p ∧ E p) ↔ Hit G D ∧ Hit G E := by
  constructor
  · rintro ⟨p,hp,a,b⟩
    exact ⟨⟨p,hp,a⟩,p,hp,b⟩
  · rintro ⟨⟨p,hp,a⟩,q,hq,b⟩
    obtain ⟨t,ht,tp,tq⟩ := G.directed hp hq
    exact ⟨t,ht,d (G.valid hp) tp a,e (G.valid hq) tq b⟩

private theorem both_mono {D E : V → Prop} (d : Descends P D) (e : Descends P E) :
    Descends P (fun p => D p ∧ E p) :=
  fun hp le b => ⟨d hp le b.1,e hp le b.2⟩

private def Tag (m : V → V → Prop) (X f q u : V) :=
  ∃ i w, m i X ∧ Ordered m i u w ∧ Entry m f w q

private theorem tag (G : P.Generic) (X f q : V) :
    Hit G (Witness P (Tag m X f q)) ↔ Selected G X f q := by
  rw [hit]
  constructor
  · rintro ⟨u,hu,i,w,hi,o,e⟩
    exact ⟨i,u,w,hi,hu,o,e⟩
  · rintro ⟨i,u,w,hi,hu,o,e⟩
    exact ⟨u,hu,i,w,hi,o,e⟩

private def Request (P : Order m) (X f q r p : V) :=
  Witness P (Tag m X f q) p ∧ Witness P (Tag m X f r) p

private theorem request_mono (P : Order m) (X f q r : V) :
    Descends P (Request P X f q r) := both_mono (mono P _) (mono P _)

private theorem request (G : P.Generic) (X f q r : V) :
    Hit G (Request P X f q r) ↔ Selected G X f q ∧ Selected G X f r :=
  (both G (mono P _) (mono P _)).trans (and_congr (tag G X f q) (tag G X f r))

private def Live (π : Projection P Q) (q u : V) := Q.Valid q ∧ Entry m π.graph q u

private def Lower (Q : Order m) (t q u : V) :=
  ∀ v, Q.Below v t → Q.Below v u → Q.Below v q

private def Answer (π : Projection P Q) (X f q r p : V) :=
  Witness P (Live π q) p ∧ ∃ t, Witness P (Tag m X f t) p ∧
    Witness P (Lower Q t q) p ∧ Witness P (Lower Q t r) p

private theorem answer_mono (π : Projection P Q) (X f q r : V) :
    Descends P (Answer π X f q r) := by
  rintro p s hp sp ⟨v,t,a,b,c⟩
  exact ⟨mono P _ hp sp v,t,mono P _ hp sp a,mono P _ hp sp b,mono P _ hp sp c⟩

private theorem answer (π : Projection P Q) (G : P.Generic) (X f q r : V) :
    Hit G (Answer π X f q r) ↔ π.ActiveCond G q ∧
      ∃ t, Selected G X f t ∧ π.Extends G t q ∧ π.Extends G t r := by
  have live : Hit G (Witness P (Live π q)) ↔ π.ActiveCond G q := by
    rw [hit]
    constructor
    · rintro ⟨u,hu,hq,e⟩
      exact ⟨hq,(π.image hq u).mp e ▸ hu⟩
    · exact fun hq => ⟨_,hq.2,hq.1,(π.image hq.1 _).mpr rfl⟩
  let E (t p : V) := Witness P (Tag m X f t) p ∧
    Witness P (Lower Q t q) p ∧ Witness P (Lower Q t r) p
  have desc (t) : Descends P (E t) := both_mono (mono P _) (both_mono (mono P _) (mono P _))
  have down : Descends P (fun p => ∃ t, E t p) :=
    fun hp le ⟨t,ht⟩ => ⟨t,desc t hp le ht⟩
  have swap : Hit G (fun p => ∃ t, E t p) ↔ ∃ t, Hit G (E t) :=
    ⟨fun ⟨p,hp,t,e⟩ => ⟨t,p,hp,e⟩,fun ⟨t,p,hp,e⟩ => ⟨p,hp,t,e⟩⟩
  apply (both G (mono P (Live π q)) down).trans
  apply and_congr live
  apply swap.trans
  apply exists_congr
  intro t
  apply (both G (mono P _) (both_mono (mono P _) (mono P _))).trans
  apply and_congr (tag G X f t)
  exact (both G (mono P _) (mono P _)).trans (and_congr (hit G _) (hit G _))

section Syntax
variable {n : Nat}

private def witnessF (c l p : Fin n) (d : HF.Formula (n+1)) : HF.Formula n :=
  ex (andF (.mem 0 c.succ) (andF (belowF p.succ 0 c.succ l.succ) d))

private def tagF (c l X f q p : Fin n) : HF.Formula n :=
  witnessF c l p (ex (ex (andF (.mem 1 X.succ.succ.succ)
    (andF (ordered 1 2 0) (entry f.succ.succ.succ 0 q.succ.succ.succ)))))

private def lowerF (c l B R t q p : Fin n) : HF.Formula n :=
  witnessF c l p (.all (.imp (belowF 0 t.succ.succ B.succ.succ R.succ.succ)
    (.imp (belowF 0 1 B.succ.succ R.succ.succ) (belowF 0 q.succ.succ B.succ.succ R.succ.succ))))

private def requestF (c l X f q r p : Fin n) : HF.Formula n :=
  andF (tagF c l X f q p) (tagF c l X f r p)

private def answerF (c l B R g X f q r p : Fin n) : HF.Formula n :=
  andF (witnessF c l p (andF (.mem q.succ B.succ) (entry g.succ q.succ 0)))
    (ex (andF (tagF c.succ l.succ X.succ f.succ 0 p.succ)
      (andF (lowerF c.succ l.succ B.succ R.succ 0 q.succ p.succ)
        (lowerF c.succ l.succ B.succ R.succ 0 r.succ p.succ))))

private def possibleF (c l B R g X f q r p : Fin n) : HF.Formula n :=
  ex (andF (belowF 0 p.succ c.succ l.succ) (answerF
    c.succ l.succ B.succ R.succ g.succ X.succ f.succ q.succ r.succ 0))

end Syntax

private def args (π : Projection P Q) (X f : V) : Fin 7 → V :=
  Fin.cases X (Fin.cases f (Atomic.five P.carrier P.relation Q.carrier Q.relation π.graph))

private def Possible (π : Projection P Q) (X f q r p : V) :=
  ∃ s, P.Below s p ∧ Answer π X f q r s

private def Ready (π : Projection P Q) (X f p : V) :=
  ∀ q r t, P.Below t p → Request P X f q r t → Possible π X f q r t

/-- A single dense test on all pairs of requests. The second alternative
records a specific pair for which no response is possible. -/
private theorem test (π : Projection P Q) (h : SatisfiesZFWA0 m j) (X f : V) (G : P.Generic) :
    ∃ p, G.holds p ∧ (Ready π X f p ∨
      ∃ q r, Request P X f q r p ∧ ¬Possible π X f q r p) := by
  -- Slots in the first branch are [t,r,q,p,X,f,c,l,B,R,g].
  let φ : HF.Formula 8 := orF
    (.all (.all (.all (.imp (belowF 0 3 6 7) (.imp (requestF 6 7 4 5 2 1 0)
      (possibleF 6 7 8 9 10 4 5 2 1 0))))))
    (ex (ex (andF (requestF 5 6 3 4 1 0 2) (.imp (possibleF 5 6 7 8 9 3 4 1 0 2) .bot))))
  apply G.meet_formula h φ (args π X f)
  · intro p
    simp only [φ,eval_or,eval_ex,eval_all,eval_imp,eval_and,eval_mem,eval_entry,eval_ordered,
      belowF,requestF,possibleF,answerF,tagF,witnessF,lowerF]
    rfl
  · intro p hp
    by_cases ready : Ready π X f p
    · exact ⟨p,P.self hp,.inl ready⟩
    obtain ⟨q,r,t,tp,a,b⟩ : ∃ q r t, P.Below t p ∧
        Request P X f q r t ∧ ¬Possible π X f q r t := by simpa [Ready] using ready
    exact ⟨t,tp,.inr ⟨q,r,a,b⟩⟩

private theorem decide (π : Projection P Q) (h : SatisfiesZFWA0 m j)
    (X f q r : V) (H : P.Generic) :
    ∃ p, H.holds p ∧ (Answer π X f q r p ∨ ¬Possible π X f q r p) := by
  -- Slots [p,r,q,X,f,c,l,B,R,g].
  let φ : HF.Formula 10 := orF (answerF 5 6 7 8 9 3 4 2 1 0)
    (.imp (possibleF 5 6 7 8 9 3 4 2 1 0) .bot)
  apply H.meet_formula h φ (n := 9) (Fin.cases r (Fin.cases q (args π X f)))
  · intro p
    simp only [φ,eval_or,eval_ex,eval_all,eval_imp,eval_and,eval_mem,eval_entry,eval_ordered,
      belowF,possibleF,answerF,tagF,witnessF,lowerF]
    rfl
  · intro p hp
    by_cases yes : Possible π X f q r p
    · obtain ⟨s,sp,ans⟩ := yes
      exact ⟨s,sp,.inl ans⟩
    · exact ⟨p,P.self hp,.inr yes⟩

end Head

open Head

/-- Directedness and activity persist on a whole neighbourhood of the
generic. The indexing set and graph are unchanged. -/
theorem directedHead (π : Projection P Q) (h : SatisfiesZFWA0 m j)
    (X f : V) (G : P.Generic)
    (active : ∀ q, Selected G X f q → π.ActiveCond G q)
    (directed : ∀ q r, Selected G X f q → Selected G X f r →
      ∃ t, Selected G X f t ∧ π.Extends G t q ∧ π.Extends G t r) :
    ∃ u, G.holds u ∧ ∀ H : P.Generic, H.holds u →
      (∀ q, Selected H X f q → π.ActiveCond H q) ∧
      (∀ q r, Selected H X f q → Selected H X f r →
        ∃ t, Selected H X f t ∧ π.Extends H t q ∧ π.Extends H t r) := by
  obtain ⟨u,hu,result⟩ := test π h X f G
  have ready : Ready π X f u := by
    apply result.resolve_right
    rintro ⟨q,r,req,no⟩
    obtain ⟨hq,hr⟩ := (request G X f q r).mp ⟨u,hu,req⟩
    obtain ⟨p,hp,ans⟩ := (answer π G X f q r).mpr ⟨active q hq,directed q r hq hr⟩
    obtain ⟨s,_,su,sp⟩ := G.directed hu hp
    exact no ⟨s,su,answer_mono π X f q r (G.valid hp) sp ans⟩
  refine ⟨u,hu,fun H hit => ?_⟩
  have respond (q r) (hq : Selected H X f q) (hr : Selected H X f r) :
      Hit H (Answer π X f q r) := by
    obtain ⟨p,hp,req⟩ := (request H X f q r).mpr ⟨hq,hr⟩
    obtain ⟨v,hv,ans|no⟩ := Head.decide π h X f q r H
    · exact ⟨v,hv,ans⟩
    obtain ⟨b,hb,bp,bu⟩ := H.directed hp hit
    obtain ⟨t,_,tb,tv⟩ := H.directed hb hv
    obtain ⟨s,st,ans⟩ := ready q r t (P.lower (H.valid hit) tb bu)
      (request_mono P X f q r (H.valid hp) (P.lower (H.valid hp) tb bp) req)
    exact (no ⟨s,P.lower (H.valid hv) st tv,ans⟩).elim
  exact ⟨fun q hq => ((answer π H X f q q).mp (respond q q hq hq)).1,
    fun q r hq hr => ((answer π H X f q r).mp (respond q r hq hr)).2⟩

end WA0Beeper.Choice.SetForcing.Projection
