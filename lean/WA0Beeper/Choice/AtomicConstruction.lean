import WA0Beeper.Choice.AtomicForcing

/-!
# Constructing the atomic forcing formulas

A set of triples (p,x,y) is a certificate if each triple is justified
by the two ordinary inclusion conditions, with the required equalities
of children witnessed by triples in that same set. Say that p forces
x = y if some certificate contains (p,x,y).

The local equation is immediate in one direction. For the converse,
put the proposed triple into the set of all certified triples over one
transitive set containing x, y and the forcing conditions. Every child
needed to justify a triple remains in that transitive set. This avoids
having to select a certificate for each of the children.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 HereditaryModel VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds three two)

variable {V : Type} {m : V → V → Prop} {j : V → V}

namespace Certificate

def Triple (m : V → V → Prop) (g p x y : V) :=
  ∃ v, Ordered m x y v ∧ Entry m g p v

private def Claims (P : Order m) (R : V → V → V → Prop) (p x y : V) :=
  ∀ q, P.Below q p → ∃ s, P.Below s q ∧ ∃ u, P.Active s u y ∧ R s x u

private def Side (P : Order m) (R : V → V → V → Prop) (p x y : V) :=
  ∀ q, P.Below q p → ∀ t, P.Active q t x → Claims P R q t y

private def Both (P : Order m) (R : V → V → V → Prop) (p x y : V) :=
  Side P R p x y ∧ Side P R p y x

private def Good (P : Order m) (g : V) :=
  ∀ p x y, Triple m g p x y → Both P (Triple m g) p x y

private def Certified (P : Order m) (p x y : V) :=
  ∃ g, Good P g ∧ Triple m g p x y

section Syntax
variable {n : ℕ}

def belowF (q p c d : Fin n) : HF.Formula n :=
  andF (.mem q c) (entry d q p)

def activeF (p x y c d : Fin n) : HF.Formula n :=
  ex (andF (entry y.succ x.succ 0) (orF (empty 0)
    (ex (andF (doubleton 0 0 1) (andF (.mem 0 c.succ.succ)
      (belowF p.succ.succ 0 c.succ.succ d.succ.succ))))))

def tripleF (g p x y : Fin n) : HF.Formula n :=
  ex (andF (ordered x.succ y.succ 0) (entry g.succ p.succ 0))

-- Under the quantifiers, slots 0,1,2 are the child u and the two
-- successive extensions s and q. The formula at the end compares x and u.
private def claimsF (p y c d : Fin n) (same : HF.Formula (n+3)) : HF.Formula n :=
  .all (.imp (belowF 0 p.succ c.succ d.succ)
    (ex (andF (belowF 0 1 c.succ.succ d.succ.succ)
      (ex (andF (activeF 1 0 y.succ.succ.succ c.succ.succ.succ d.succ.succ.succ) same)))))

private def sideF (g p x y c d : Fin n) : HF.Formula n :=
  .all (.imp (belowF 0 p.succ c.succ d.succ)
    (.all (.imp (activeF 1 0 x.succ.succ c.succ.succ d.succ.succ)
      (claimsF 1 y.succ.succ c.succ.succ d.succ.succ
        (tripleF g.succ.succ.succ.succ.succ 1 3 0)))))

private def goodF (g c d : Fin n) : HF.Formula n :=
  let side := sideF g.succ.succ.succ 2
  .all (.all (.all (.imp (tripleF g.succ.succ.succ 2 1 0)
    (andF (side 1 0 c.succ.succ.succ d.succ.succ.succ)
          (side 0 1 c.succ.succ.succ d.succ.succ.succ)))))

private def equalF (p x y c d : Fin n) : HF.Formula n :=
  ex (andF (goodF 0 c.succ d.succ) (tripleF 0 p.succ x.succ y.succ))

private def memberF (p x y c d : Fin n) : HF.Formula n :=
  claimsF p y c d (equalF 1 x.succ.succ.succ 0 c.succ.succ.succ d.succ.succ.succ)

theorem triple_spec (g p x y : Fin n) (ρ : Fin n → V) :
    Holds m (tripleF g p x y) ρ ↔ Triple m (ρ g) (ρ p) (ρ x) (ρ y) := by
  simp only [tripleF,eval_ex,eval_and,eval_ordered,eval_entry,Fin.cases_zero,Fin.cases_succ]
  rfl

variable (P : Order m)

private theorem claims_spec (p y c d : Fin n) (same : HF.Formula (n+3))
    (ρ : Fin n → V) (hc : ρ c = P.carrier) (hd : ρ d = P.relation)
    (R : V → V → V → Prop) (x : V)
    (h : ∀ q s u, Holds m same (Fin.cases u (Fin.cases s (Fin.cases q ρ))) ↔ R s x u) :
    Holds m (claimsF p y c d same) ρ ↔ Claims P R (ρ p) x (ρ y) := by
  simp only [claimsF,belowF,activeF,eval_all,eval_imp,eval_and,eval_or,eval_ex,eval_empty,eval_doubleton,
    eval_mem,eval_entry,Fin.cases_zero,Fin.cases_succ,hc,hd,h]
  rfl

private theorem side_spec (g p x y c d : Fin n) (ρ : Fin n → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (sideF g p x y c d) ρ ↔ Side P (Triple m (ρ g)) (ρ p) (ρ x) (ρ y) := by
  simp only [sideF,belowF,activeF,eval_all,eval_imp,eval_and,eval_or,eval_ex,eval_empty,eval_doubleton,
    eval_mem,eval_entry,Fin.cases_zero,Fin.cases_succ,hc,hd]
  apply forall_congr'
  intro q
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro t
  apply imp_congr Iff.rfl
  apply claims_spec P _ _ _ _ _ _ (by exact hc) (by exact hd)
  intro r s u
  exact triple_spec _ _ _ _ _

private theorem good_spec (g c d : Fin n) (ρ : Fin n → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (goodF g c d) ρ ↔ Good P (ρ g) := by
  simp only [goodF,eval_all,eval_imp,eval_and,triple_spec,Fin.cases_zero,Fin.cases_succ]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr Iff.rfl
  apply and_congr
  · apply side_spec P <;> assumption
  · apply side_spec P <;> assumption

private theorem equal_spec (p x y c d : Fin n) (ρ : Fin n → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (equalF p x y c d) ρ ↔ Certified P (ρ p) (ρ x) (ρ y) := by
  rw [equalF,eval_ex]
  apply exists_congr
  intro g
  rw [eval_and,triple_spec]
  apply and_congr _ Iff.rfl
  apply good_spec P <;> assumption

private theorem member_spec (p x y c d : Fin n) (ρ : Fin n → V)
    (hc : ρ c = P.carrier) (hd : ρ d = P.relation) :
    Holds m (memberF p x y c d) ρ ↔ Claims P (Certified P) (ρ p) (ρ x) (ρ y) := by
  apply claims_spec P _ _ _ _ _ _ (by exact hc) (by exact hd)
  intro q s u
  apply equal_spec P <;> assumption

end Syntax

def Transitive (m : V → V → Prop) (c : V) :=
  ∀ a, m a c → ∀ b, m b a → m b c

theorem hull (h : SatisfiesZFWA0 m j) (p x y : V) :
    ∃ c, Transitive m c ∧ m p c ∧ m x c ∧ m y c := by
  obtain ⟨a,ha⟩ := Omega.doubleton h x y
  obtain ⟨b,hb⟩ := Omega.doubleton h p a
  obtain ⟨c,hc,down⟩ := MembershipInduction.transitive_superset h b
  have ac := down b hc a ((hb a).mpr (Or.inr rfl))
  exact ⟨c,down,down b hc p ((hb p).mpr (Or.inl rfl)),
    down a ac x ((ha x).mpr (Or.inl rfl)),down a ac y ((ha y).mpr (Or.inr rfl))⟩

theorem child {P : Order m} {c p x y : V} (tr : Transitive m c)
    (inside : m y c) (h : P.Active p x y) : m x c := by
  obtain ⟨_,⟨z,⟨s,_,hs,_,hz⟩,hzy⟩,_⟩ := h
  exact tr s (tr z (tr y inside z hzy) s ((hz s).mpr (.inl rfl))) x ((hs x).mpr (.inl rfl))

theorem doublePower (h : SatisfiesZFWA0 m j) (c : V) (tr : Transitive m c) :
    ∃ b, Transitive m b ∧ (∀ x, m x c → m x b) ∧
      ∀ x y, m x c → m y c → ∃ v, Ordered m x y v ∧ m v b := by
  obtain ⟨a,ha⟩ := Theory.Sets.power h c
  obtain ⟨b,hb⟩ := Theory.Sets.power h a
  have ca (x) (hx : m x c) := (ha x).mpr (tr x hx)
  have ab (x) (hx : m x a) := (hb x).mpr (fun y hy => ca y ((ha x).mp hx y hy))
  refine ⟨b,fun x hx y hy => ab y ((hb x).mp hx y hy),fun x hx => ab x (ca x hx),?_⟩
  intro x y hx hy
  obtain ⟨s,hs⟩ := Omega.doubleton h x x
  obtain ⟨r,hr⟩ := Omega.doubleton h x y
  obtain ⟨v,hv⟩ := Omega.doubleton h s r
  refine ⟨v,⟨s,r,hs,hr,hv⟩,(hb v).mpr ?_⟩
  intro t ht
  apply (ha t).mpr
  intro z hz
  rcases (hv _).mp ht with rfl | rfl
  · exact (((hs _).mp hz).elim id id).symm ▸ hx
  · exact ((hr _).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

variable (P : Order m)

/-- Form a set of triples by Separation from the fourth power set of c.
The proposed root (p,x,y) is explicitly allowed in addition to every
triple whose equality already has a certificate. -/
private theorem gather (h : SatisfiesZFWA0 m j) (c : V) (tr : Transitive m c) (p x y : V) :
    ∃ g, ∀ q u v, Triple m g q u v ↔ m q c ∧ m u c ∧ m v c ∧
      (Certified P q u v ∨ (q = p ∧ u = x ∧ v = y)) := by
  obtain ⟨a,ta,ca,pair⟩ := doublePower h c tr
  obtain ⟨b,_,_,outer⟩ := doublePower h a ta
  -- Slots after the three existential binders are [v,u,q,t,c,C,D,p,x,y].
  let allowed : HF.Formula 10 :=
    orF (equalF 2 1 0 5 6) (andF (.eq 2 7) (andF (.eq 1 8) (.eq 0 9)))
  let enc : HF.Formula 10 := ex (andF (ordered 2 1 0) (ordered 3 0 4))
  let φ : HF.Formula 7 := ex (ex (ex (andF (.mem 2 4) (andF (.mem 1 4)
    (andF (.mem 0 4) (andF allowed enc))))))
  let ρ : Fin 6 → V := Fin.cases c (Atomic.five P.carrier P.relation p x y)
  obtain ⟨g,hg⟩ := h.separation φ ρ b
  have member (t : V) : m t g ↔ m t b ∧ ∃ q u v, m q c ∧ m u c ∧ m v c ∧
      (Certified P q u v ∨ (q = p ∧ u = x ∧ v = y)) ∧
      ∃ w, Ordered m u v w ∧ Ordered m q w t := by
    apply (hg t).trans
    apply and_congr Iff.rfl
    change Holds m φ _ ↔ _
    simp only [φ,allowed,enc,eval_ex,eval_and,eval_or,eval_mem,eval_eq,eval_ordered]
    apply exists_congr
    intro q
    apply exists_congr
    intro u
    apply exists_congr
    intro v
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    apply or_congr _ Iff.rfl
    apply equal_spec P <;> rfl
  refine ⟨g,fun q u v => ?_⟩
  constructor
  · rintro ⟨w,hw,t,ht,hm⟩
    obtain ⟨_,q',u',v',hq,hu,hv,hcert,w',hw',ht'⟩ := (member t).mp hm
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective ht ht'
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective hw hw'
    exact ⟨hq,hu,hv,hcert⟩
  · rintro ⟨hq,hu,hv,hcert⟩
    obtain ⟨w,hw,hwa⟩ := pair u v hu hv
    obtain ⟨t,ht,htb⟩ := outer q w (ca q hq) hwa
    exact ⟨w,hw,t,ht,(member t).mpr ⟨htb,q,u,v,hq,hu,hv,hcert,w,hw,ht⟩⟩

private theorem unpack {p x y : V} (h : Certified P p x y) :
    Both P (Certified P) p x y := by
  obtain ⟨g,hg,ht⟩ := h
  have lift {u v} (k : Side P (Triple m g) p u v) : Side P (Certified P) p u v := by
    intro q qp t active r rq
    obtain ⟨s,sr,z,hz,e⟩ := k q qp t active r rq
    exact ⟨s,sr,z,hz,g,hg,e⟩
  exact ⟨lift (hg p x y ht).1,lift (hg p x y ht).2⟩

private theorem certified (h : SatisfiesZFWA0 m j) {p : V} (hp : P.Valid p) (x y : V) :
    Certified P p x y ↔ Both P (Certified P) p x y := by
  refine ⟨unpack P,fun root => ?_⟩
  obtain ⟨c,tr,hc,hx,hy⟩ := hull h P.carrier x y
  obtain ⟨g,hg⟩ := gather P h c tr p x y
  have inside {q} (hq : P.Valid q) := tr P.carrier hc q hq
  refine ⟨g,?_,(hg _ _ _).mpr ⟨inside hp,hx,hy,Or.inr ⟨rfl,rfl,rfl⟩⟩⟩
  intro q u v he
  obtain ⟨_,hu,hv,k⟩ := (hg _ _ _).mp he
  have data : Both P (Certified P) q u v := by
    rcases k with hcert|⟨rfl,rfl,rfl⟩
    · exact unpack P hcert
    · exact root
  have restrict {a b} (ha : m a c) (hb : m b c) (k : Side P (Certified P) q a b) :
      Side P (Triple m g) q a b := by
    intro r rq t active s sr
    obtain ⟨l,ls,w,hw,cert⟩ := k r rq t active s sr
    exact ⟨l,ls,w,hw,(hg _ _ _).mpr
      ⟨inside ls.1,child tr ha active,child tr hb hw,Or.inl cert⟩⟩
  exact ⟨restrict hu hv data.1,restrict hv hu data.2⟩

end Certificate

open Certificate

/-- One fixed pair of pure formulas works for all ground models and all
set-coded preorders, regardless of external well-foundedness. -/
def atomic : Atomic where
  equal := equalF 0 1 2 3 4
  member := memberF 0 1 2 3 4

private theorem atomic_equal (P : Order m) (p x y : V) :
    atomic.Equal P p x y ↔ Certified P p x y :=
  equal_spec P 0 1 2 3 4 (Atomic.five p x y P.carrier P.relation) rfl rfl

private theorem atomic_member (P : Order m) (p x y : V) :
    atomic.Member P p x y ↔ Claims P (Certified P) p x y :=
  member_spec P 0 1 2 3 4 (Atomic.five p x y P.carrier P.relation) rfl rfl

theorem atomic_equations (h : SatisfiesZFWA0 m j) (P : Order m) : atomic.Equations P where
  equal hp x y := by
    rw [atomic_equal,certified P h hp]
    simp only [Atomic.Included,atomic_member]
    rfl
  member hp x y := by
    simp only [atomic_member,atomic_equal]
    rfl

end WA0Beeper.Choice.SetForcing
