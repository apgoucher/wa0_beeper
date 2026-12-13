import WA0Beeper.Choice.Dependent
import WA0Beeper.Choice.EnumeratedChoice

/-!
# Dependent paths through enumerated sets

In a model of ZF, a rule on legal histories in an enumerated set admits
a solution of any prescribed ordinal length. At each stage we take the
legal value of least index. Separate out the pairs that arise by taking
one such step from an arbitrary deterministic approximation. A first
disagreement would contradict the uniqueness of this step. A first
missing index would have all the preceding values and could be filled.

Both first-counterexample arguments use Foundation on sets in the model.
The enumeration may have gaps, repetitions and values outside X.
-/

namespace WA0Beeper.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic WA0Beeper.Theory
open SetArithmetic (Holds two three)

variable {V : Type} {m : V → V → Prop}

/-- At each index the previous values are a legal input to the rule. -/
def Legal (m : V → V → Prop) (r X t k : V) :=
  ∀ d, m d k → ∃ s y, Seq m s d X ∧
    (∀ a, m a d → ∀ z, Entry m s a z → Entry m t a z) ∧
    Entry m t d y ∧ Entry m r s y

namespace Paths

private def Prefix (m : V → V → Prop) (s t d : V) :=
  ∀ a, m a d → ∀ z, Entry m s a z → Entry m t a z

private def Available (m : V → V → Prop) (X r f s l : V) :=
  ∃ y, m y X ∧ Entry m r s y ∧ Entry m f l y

private def Pick (m : V → V → Prop) (X r i f s y : V) :=
  m y X ∧ Entry m r s y ∧
    ∃ l, m l i ∧ Entry m f l y ∧ ∀ b, m b l → ¬Available m X r f s b

private def Path (m : V → V → Prop) (X r i f s d : V) :=
  Seq m s d X ∧ ∀ a, m a d → ∃ u y, Seq m u a X ∧ Prefix m u s a ∧
    Entry m s a y ∧ Pick m X r i f u y

private def availableF {n} (X r f s l : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 X.succ) (andF (entry r.succ s.succ 0) (entry f.succ l.succ 0)))

private def pickF {n} (X r i f s y : Fin n) : HF.Formula n :=
  andF (.mem y X) (andF (entry r s y) (ex (andF (.mem 0 i.succ)
    (andF (entry f.succ 0 y.succ) (.all (.imp (.mem 0 1)
      (.imp (availableF X.succ.succ r.succ.succ f.succ.succ s.succ.succ 0) .bot)))))))

private def prefixF {n} (s t d : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 d.succ) (.all (.imp (entry s.succ.succ 1 0) (entry t.succ.succ 1 0))))

private def pathF {n} (X r i f s d : Fin n) : HF.Formula n :=
  andF (seqFormula s d X) (.all (.imp (.mem 0 d.succ) (ex (ex
    (andF (seqFormula 1 2 X.succ.succ.succ) (andF (prefixF 1 s.succ.succ.succ 2)
      (andF (entry s.succ.succ.succ 2 0) (pickF X.succ.succ.succ r.succ.succ.succ
        i.succ.succ.succ f.succ.succ.succ 1 0))))))))

private theorem available_spec {n} (X r f s l : Fin n) (ρ : Fin n → V) :
    Holds m (availableF X r f s l) ρ ↔ Available m (ρ X) (ρ r) (ρ f) (ρ s) (ρ l) := by
  simp only [availableF,eval_ex,eval_and,eval_mem,eval_entry,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem pick_spec {n} (X r i f s y : Fin n) (ρ : Fin n → V) :
    Holds m (pickF X r i f s y) ρ ↔ Pick m (ρ X) (ρ r) (ρ i) (ρ f) (ρ s) (ρ y) := by
  simp only [pickF,eval_ex,eval_and,eval_mem,eval_entry,eval_all,eval_imp,available_spec,
    Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem prefix_spec {n} (s t d : Fin n) (ρ : Fin n → V) :
    Holds m (prefixF s t d) ρ ↔ Prefix m (ρ s) (ρ t) (ρ d) := by
  simp only [prefixF,eval_all,eval_imp,eval_mem,eval_entry,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem path_spec {n} (X r i f s d : Fin n) (ρ : Fin n → V) :
    Holds m (pathF X r i f s d) ρ ↔ Path m (ρ X) (ρ r) (ρ i) (ρ f) (ρ s) (ρ d) := by
  simp only [pathF,eval_ex,eval_and,eval_mem,eval_entry,eval_all,eval_imp,eval_seq,prefix_spec,
    pick_spec,Fin.cases_succ,Fin.cases_zero]
  rfl

variable (Z : ModelsZF m) {X r i f s t k d a : V}
include Z

private theorem pick_exists (oi : IsOrdinal m i)
    (covers : ∀ x, m x X → ∃ l, m l i ∧ Entry m f l x)
    (ne : ∃ y, m y X ∧ Entry m r s y) : ∃ y, Pick m X r i f s y := by
  obtain ⟨y,hx,hy⟩ := ne
  obtain ⟨l,hl,e⟩ := covers y hx
  obtain ⟨b,hb⟩ := Z.sep (availableF 1 2 3 4 0) (Fin.cases X (three r f s)) i
  have spec (z) : m z b ↔ m z i ∧ Available m X r f s z :=
    (hb z).trans (and_congr Iff.rfl (available_spec _ _ _ _ _ _))
  obtain ⟨v,_,hv,minimal⟩ := Z.core .foundation b trivial
    ⟨l,trivial,(spec l).mpr ⟨hl,y,hx,hy,e⟩⟩
  obtain ⟨vi,w,wx,wr,wf⟩ := (spec v).mp hv
  exact ⟨w,wx,wr,v,vi,wf,fun u uv au =>
    minimal u trivial ((spec _).mpr ⟨oi.1 _ vi _ uv,au⟩) uv⟩

private theorem pick_unique (oi : IsOrdinal m i) (hf : Functional m f) {y z}
    (p : Pick m X r i f s y) (q : Pick m X r i f s z) : y = z := by
  obtain ⟨yx,yr,u,ui,uy,first⟩ := p
  obtain ⟨zx,zr,v,vi,vz,least⟩ := q
  rcases Extension.Selection.compare Z.toBasicSets oi ui vi with lt|rfl|gt
  · exact (least _ lt ⟨y,yx,yr,uy⟩).elim
  · exact hf _ _ _ uy vz
  · exact (first _ gt ⟨z,zx,zr,vz⟩).elim

private theorem ordered_unique {x y p q} (l : Ordered m x y p) (r : Ordered m x y q) :
    p = q := by
  have eq {a b u v} (hu : Doubleton m a b u) (hv : Doubleton m a b v) : u = v :=
    Z.core .extensionality u trivial v trivial fun z _ => (hu z).trans (hv z).symm
  obtain ⟨a,b,ha,hb,hp⟩ := l
  obtain ⟨c,d,hc,hd,hq⟩ := r
  obtain rfl := eq ha hc
  obtain rfl := eq hb hd
  exact eq hp hq

private theorem same_graph (hs : Seq m s d X) (ht : Seq m t d X)
    (same : ∀ a, m a d → ∀ y z, Entry m s a y → Entry m t a z → y = z) : s = t := by
  have sub {s t} (u : Seq m s d X) (v : Seq m t d X)
      (eq : ∀ a, m a d → ∀ y z, Entry m s a y → Entry m t a z → y = z) (p) (hp : m p s) :
      m p t := by
    obtain ⟨a,y,ha,_,o⟩ := u.2.2 p hp
    obtain ⟨z,_,q,oq,hq⟩ := v.2.1 _ ha
    obtain rfl := eq a ha y z ⟨p,o,hp⟩ ⟨q,oq,hq⟩
    exact ordered_unique Z oq o ▸ hq
  exact Z.core .extensionality _ trivial _ trivial fun p _ =>
    ⟨sub hs ht same p,sub ht hs (fun a h y z f g => (same a h z y g f).symm) p⟩

/-- Two deterministic histories of the same length must agree. -/
private theorem unique (oi : IsOrdinal m i) (hf : Functional m f)
    (od : IsOrdinal m d) (hs : Path m X r i f s d) (ht : Path m X r i f t d) :
    s = t := by
  let p : HF.Formula 3 := ex (ex (andF (entry 3 2 1)
    (andF (entry 4 2 0) (.imp (.eq 1 0) .bot))))
  obtain ⟨b,hb⟩ := Z.sep p (two s t) d
  have spec (x) : m x b ↔ m x d ∧ ∃ y z, Entry m s x y ∧ Entry m t x z ∧ y ≠ z := by
    apply (hb x).trans
    simp only [p,eval_ex,eval_and,eval_entry,eval_imp,eval_eq]
    rfl
  apply same_graph Z hs.1 ht.1
  intro a ha y z sy tz
  by_contra bad
  obtain ⟨u,_,hu,first⟩ := Z.core .foundation b trivial
    ⟨a,trivial,(spec _).mpr ⟨ha,y,z,sy,tz,bad⟩⟩
  obtain ⟨ud,v,w,ev,ew,ne⟩ := (spec _).mp hu
  obtain ⟨p₁,v',sp,sub,ev',l⟩ := hs.2 _ ud
  obtain ⟨p₂,w',sq,sub',ew',r'⟩ := ht.2 _ ud
  have eq : p₁ = p₂ := same_graph Z sp sq fun b bu x y ex ey =>
    Classical.byContradiction fun n => first b trivial
      ((spec _).mpr ⟨od.1 _ ud _ bu,x,y,sub b bu x ex,sub' b bu y ey,n⟩) bu
  subst p₂
  exact ne ((hs.1.1 _ _ _ ev ev').trans
    ((pick_unique Z oi hf l r').trans (ht.1.1 _ _ _ ew' ew)))

omit Z in
private theorem prefix_entry {q a u} (seq : Seq m q a X) (sub : Prefix m q s a)
    (single : Functional m s) (ha : m u a) {y} (e : Entry m s u y) : Entry m q u y := by
  obtain ⟨v,_,ev⟩ := seq.2.1 _ ha
  exact single _ _ _ (sub _ ha _ ev) e ▸ ev

omit Z in
private theorem truncate (od : IsOrdinal m d) (hs : Path m X r i f s d)
    (ad : m a d) (ht : Seq m t a X) (sub : Prefix m t s a) : Path m X r i f t a := by
  refine ⟨ht,fun b ba => ?_⟩
  obtain ⟨q,y,hq,inc,e,k⟩ := hs.2 b (od.1 _ ad _ ba)
  exact ⟨q,y,hq,fun u ub z h => prefix_entry ht sub hs.1.1 (od.2 _ ad _ ba _ ub) (inc u ub z h),
    prefix_entry ht sub hs.1.1 ba e,k⟩

/-- Two power sets of k ∪ X contain all the ordered pairs needed for
the solution, without requiring any choice of successors. -/
private theorem bound (k X : V) :
    ∃ c, ∀ d y, m d k → m y X → ∃ p, m p c ∧ Ordered m d y p := by
  have pair (x y) : ∃ p, Doubleton m x y p := by
    obtain ⟨p,_,hp⟩ := Z.core .pairing x trivial y trivial
    exact ⟨p,fun z => hp z trivial⟩
  obtain ⟨a,ha⟩ := pair k X
  obtain ⟨u,_,hu⟩ := Z.core .union a trivial
  obtain ⟨b,_,hb⟩ := Z.core .powerSet u trivial
  obtain ⟨c,_,hc⟩ := Z.core .powerSet b trivial
  refine ⟨c,fun d y hd hy => ?_⟩
  have du := (hu d trivial).mpr ⟨k,trivial,(ha k).mpr (.inl rfl),hd⟩
  have yu := (hu y trivial).mpr ⟨X,trivial,(ha X).mpr (.inr rfl),hy⟩
  obtain ⟨s,hs⟩ := pair d d
  obtain ⟨t,ht⟩ := pair d y
  obtain ⟨p,hp⟩ := pair s t
  refine ⟨p,(hc p trivial).mpr ?_,s,t,hs,ht,hp⟩
  intro v _ hv
  apply (hb v trivial).mpr
  intro w _ hw
  rcases (hp v).mp hv with rfl|rfl
  · rcases (hs w).mp hw with rfl|rfl <;> exact du
  · rcases (ht w).mp hw with rfl|rfl
    · exact du
    · exact yu

private structure UnionGraph (m : V → V → Prop) (X r i f k t : V) : Prop where
  clean : ∀ p, m p t → ∃ d y, m d k ∧ m y X ∧ Ordered m d y p
  atIndex : ∀ d y, Entry m t d y ↔ m d k ∧ ∃ s, Path m X r i f s d ∧ Pick m X r i f s y

private theorem build (X r i f k : V) : ∃ t, UnionGraph m X r i f k t := by
  obtain ⟨c,hc⟩ := bound Z k X
  -- In the body the slots are [s,y,d,p,k,X,r,i,f].
  let q : HF.Formula 6 := ex (ex (ex (andF (ordered 2 1 3)
    (andF (.mem 2 4) (andF (pathF 5 6 7 8 0 2) (pickF 5 6 7 8 0 1))))))
  obtain ⟨t,ht⟩ := Z.sep q (Atomic.five k X r i f) c
  have spec (p) : m p t ↔ m p c ∧ ∃ d y s, Ordered m d y p ∧ m d k ∧
      Path m X r i f s d ∧ Pick m X r i f s y := by
    apply (ht p).trans
    simp only [q,eval_ex,eval_and,eval_mem,eval_ordered,path_spec,pick_spec]
    rfl
  refine ⟨t,fun p hp => ?_,fun d y => ?_⟩
  · obtain ⟨_,d,y,_,ord,dk,_,pick⟩ := (spec _).mp hp
    exact ⟨d,y,dk,pick.1,ord⟩
  · constructor
    · rintro ⟨p,op,hp⟩
      obtain ⟨_,d',y',s,o,dk,path,pick⟩ := (spec _).mp hp
      obtain ⟨rfl,rfl⟩ := Omega.ordered_injective op o
      exact ⟨dk,s,path,pick⟩
    · rintro ⟨dk,s,path,pick⟩
      obtain ⟨p,hp,o⟩ := hc d y dk pick.1
      exact ⟨p,o,(spec p).mpr ⟨hp,d,y,s,o,dk,path,pick⟩⟩

private theorem functional (oi : IsOrdinal m i) (hf : Functional m f)
    (ok : IsOrdinal m k) (g : UnionGraph m X r i f k t) : Functional m t := by
  intro d y z ey ez
  obtain ⟨dk,s,hs,py⟩ := (g.atIndex ..).mp ey
  obtain ⟨_,u,hu,pz⟩ := (g.atIndex ..).mp ez
  obtain rfl := unique Z oi hf (ok.descend dk) hs hu
  exact pick_unique Z oi hf py pz

omit Z in
private theorem contained (ok : IsOrdinal m k) (g : UnionGraph m X r i f k t)
    (dk : m d k) (hs : Path m X r i f s d) : Prefix m s t d := by
  intro a ad z ez
  obtain ⟨q,y,hq,sub,ey,pick⟩ := hs.2 a ad
  obtain rfl := hs.1.1 _ _ _ ez ey
  exact (g.atIndex ..).mpr ⟨ok.1 _ dk _ ad,q,truncate (ok.descend dk) hs ad hq sub,pick⟩

/-- If every earlier value is present, the restriction is a legal
history. This is the only kind of history on which totality is used. -/
private theorem history (ok : IsOrdinal m k) (g : UnionGraph m X r i f k t)
    (single : Functional m t) (dk : m d k)
    (total : ∀ a, m a d → ∃ y, Entry m t a y) :
    ∃ s, Path m X r i f s d ∧ Legal m r X s d := by
  let q : HF.Formula 2 := ex (ex (andF (.mem 1 3) (ordered 1 0 2)))
  obtain ⟨s,hs⟩ := Z.sep q (fun _ => d) t
  have spec (p) : m p s ↔ m p t ∧ ∃ a y, m a d ∧ Ordered m a y p := by
    apply (hs p).trans
    simp only [q,eval_ex,eval_and,eval_mem,eval_ordered]
    rfl
  have keep (a) (ad : m a d) (y) : Entry m t a y → Entry m s a y :=
    fun ⟨p,o,hp⟩ => ⟨p,o,(spec p).mpr ⟨hp,a,y,ad,o⟩⟩
  have back (a y) : Entry m s a y → Entry m t a y :=
    fun ⟨p,o,hp⟩ => ⟨p,o,((spec p).mp hp).1⟩
  have seq : Seq m s d X := by
    refine ⟨fun _ _ _ e v => single _ _ _ (back _ _ e) (back _ _ v),?_,?_⟩
    · intro a ad
      obtain ⟨y,ey⟩ := total a ad
      obtain ⟨_,_,_,pick⟩ := (g.atIndex ..).mp ey
      exact ⟨y,pick.1,keep _ ad _ ey⟩
    · intro p hp
      obtain ⟨pt,a,y,ad,ord⟩ := (spec p).mp hp
      obtain ⟨_,_,_,pick⟩ := (g.atIndex a y).mp ⟨p,ord,pt⟩
      exact ⟨a,y,ad,pick.1,ord⟩
  have path : Path m X r i f s d := by
    refine ⟨seq,fun a ad => ?_⟩
    obtain ⟨y,ey⟩ := total a ad
    obtain ⟨ak,u,hu,pick⟩ := (g.atIndex ..).mp ey
    exact ⟨u,y,hu.1,fun b ba z e => keep _ (ok.2 _ dk _ ad _ ba) _
      (contained ok g ak hu b ba z e),keep _ ad _ ey,pick⟩
  refine ⟨s,path,fun a ad => ?_⟩
  obtain ⟨u,y,hq,inc,e,pick⟩ := path.2 _ ad
  exact ⟨u,y,hq,inc,e,pick.2.1⟩

private theorem total (ok : IsOrdinal m k) (oi : IsOrdinal m i) (hf : Functional m f)
    (covers : ∀ x, m x X → ∃ l, m l i ∧ Entry m f l x)
    (next : ∀ d, m d k → ∀ s, Seq m s d X → Legal m r X s d → ∃ y, m y X ∧ Entry m r s y)
    (g : UnionGraph m X r i f k t) : ∀ d, m d k → ∃ y, Entry m t d y := by
  let p : HF.Formula 2 := .imp (ex (entry 2 1 0)) .bot
  obtain ⟨b,hb⟩ := Z.sep p (fun _ => t) k
  have spec (a) : m a b ↔ m a k ∧ ¬∃ y, Entry m t a y := by
    apply (hb a).trans
    simp only [p,eval_imp,eval_ex,eval_entry]
    rfl
  intro d dk
  by_contra fail
  obtain ⟨a,_,ha,least⟩ := Z.core .foundation b trivial ⟨d,trivial,(spec d).mpr ⟨dk,fail⟩⟩
  obtain ⟨ak,missing⟩ := (spec a).mp ha
  have earlier (u) (ua : m u a) : ∃ y, Entry m t u y := Classical.byContradiction fun no =>
    least u trivial ((spec u).mpr ⟨ok.1 _ ak _ ua,no⟩) ua
  obtain ⟨s,path,legal⟩ := history Z ok g (functional Z oi hf ok g) ak earlier
  obtain ⟨y,pick⟩ := pick_exists Z oi covers (next a ak s path.1 legal)
  exact missing ⟨y,(g.atIndex ..).mpr ⟨ak,s,path,pick⟩⟩

end Paths

open Paths

theorem longPath_of_legal {k} (Z : ModelsZF m) (ok : IsOrdinal m k)
    (X r i f : V) (oi : IsOrdinal m i) (hf : Functional m f)
    (covers : ∀ x, m x X → ∃ d, m d i ∧ Entry m f d x)
    (next : ∀ d, m d k → ∀ s, Seq m s d X → Legal m r X s d → ∃ y, m y X ∧ Entry m r s y) :
    ∃ t, Seq m t k X ∧ Legal m r X t k := by
  obtain ⟨t,g⟩ := build Z X r i f k
  have all := total Z ok oi hf covers next g
  refine ⟨t,⟨Paths.functional Z oi hf ok g,?_,g.clean⟩,?_⟩
  · intro a ha
    obtain ⟨y,e⟩ := all a ha
    obtain ⟨_,_,_,pick⟩ := (g.atIndex ..).mp e
    exact ⟨y,pick.1,e⟩
  · intro a ha
    obtain ⟨y,e⟩ := all a ha
    obtain ⟨_,s,path,pick⟩ := (g.atIndex ..).mp e
    exact ⟨s,y,path.1,contained ok g ha path,e,pick.2.1⟩

theorem longPath {k} (Z : ModelsZF m) (ok : IsOrdinal m k)
    (X r i f : V) (oi : IsOrdinal m i) (hf : Functional m f)
    (covers : ∀ x, m x X → ∃ d, m d i ∧ Entry m f d x)
    (next : ∀ d, m d k → ∀ s, Seq m s d X → ∃ y, m y X ∧ Entry m r s y) :
    ∃ t, Seq m t k X ∧ Legal m r X t k :=
  longPath_of_legal Z ok X r i f oi hf covers (fun d hd s hs _ => next d hd s hs)

end WA0Beeper.Choice.SetForcing
