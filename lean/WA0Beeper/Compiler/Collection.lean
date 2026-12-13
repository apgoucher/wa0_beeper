import WA0Beeper.Compiler.PathSplit

/-! Collection for a fixed registered relation. The first argument
and the witness can both arrive after the cutoff was issued. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveEntryReserve (idle)
open MoveLiveNest (guardAt IsSmallAt)

local notation "tab" => WA0Beeper.tables
private abbrev fresh {F : Ctx} : Raw (.raw::F) := .fvar .here

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {c u : Raw F}
    {B : BinaryDesc F} {m V : Nat} {s t : Base m V} {E : Evidence m V}
    {σ : Tuple m F} {y : Obj m} {v k : Cell}

private def duo (y a : Obj m) : Tuple m [.raw,.raw] := cons y (cons a (empty m))

private theorem readWitness (B : BinaryDesc F) (u : Raw F) (hu : valueTerm u = true)
    (σ : Tuple m F) (y : Obj m) :
    Conv tab (read (atWitness B u) (empty m) (cons y σ))
      (read B (duo y (raw σ u)) σ) := by
  unfold atWitness
  apply read_subst
  · refine ⟨?_,fun _ => rfl⟩
    intro i j
    cases j with
    | here => rfl
    | there j =>
      cases j with
      | here => exact clearLift _ hu Kind.raw
      | there k => cases k
  · refine Env.ext ?_ (fun _ => rfl)
    intro i j
    cases j with
    | here => rfl
    | there j =>
      cases j with
      | here => exact raw_lift σ y u
      | there k => cases k

/-- Specialize the registered template on the actual proof field.
Every occurrence of the two arguments receives the same substitution. -/
theorem collectProof {q : MoveEntryDecoder.VectorAt m V} {r a : Nat}
    (hu : valueTerm u = true) (keep : Keeps tab E)
    (mark : IsSmallAt V (raw σ u) (raw σ c)) (hit : guardAt V (raw σ c) = some (q 0))
    (strong : MoveLiveNest.Strong tab q r s a) (le : formulaRank B ≤ r)
    (owner : Within (s.coords 0) (raw σ c)) (align : Agrees V σ B a)
    (sentRows : MoveEntryPort.Rows tab [MoveReserve.rebase tab m [a] a] s t (r+1))
    (fixed : rename tab [MoveReserve.rebase tab m [a] a] y = y)
    (value : E s (read (atWitness B u) (empty m) (cons y σ)) v) :
    E t (read (atWitness B u) (empty m) (cons y ((space m F).act [a] σ))) v := by
  let f := [a]
  let g := [MoveReserve.rebase tab m [a] a]
  have first := (MoveLiveNest.small_iff hit).mp mark
  have fg : rename tab g (raw σ u) = raw σ u := by
    apply first.fix
    rw [MoveDecodedReserve.signatureAfter [a] a (q 0) strong.crit]
    exact (MoveLiveNest.guardAt_live (V := V) (c := raw σ c) owner hit).le.trans (by rw [strong.row 0 (Nat.zero_le _)]; exact le_rfl)
  have ff : raw ((space m F).act f σ) u = raw σ u :=
    (raw_move σ f u).trans (first.fix a strong.crit.ge)
  have same : Eq (α := Tuple m [.raw,.raw]) ((env tab m _).act g (duo y (raw σ u)))
      (duo y (raw σ u)) := by
    funext i j
    cases j with
    | here => exact fixed
    | there j =>
      cases j with
      | here => exact fg
      | there k => cases k
  have typed := keep.convert value (readWitness B u hu σ y)
  have sent := keep.move (t := t) (fs := g) typed (by rw [read_rank]; exact fun i hi => sentRows i (by omega))
  rw [read_map,same] at sent
  have used := align _ E t v keep sent
  have cv := readWitness B u hu ((space m F).act f σ) y
  rw [ff] at cv
  exact keep.convert used cv.symm

private def send : Op := .mark (.join (.wrap (.call 1 [0])))

private theorem sendWitness {rest : List Cell}
    (hc : valueTerm c = true)
    (small : IsSmallAt V y (raw σ c)) (owner : Within (s.coords 0) (raw σ c))
    (young : Within (s.coords 0) y)
    (evidence : E s (read (atWitness B u) (empty m) (cons y σ)) v)
    (caller : E s (.kont (read (smallWitness c B u) (empty m) σ)) k) :
    Checked tab (fun _ _ => False) E s send (v::k::rest) := by
  let r := below (fresh (F := F)) (c.weakenFree Kind.raw)
  have eq : read r (empty m) (cons y σ) = .small y (raw σ c) := by
    have h := read_below (cons y σ) fresh (c.weakenFree Kind.raw) rfl (clearLift c hc Kind.raw)
    rw [raw_lift] at h
    exact h
  refine Checked.mark small owner ?_
  intro G _ old issued
  rw [← eq] at issued
  refine Checked.join issued (old _ _ _ evidence) ?_
  intro H stable later pair
  have w := stable.convert pair (read_abstract tab (r.conj (atWitness B u)) (empty m) σ y).symm
  refine Checked.wrap (p := (r.conj (atWitness B u)).abstractFreeTop)
    (β := empty m) (σ := σ) y young w ?_
  intro J _ includeH result
  exact Checked.call rfl rfl (includeH _ _ _ (later _ _ _ (old _ _ _ caller))) (.ret result)

/-- The argument is the conjunction of a mark and an existential.
Unpack it in place. After moving the frame the two projections of the
new witness are joined and sent to the transported caller. -/
theorem collect (active : Record.outer c ∈ K) (reg : Record.registered c B ∈ K)
    (hc : valueTerm c = true) (u : Raw F) (hu : valueTerm u = true) :
    Open declarations K Γ (collectSequent c B u) := by
  apply arrowIn
  refine ⟨formulaRank B+2,idle,
    .shuffle [1,0] 2 (.fields (.shuffle [] 0
      (.shuffle [] 1 (.openWitness (.declare send))))),?_⟩
  intro m V _ x s E vs _ live _ book frame
  change Tuple m F at x
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,rest,rfl,pair,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.fields (S := (atForm m (below u c)).run x)
    (T := (atForm m (someWitness B u)).run x) pair ?_
  intro G _ prior a b small someW
  rw [read_below x u c hu hc] at small
  refine Checked.reveal (j := 0) rfl small ?_
  intro known
  refine Checked.shuffle (ys := []) rfl ?_
  refine Checked.openWitness (p := (atWitness B u).abstractFreeTop)
    (β := empty m) (σ := x) someW ?_
  intro H keep old y value young proof
  have actual := keep.convert proof (read_abstract tab (atWitness B u) (empty m) x y)
  have typed : Registered x (raw x c) B s := localFact book reg
  obtain ⟨r,d,q,key,le,hit,align⟩ := typed (localFact book active).2
  obtain ⟨t,drop,left,right⟩ := key.relay
  let f := [d]
  let g := [MoveReserve.rebase tab m [d] d]
  have liveY : Within (s.coords 0) y := young
  have fixed : rename tab g y = y := by
    apply liveY.fix
    rw [MoveDecodedReserve.signatureAfter [d] d (q 0) key.crit,key.row 0 (Nat.zero_le _)]
    exact le_rfl
  have result := collectProof hu keep known hit key le ((arg m c hc).live live) align right fixed actual
  have mark : IsSmallAt V y (raw ((space m F).act f x) c) := by
    refine .inr ⟨s.coords 0,?_,liveY⟩
    rw [raw_move,MoveLiveNest.guardAt_rename,hit,Option.map_some]
    exact congrArg some (key.row 0 (Nat.zero_le _)).symm
  have owner : Within (t.coords 0) (raw ((space m F).act f x) c) := by
    rw [raw_move]
    exact left.live (X := obj tab m) (x := raw x c) ((arg m c hc).live live)
  have here : Within (t.coords 0) y := by
    have fit : Within (t.coords 0) (rename tab g y) := right.live (X := obj tab m) (x := y) liveY
    rw [fixed] at fit
    exact fit
  have rank : formulaRank (smallWitness c B u) = formulaRank B := by
    have r1 := (readWitness B u hu x y).rank
    rw [read_rank,read_rank] at r1
    have r2 := (read_abstract tab
      ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj (atWitness B u)) (empty m) x y).rank
    rw [read_rank,read_rank] at r2
    change max 0 (formulaRank ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj (atWitness B u)).abstractFreeTop) = formulaRank B
    rw [r2,formulaRank,r1]
    change max 0 (max 0 (formulaRank B)) = formulaRank B
    simp
  have moved := keep.move (t := t) (fs := f) (old _ _ _ (prior _ _ _ caller))
    (by
      change MoveEntryPort.Rows tab f s t (((atForm m (smallWitness c B u)).kont.run x).rank)
      rw [((atForm m (smallWitness c B u)).kont).height x]
      change MoveEntryPort.Rows tab f s t (formulaRank (smallWitness c B u) + 1)
      rw [rank]
      exact fun i hi => left i (by omega))
  have eq := ((atForm m (smallWitness c B u)).kont).act f x
  change H t (((atForm m (smallWitness c B u)).kont.run x).map tab f) k at moved
  rw [eq] at moved
  exact Checked.advance drop (sendWitness (σ := (space m F).act f x) hc mark owner here result moved)

end LaverWA0.MoveLive.Source

/-! Scoped membership and its bound read the same two operands. The
projection uses only the receipt, even when the owner is a parameter
and its declaration is absent from the current book. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryReserve (idle)
open MoveFundedCutRows (budget)

variable {M : Meaning} {F : Ctx} {K : Book F} {Γ : Assumptions F}

/-- The scoped implication saves no hypotheses. The actual receipt
and result caller are formal inputs of the saved projection. -/
theorem rawSmall (u a : Raw F) (hu : valueTerm u = true) (ha : valueTerm a = true) :
    Open M K Γ ((member u a).imp (below u a)) := by
  refine ⟨2,budget idle idle,.shuffle [0] (Γ.length+1) (give project),?_⟩
  intro m V wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine buildOfProduces ?_
  intro σ s live _
  let x := raw σ u
  let c := raw σ a
  have mem := read_member σ u a hu ha
  have small := read_below σ u a hu ha
  let S := atForm m ((member u a).imp (below u a))
  have eq : S.run (@σ) = arrow x c := congrArg₂ Ty.arr mem small
  change Produces _ _ _ (S.run (@σ)) _ _
  rw [eq]
  intro E k keep paid caller
  refine implication (E := E) (S := .mem x c) (T := .small x c) keep wide paid caller ?_
    (fun w _ => projectBody WA0Beeper.tables w x c)
  intro f hi
  change (arrow x c).map WA0Beeper.tables [f] = arrow x c
  have hx : MoveEntryOwner.Within (s.coords 0) x := (arg m u hu).live live
  have hc : MoveEntryOwner.Within (s.coords 0) c := (arg m a ha).live live
  simp only [arrow,Ty.map,hx.fix (A := WA0Beeper.tables) f hi,hc.fix (A := WA0Beeper.tables) f hi]

end LaverWA0.MoveLive.Source
