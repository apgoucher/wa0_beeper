import WA0Beeper.Compiler.Store

/-! Execution uses only cells and their positions. The trace specifies
the result even when all allocation stamps are left arbitrary. -/
namespace LaverWA0.MoveLive

/-- The arithmetic challenger descends through passive data until it
finds an actual procedure. A procedure receives either one canonical
argument or a canonical premise and a canonical continuation. -/
inductive Probe : Cell → Op → List Cell → Prop where
  | one {n p caps} : Probe (.fn n p caps) p (.arith :: caps)
  | two {n p caps} : Probe (.fn n p caps) p (.arith :: .arith :: caps)
  | fst {u v p xs} : Probe u p xs → Probe (.pair u v) p xs
  | snd {u v p xs} : Probe v p xs → Probe (.pair u v) p xs
  | left {u p xs} : Probe u p xs → Probe (.left u) p xs
  | right {u p xs} : Probe u p xs → Probe (.right u) p xs
  | witness {u p xs} : Probe u p xs → Probe (.witness u) p xs

inductive Runs : Op → List Cell → Cell × Cell → Prop where
  | call {xs args caps : List Cell} {i stamp : Nat} {is : List Nat} {body : Op} {out : Cell × Cell} :
      xs[i]? = some (.fn stamp body caps) → fetch xs is = some args →
      Runs body (args ++ caps) out → Runs (.call i is) xs out
  | callArith {xs args entry : List Cell} {i : Nat} {is : List Nat}
      {v : Cell} {body : Op} {out : Cell × Cell} :
      xs[i]? = some .arith → fetch xs is = some args → v ∈ args →
      Probe v body entry → Runs body entry out → Runs (.call i is) xs out
  | shuffle {xs ys : List Cell} {ids : List Nat} {n : Nat} {next : Op} {out : Cell × Cell} :
      fetch xs ids = some ys → Runs next (ys ++ xs.drop n) out → Runs (.shuffle ids n next) xs out
  | join {xs : List Cell} {v w : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.pair v w :: xs) out → Runs (.join next) (v :: w :: xs) out
  | fields {xs : List Cell} {v w : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (v :: w :: xs) out → Runs (.fields next) (.pair v w :: xs) out
  | fieldsArith {xs : List Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.arith :: .arith :: xs) out → Runs (.fields next) (.arith :: xs) out
  | inl {xs : List Cell} {v : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.left v :: xs) out → Runs (.inl next) (v :: xs) out
  | inr {xs : List Cell} {v : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.right v :: xs) out → Runs (.inr next) (v :: xs) out
  | casesLeft {xs : List Cell} {v : Cell} {l r : Op} {out : Cell × Cell} :
      Runs l (v :: xs) out → Runs (.cases l r) (.left v :: xs) out
  | casesRight {xs : List Cell} {v : Cell} {l r : Op} {out : Cell × Cell} :
      Runs r (v :: xs) out → Runs (.cases l r) (.right v :: xs) out
  /- An arithmetic cell has no branch tag. Soundness supplies a
  trace through a branch with a positive arithmetic operand. -/
  | casesArithLeft {xs : List Cell} {l r : Op} {out : Cell × Cell} :
      Runs l (.arith :: xs) out → Runs (.cases l r) (.arith :: xs) out
  | casesArithRight {xs : List Cell} {l r : Op} {out : Cell × Cell} :
      Runs r (.arith :: xs) out → Runs (.cases l r) (.arith :: xs) out
  | wrap {xs : List Cell} {v : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.witness v :: xs) out → Runs (.wrap next) (v :: xs) out
  | openWitness {xs : List Cell} {v : Cell} {next : Op} {out : Cell × Cell} :
      Runs next (v :: xs) out → Runs (.openWitness next) (.witness v :: xs) out
  | witnessArith {xs : List Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.arith :: xs) out → Runs (.openWitness next) (.arith :: xs) out
  | literal {xs : List Cell} {i j : Nat} {next : Op} {out : Cell × Cell} :
      Runs next (.numeral i j :: xs) out → Runs (.literal next) xs out
  | grant {xs : List Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.arith :: xs) out → Runs (.grant next) xs out
  | mark {xs : List Cell} {next : Op} {out : Cell × Cell} :
      Runs next (.fact :: xs) out → Runs (.mark next) xs out
  | challenge {xs entry : List Cell} {i : Nat} {v : Cell} {body : Op} {out : Cell × Cell} :
      xs[i]? = some v → Probe v body entry → Runs body entry out → Runs (.challenge i) xs out
  | unpackArith {xs entry : List Cell} {i j n : Nat} {v : Cell} {body : Op} {out : Cell × Cell} :
      xs[i]? = some (.token n v) → xs[j]? = some .arith → Probe v body entry →
      Runs body entry out → Runs (.unpack i j) xs out
  | alloc {xs caps : List Cell} {stamp : Nat} {body next : Op} {ids : List Nat} {out : Cell × Cell} :
      fetch xs ids = some caps → Runs next (.fn stamp body caps :: xs) out →
      Runs (.alloc body ids next) xs out
  | rawSmall {xs : List Cell} {i : Nat} {v : Cell} {out : Cell × Cell} {next : Op} :
      xs[i]? = some v → Runs next (.mark v :: xs) out → Runs (.rawSmall i next) xs out
  | declare {xs : List Cell} {next : Op} {out : Cell × Cell} :
      Runs next xs out → Runs (.declare next) xs out
  | pack {xs : List Cell} {i stamp : Nat} {v : Cell} {next : Op} {out : Cell × Cell} :
      xs[i]? = some v → Runs next (.token stamp v :: xs) out → Runs (.pack i next) xs out
  | unpack {xs caps : List Cell} {i j n b : Nat} {v : Cell} {body : Op} {out : Cell × Cell} :
      xs[i]? = some (.token n v) → xs[j]? = some (.fn b body caps) →
      Runs body (v :: caps) out → Runs (.unpack i j) xs out
  | finish {xs : List Cell} {i j : Nat} {v proof : Cell} :
      xs[i]? = some v → xs[j]? = some proof → Runs (.finish i j) xs (v,proof)

def project : Op := .rawSmall 0 (.call 2 [0])

end LaverWA0.MoveLive

/-! The runtime argument is introduced only after the call has selected
the stored body. Calls consume budget even when the saved body has a
larger allocation profile. Reading a mark is a local projection. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveEntryReserve (Image)
open MoveEntryOwner (Obj)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s : Base m V} {S : Ty m}
    {v : Cell} {xs : List Cell} {op : Op}

theorem dispatch (real : v ≠ .arith) (callee : Stored A Q s S v) (inputs : Supply (Stored A Q) s S xs) :
    ∃ stamp body caps, ∃ t : Base m V, v = .fn stamp body caps ∧ t.budget < s.budget ∧
      Checked A Q (Stored A Q) t body (xs ++ caps) := by
  cases callee with
  | @fn s u S body caps stamp j L mode rank slot paid kept checked =>
    refine ⟨stamp,body,cells caps,u,rfl,slot.drop,?_⟩
    have args := Supply.enter (E := Stored A Q) (A := A) (preserve A Q) inputs rank slot
    apply checked [] u (Image.id _) paid (Stored A Q) (preserve A Q) _ xs
    · rw [Ty.map_nil]; exact args
    · intro z hz
      rw [Ty.map_nil]
      exact kept z hz
  | refl | nestedTicket | ticket | classTicket | bound | fact | literal | pair | left | right | witness => cases inputs
  | arith => exact (real rfl).elim

/-- A true arithmetic procedure presented with actual operands has
a false operand. A continuation's polarity is the reverse of its input. -/
theorem argument (signed : Positive S) (inputs : Supply (Stored A Q) s S xs) :
    ∃ v ∈ xs, ∃ T, Stored A Q s T v ∧ Negative T := by
  cases inputs with
  | ret a => exact ⟨_,.head _,_,a,positive_kont.mp signed⟩
  | imp a k =>
    rcases positive_arr signed with no | yes
    · exact ⟨_,.head _,_,a,no⟩
    · exact ⟨_,.tail _ (.head _),_,k,negative_kont.mpr yes⟩
  | spec y _ k => exact ⟨_,.head _,_,k,negative_kont.mpr (positive_all signed y)⟩

theorem arithmeticCell (h : Stored A Q s S .arith) : Positive S := by
  cases h with
  | arith a => exact a

private theorem enterBad {n body caps} (mode : Callable S)
    (h : Stored A Q s S (.fn n body caps)) (bad : Negative S) :
    ∃ p xs, Probe (.fn n body caps) p xs ∧
      ∃ t : Base m V, t.budget < s.budget ∧ Checked A Q (Stored A Q) t p xs := by
  have actual {args} (supply : Supply (Stored A Q) s S args) :
      ∃ t : Base m V, t.budget < s.budget ∧ Checked A Q (Stored A Q) t body (args ++ caps) := by
    obtain ⟨_,_,_,t,eq,drop,child⟩ := dispatch (v := .fn n body caps) (by intro eq; cases eq) h supply
    cases eq
    exact ⟨t,drop,child⟩
  cases S with
  | kont =>
    exact ⟨_,_,.one,actual (.ret (.arith (negative_kont.mp bad)))⟩
  | arr =>
    obtain ⟨yes,no⟩ := negative_arr bad
    exact ⟨_,_,.two,actual (.imp (.arith yes) (.arith (positive_kont.mpr no)))⟩
  | all =>
    obtain ⟨y,ok,no⟩ := negative_all bad
    exact ⟨_,_,.one,actual (.spec y (Live.any ok _) (.arith (positive_kont.mpr no)))⟩
  | _ => exact False.elim mode

/-- A false signed value has a path through its actual fields to an
executable callback. Data projections follow a finite value tree. At
the callback, the stored body starts strictly below the incoming budget. -/
theorem probe (h : Stored A Q s S v) (bad : Negative S) :
    ∃ p xs, Probe v p xs ∧
      ∃ t : Base m V, t.budget < s.budget ∧ Checked A Q (Stored A Q) t p xs := by
  induction h with
  | fn L mode rank slot paid kept checked =>
    exact enterBad mode (.fn L mode rank slot paid kept checked) bad
  | arith yes => exact (disjoint yes bad).elim
  | refl h => exact (h.safe bad).elim
  | literal | nestedTicket | ticket => exact (negative_mem bad).elim
  | classTicket => exact (negative_bel bad).elim
  | bound | fact => exact (negative_small bad).elim
  | pair _ _ ih jh =>
    rcases negative_pair bad with l | r
    · obtain ⟨p,xs,path,state⟩ := ih l
      exact ⟨p,xs,.fst path,state⟩
    · obtain ⟨p,xs,path,state⟩ := jh r
      exact ⟨p,xs,.snd path,state⟩
  | left _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_either bad).1
    exact ⟨p,xs,.left path,state⟩
  | right _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_either bad).2
    exact ⟨p,xs,.right path,state⟩
  | witness y _ _ ih =>
    obtain ⟨p,xs,path,state⟩ := ih (negative_someValue bad y)
    exact ⟨p,xs,.witness path,state⟩

end LaverWA0.MoveLive

/-! The owner of a nested declaration carries its guard and the old
assignment. On opening the token and caller decode that assignment
along their own routes. The two images meet at the call. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Value Tuple Within env rename)
open MovePullFunding (Base)
open MoveEntryReserve (Save idle)
open MoveEntryDecoder (VectorAt)
open MoveStructuralCutTransport (Program)
open MoveLiveNest (nested Handle Saved guardAt_nested)
open MoveReserve (rebase)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s t u : Base m V}
    {p : Position m} {q : VectorAt m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {x : Obj m} {v k mark : Cell} {a b f : Nat} {L : Program}

theorem depositNested (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ))
    (small : Stored A Q s (.small x (nested p q D σ)) mark)
    (field : Stored A Q s (payload D ((env A m F).act [a] σ) x) v)
    (push : Save A s t u 0 f L idle (fun _ => True)) :
    Stored A Q t (.mem x (nested p q D σ)) (.token s.budget.val v) :=
  .nestedTicket (b := a) push.edge
    ⟨key.crit,fun i hi => (push.rightRows i).trans (key.row i hi)⟩
    (after push owner) ((MoveLiveNest.small_iff guardAt_nested).mp small.isSmall) (capture push field)

/-- Recover the original field from the token for this exact nested owner. -/
theorem inspectNested (token : Stored A Q s (.mem x (nested p q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within p x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords 0 ∧
        Saved A p q (formulaRank D) w b ∧
          Stored A Q w (payload D ((env A m F).act [b] σ) x) field := by
  generalize eq : nested p q D σ = c at token
  cases token with
  | fn _ mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | literal => contradiction
  | ticket =>
    unfold nested at eq
    simp only [Value.marked.injEq] at eq
    omega
  | @nestedTicket s w G E τ q' p' x stamp b field past rows fit guard proof =>
    have h := eq
    unfold nested at h
    simp only [Value.marked.injEq,heq_eq_eq] at h
    obtain ⟨_,rfl,_,eD,_⟩ := h
    cases eq_of_heq eD
    obtain ⟨rfl,rfl,same⟩ := MoveLiveNest.recover eq
    have sub := congrArg (fun ρ : Tuple m F => payload D ((env A m F).act [b] ρ) x) same
    exact ⟨stamp,field,rfl,guard,w,b,past,rows,sub.symm ▸ proof⟩

theorem nestedNegative (key : Handle A p q (formulaRank D) s a)
    (saved : Saved A p q (formulaRank D) u b) (guard : Within p x)
    (bad : Negative (payload D ((env A m F).act [a] σ) x)) :
    Negative (payload D ((env A m F).act [b] σ) x) := by
  have fixed (d : Nat) (crit : WA0Beeper.FiniteTable.signature m d = p.val) :
      verdict (payload D ((env A m F).act [d] σ) x) = verdict (payload D σ x) := by
    have h := verdict_map A [d] (payload D σ x)
    rwa [payload_map,guard.fix d crit.ge] at h
  unfold Negative at bad ⊢
  rw [fixed a key.crit] at bad
  rwa [fixed b saved.crit]

theorem dispatchNested (key : Handle A p q (formulaRank D) s a)
    (token : Stored A Q s (.mem x (nested p q D σ)) v)
    (caller : Stored A Q s (.kont (payload D ((env A m F).act [a] σ) x)) k)
    (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Checked A Q (Stored A Q) w body (field :: caps) := by
  obtain ⟨n,field,hit,guard,t,b,past,saved,ref⟩ := inspectNested token
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i L mode rank slot paid kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x] using rank
    obtain ⟨w,image,drop,rows,member,agreement⟩ :=
      MoveLiveNest.relay key saved past slot step x guard σ
    let f := rebase A m [a] b
    have updated := ref.keep (t := w) (fs := [a]) (by rw [payload_rank D ((env A m F).act [b] σ) x]; exact rows)
    rw [payload_map A [a] D ((env A m F).act [b] σ) x] at updated
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (paid.keep image (fun _ _ => trivial)) (Stored A Q) (preserve A Q)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    apply Supply.ret
    rw [payload_map A [f] D ((env A m F).act [a] σ) x,member]
    exact Eq.mp (congrArg (fun ρ : Tuple m F => Stored A Q w (payload D ρ (rename A [a] x)) field)
      agreement.symm) updated

end LaverWA0.MoveLive

/-! The runtime argument is introduced only after the call has selected
the stored body. Calls consume budget even when the saved body has a
larger allocation profile. Reading a mark is a local projection. -/
namespace LaverWA0.MoveLive

open WA0Beeper.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveEntryOwner (Obj)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s : Base m V} {S : Ty m}
    {v : Cell} {xs : List Cell} {op : Op}

/-- Every well-typed instruction has a finite execution using precisely
its raw code. A completed observation contains a receipt and a mark for
the same pair of live names. -/
theorem sound {s : Base m V} {op : Op} {xs : List Cell} (cmd : Checked A Q (Stored A Q) s op xs) :
    ∃ out : Cell × Cell, Runs op xs out ∧
      ∃ (t : Base m V) (x c : Obj m), t.budget ≤ s.budget ∧
        Stored A Q t (.mem x c) out.1 ∧ Stored A Q t (.small x c) out.2 ∧ MoveLiveNest.IsSmallAt V x c ∧ Q x c := by
  cases cmd with
  | finish hv hm value mark post =>
    exact ⟨_,.finish hv hm,_,_,_,le_rfl,value,mark,smallness value,post⟩
  | shuffle lookup child =>
    obtain ⟨out,run,result⟩ := sound child
    exact ⟨out,.shuffle lookup run,result⟩
  | join l r next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.pair l r))
    exact ⟨out,.join run,result⟩
  | fields pair next =>
    cases pair with
    | fn _ mode => exact False.elim mode
    | pair l r =>
      obtain ⟨out,run,result⟩ := sound
        (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ _ l r)
      exact ⟨out,.fields run,result⟩
    | arith yes =>
      obtain ⟨l,r⟩ := positive_pair yes
      obtain ⟨out,run,result⟩ := sound
        (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ _ (.arith l) (.arith r))
      exact ⟨out,.fieldsArith run,result⟩
  | inl value next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.left value))
    exact ⟨out,.inl run,result⟩
  | inr value next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.right value))
    exact ⟨out,.inr run,result⟩
  | cases choice l r =>
    cases choice with
    | fn _ mode => exact False.elim mode
    | left value =>
      obtain ⟨out,run,result⟩ := sound
        (l (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ value)
      exact ⟨out,.casesLeft run,result⟩
    | right value =>
      obtain ⟨out,run,result⟩ := sound
        (r (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ value)
      exact ⟨out,.casesRight run,result⟩
    | arith yes =>
      rcases positive_either yes with left | right
      · obtain ⟨out,run,result⟩ := sound
          (l (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ (.arith left))
        exact ⟨out,.casesArithLeft run,result⟩
      · obtain ⟨out,run,result⟩ := sound
          (r (Stored A Q) (preserve A Q) (fun _ _ _ h => h) _ (.arith right))
        exact ⟨out,.casesArithRight run,result⟩
  | wrap y live value next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.witness y live value))
    exact ⟨out,.wrap run,result⟩
  | @openWitness _ _ B F i p β σ _ _ _ pkg next =>
    generalize eq : Ty.someValue i p β σ = W at pkg
    cases pkg with
    | fn _ mode => subst W; exact False.elim mode
    | @witness _ _ _ _ _ b d _ y live value =>
      simp only [Ty.someValue.injEq] at eq
      obtain ⟨rfl,rfl,rfl,ep,eb,ed⟩ := eq
      cases eq_of_heq ep
      have same : Eq (α := Ty m) (read p (cons y b) d) (read p (cons y β) σ) :=
        congrArg₂ (fun z w => read p (cons y z) w) (eq_of_heq eb).symm (eq_of_heq ed).symm
      rw [same] at value
      obtain ⟨out,run,result⟩ := sound
        (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) y _ live value)
      exact ⟨out,.openWitness run,result⟩
    | arith yes =>
      subst W
      obtain ⟨y,live,value⟩ := positive_someValue yes
      obtain ⟨out,run,result⟩ := sound
        (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) y _ (Live.any live _) (.arith value))
      exact ⟨out,.witnessArith run,result⟩
    | pair | left | right | bound | fact | nestedTicket | ticket | classTicket | literal | refl => contradiction
  | grant h next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.arith h))
    exact ⟨out,.grant run,result⟩
  | mark h live next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.fact h live))
    exact ⟨out,.mark run,result⟩
  | certify fact next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.ofAtom fact))
    exact ⟨out,.mark run,result⟩
  | consult _ proof next =>
    obtain ⟨out,run,result⟩ := sound (next (Stored.dormant proof))
    exact ⟨out,.shuffle (ys := []) rfl run,result⟩
  | @refl _ _ _ _ _ β σ _ _ t next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.refl (identityOf A β σ t).atom))
    exact ⟨out,.mark run,result⟩
  | @dataEq _ _ _ _ _ β σ _ _ t u ht hu eq next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.refl (identityFrom A β σ t u ht hu eq).atom))
    exact ⟨out,.mark run,result⟩
  | reveal _ value next =>
    obtain ⟨out,run,result⟩ := sound (next value.isSmall)
    exact ⟨out,.shuffle (ys := []) rfl run,result⟩
  | literal h next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ x => x) (.literal h))
    exact ⟨out,.literal run,result⟩
  | memberOfNumeral _ proof next =>
    cases proof with
    | fn _ mode => exact False.elim mode
    | arith h => exact (positive_mem h).elim
    | literal lt =>
      obtain ⟨out,run,result⟩ := sound (next _ rfl lt)
      exact ⟨out,.shuffle (ys := []) rfl run,result⟩
  | @equate _ _ _ _ _ β σ _ _ _ _ t u ht hu _ proof next =>
    have e := identityOut (A := A) (β := β) (σ := σ) t u ht hu
      ((Stored.dormant (p := .equal t u) (β := β) (σ := σ) proof).imp_left Atom.identity)
    obtain ⟨out,run,result⟩ := sound (next e)
    exact ⟨out,.shuffle (ys := []) rfl run,result⟩
  | challenge hv value bad =>
    obtain ⟨_,_,path,t,drop,child⟩ := probe value bad
    obtain ⟨out,run,w,x,c,le,result⟩ := sound child
    exact ⟨out,.challenge hv path run,w,x,c,le.trans drop.le,result⟩
  | @call _ _ _ f _ _ _ _ hf ha fn args =>
    by_cases e : f = .arith
    · subst f
      obtain ⟨v,found,T,value,bad⟩ := argument (arithmeticCell fn) args
      obtain ⟨_,_,path,t,drop,child⟩ := probe value bad
      obtain ⟨out,run,w,x,c,le,result⟩ := sound child
      exact ⟨out,.callArith hf ha found path run,w,x,c,le.trans drop.le,result⟩
    obtain ⟨stamp,body,caps,t,rfl,drop,child⟩ := dispatch e fn args
    obtain ⟨out,run,w,x,c,le,result⟩ := sound child
    exact ⟨out,.call hf ha run,w,x,c,le.trans drop.le,result⟩
  | rawSmall found value next =>
    obtain ⟨out,run,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (.bound value))
    exact ⟨out,.rawSmall found run,result⟩
  | declare drop _ _ next | advance drop next =>
    obtain ⟨out,run,w,x,c,le,result⟩ := sound next
    exact ⟨out,.declare run,w,x,c,le.trans drop.le,result⟩
  | packClass found field key owner live push next =>
    obtain ⟨out,run,w,x,c,le,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (depositClass key (@owner) live field push))
    exact ⟨out,.pack found run,w,x,c,le.trans push.leftDrop.le,result⟩
  | @unpackClass _ _ _ _ _ _ _ _ _ _ _ _ k hv hk key owner token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,_,u,_,past,_,field⟩ := inspectClass token
      obtain ⟨_,_,path,t,lower,child⟩ := probe field (positive_kont.mp (arithmeticCell caller))
      have drop := lower.trans (past.trans_le ((s.rows _).trans s.bounded))
      obtain ⟨out,run,w,x,c,le,result⟩ := sound child
      exact ⟨out,.unpackArith hv hk path run,w,x,c,le.trans drop.le,result⟩
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchClass key (@owner) token caller e
    obtain ⟨out,run,w,x,c,le,result⟩ := sound child
    exact ⟨out,.unpack hv hk run,w,x,c,le.trans drop.le,result⟩
  | packNested found field key owner _ mark push next =>
    obtain ⟨out,run,w,x,c,le,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (depositNested key owner mark field push))
    exact ⟨out,.pack found run,w,x,c,le.trans push.leftDrop.le,result⟩
  | @unpackNested _ _ _ _ _ σ _ _ _ _ _ _ _ k hv hk key _ token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,guard,u,_,past,saved,field⟩ := inspectNested token
      have bad := nestedNegative (σ := σ) key saved guard (positive_kont.mp (arithmeticCell caller))
      obtain ⟨_,_,path,t,lower,child⟩ := probe field bad
      have drop := lower.trans (past.trans_le ((s.rows 0).trans s.bounded))
      obtain ⟨out,run,w,x,c,le,result⟩ := sound child
      exact ⟨out,.unpackArith hv hk path run,w,x,c,le.trans drop.le,result⟩
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchNested key token caller e
    obtain ⟨out,run,w,x,c,le,result⟩ := sound child
    exact ⟨out,.unpack hv hk run,w,x,c,le.trans drop.le,result⟩
  | pack found field key owner guard push next =>
    obtain ⟨out,run,w,x,c,le,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h) (deposit key owner guard.recover field push))
    exact ⟨out,.pack found run,w,x,c,le.trans push.leftDrop.le,result⟩
  | @unpack _ _ _ _ _ _ _ _ _ _ _ _ k hv hk key owner token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,_,u,_,past,_,field⟩ := inspect token
      obtain ⟨_,_,path,t,lower,child⟩ := probe field (positive_kont.mp (arithmeticCell caller))
      have drop := lower.trans (past.trans_le ((s.rows 0).trans s.bounded))
      obtain ⟨out,run,w,x,c,le,result⟩ := sound child
      exact ⟨out,.unpackArith hv hk path run,w,x,c,le.trans drop.le,result⟩
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchOpen key owner token caller e
    obtain ⟨out,run,w,x,c,le,result⟩ := sound child
    exact ⟨out,.unpack hv hk run,w,x,c,le.trans drop.le,result⟩
  | alloc L drop rows mode rank slot paid fetchCaps kept body next =>
    obtain ⟨out,run,w,x,c,le,result⟩ := sound
      (next (Stored A Q) (preserve A Q) (fun _ _ _ h => h)
        (.fn L mode rank slot paid kept body))
    exact ⟨out,.alloc fetchCaps run,w,x,c,le.trans drop.le,result⟩
termination_by (s.budget.val, sizeOf op)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Fin.lt_def.mp drop)
    | exact Prod.Lex.left _ _ (Fin.lt_def.mp push.leftDrop)
    | (apply Prod.Lex.right; subst op; simp <;> omega)

end LaverWA0.MoveLive
