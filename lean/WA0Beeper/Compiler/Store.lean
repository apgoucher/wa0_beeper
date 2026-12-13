import WA0Beeper.Compiler.Instructions

/-! Stored values are inductive. A receipt contains a reference to
one previously certified cell. The body of a function is checked with
formal inputs, using a separate relation that never unfolds Stored. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through through_mono through_gap_iff)
open MoveEntryOwner (Obj Tuple Value Within env rename obj)
open MovePullFunding (Base)
open MoveEntryReserve (Image Paid image)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)
open MoveEntryDecoder (Decoded VectorAt moved)
open MoveStructuralCutTransport (Program)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s t : Base m V} {S : Ty m}
    {fs : List Nat} {x c : Obj m} {v : Cell}

open MoveLiveNest (IsSmallAt guardAt_outer guardAt_nested nested)

inductive Stored (A : BinaryFamily) {m V : Nat} (Q : Obj m → Obj m → Prop) : Evidence m V where
  | fn {s u : Base m V} {S : Ty m} {body : Op} {caps : Caps m} {stamp : Nat} {j : Fin (V+1)}
      (L : Program) (mode : Callable S) (rank : j.val = S.rank) (slot : Entry s u j)
      (paid : Paid A L u)
      (kept : ∀ z ∈ caps, Stored A Q u z.1 z.2)
      (checked : ∀ gs w, Image A gs u w → Paid A L w →
        ∀ G : Evidence m V, Keeps A G →
        (∀ z ∈ caps, G w (z.1.map A gs) z.2) →
        ∀ args, Supply G w (S.map A gs) args → Checked A Q G w body (args ++ cells caps)) :
      Stored A Q s S (.fn stamp body (cells caps))
  | refl {s : Base m V} {B F : Ctx} {p : Formula language B F} {β : Tuple m B} {σ : Tuple m F} :
      Atom A (.suspended p β σ) → Stored A Q s (.suspended p β σ) .fact
  | arith {s : Base m V} {T : Ty m} : Positive T → Stored A Q s T .arith
  | pair {s : Base m V} {S T : Ty m} {v w : Cell} :
      Stored A Q s S v → Stored A Q s T w → Stored A Q s (.pair S T) (.pair v w)
  | left {s : Base m V} {S T : Ty m} {v : Cell} :
      Stored A Q s S v → Stored A Q s (.either S T) (.left v)
  | right {s : Base m V} {S T : Ty m} {w : Cell} :
      Stored A Q s T w → Stored A Q s (.either S T) (.right w)
  | witness {s : Base m V} {B F : Ctx} {i : Kind} {p : Formula language (i::B) F}
      {β : Tuple m B} {σ : Tuple m F} {v : Cell} (y : Value m i) :
      Live s y → Stored A Q s (read p (cons y β) σ) v →
      Stored A Q s (.someValue i p β σ) (.witness v)
  | classTicket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords (high V)) (rows : ClassSaved A q (formulaRank D) u b)
      (owner : Within (s.coords (high V)) (classKey q D σ))
      (live : Within (s.coords 0) x) (field : Stored A Q u (payload D σ x) v) :
      Stored A Q s (.bel x (classKey q D σ)) (.token stamp v)
  | ticket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords 0) (rows : Decoded A q (formulaRank D) u b)
      (owner : ∀ i, q i < s.coords 0)
      (guard : Within (q 0) x) (field : Stored A Q u (payload D σ x) v) :
      Stored A Q s (.mem x (.marked q D σ)) (.token stamp v)
  | nestedTicket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
      {q : VectorAt m V} {p : Position m} {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords 0) (rows : MoveLiveNest.Saved A p q (formulaRank D) u b)
      (owner : Within (s.coords 0) (nested p q D σ))
      (guard : Within p x) (field : Stored A Q u (payload D ((env A m F).act [b] σ) x) v) :
      Stored A Q s (.mem x (nested p q D σ)) (.token stamp v)
  | literal {s : Base m V} {i j : Nat} (lt : i < j) :
      Stored A Q s (.mem (.raw (.numeral i)) (.raw (.numeral j))) (.numeral i j)
  | bound {s : Base m V} {x c : Obj m} {v : Cell}
      (receipt : Stored A Q s (.mem x c) v) : Stored A Q s (.small x c) (.mark v)
  | fact {s : Base m V} {x c : Obj m} :
      IsSmallAt V x c → Within (s.coords 0) c → Stored A Q s (.small x c) .fact

theorem Stored.keep (a : Stored A Q s S v) (rows : Rows A fs s t S.rank) :
    Stored A Q t (S.map A fs) v := by
  induction a generalizing t with
  | @fn s u S body caps stamp j L mode rank slot paid kept checked ih =>
    have safe : (through A fs u.budget).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs slot.edge.le)
      rw [← rows j rank.le]
      exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image u fs safe
    let caps' : Caps m := caps.map (fun z => (z.1.map A fs,z.2))
    have ec : cells caps' = cells caps := by simp [cells,caps',Function.comp_def]
    have slot' : Entry t w j := by
      constructor
      · rw [eq.budget,rows j rank.le]
        exact (through_gap_iff A fs slot.edge).2 safe
      · intro i hi
        rw [rows i ((Fin.le_def.mp hi.le).trans rank.le),eq.row,slot.low i hi]
    rw [← ec]
    apply Stored.fn L (mode.carry A fs) (rank.trans (Ty.rank_map ..).symm)
      slot' (paid.keep eq (fun _ _ => trivial))
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact ih v hv (fun i _ => eq.row i)
    · intro gs dest moved money G keep cap args supplied
      rw [ec]
      apply checked (gs ++ fs) dest (eq.thenMap moved) money G keep _ args
      · rw [Ty.map_append]; exact supplied
      · intro z hz
        rw [Ty.map_append]
        exact cap _ (List.mem_map_of_mem (f := fun v : Ty m × Cell => (v.1.map A fs,v.2)) hz)
  | refl h => exact .refl (h.keep fs)
  | arith h => exact .arith (h.keep A fs)
  | pair _ _ ih jh =>
    exact .pair (ih (fun j l => rows j (l.trans (Nat.le_max_left ..))))
      (jh (fun j l => rows j (l.trans (Nat.le_max_right ..))))
  | left _ ih => exact .left (ih (fun j l => rows j (l.trans (Nat.le_max_left ..))))
  | right _ ih => exact .right (ih (fun j l => rows j (l.trans (Nat.le_max_right ..))))
  | @witness s B F i p β σ v y live _ ih =>
    change Rows A fs s t (max (sortRank i) (formulaRank p)) at rows
    apply Stored.witness (MoveEntryOwner.rename A fs y)
    · exact live.move rows (Nat.le_max_left ..)
    · have moved := ih (t := t) (by
        rw [read_rank]
        exact fun j hj => rows j (hj.trans (Nat.le_max_right ..)))
      rw [read_map,cons_map] at moved
      exact moved
  | @classTicket s u F D σ q x stamp b v past decoded owner live field ih =>
    have top := rows (high V) (Nat.min_le_left 1 V)
    have room : (through A fs (s.coords (high V))).val < m := by
      rw [← top]
      exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
    have under := Nat.lt_of_le_of_lt (through_mono A fs past.le) room
    obtain ⟨w,eq⟩ := image (A := A) u fs under
    have update := ih (t := w) (fun j _ => eq.row j)
    rw [payload_map] at update
    rw [Ty.map,classKey_map]
    refine Stored.classTicket (u := w) ?_ (decoded.keep (fun j _ => eq.row j)) ?_
      (rows.live (X := obj A m) (x := x) live) update
    · rw [eq.budget,top]
      exact (through_gap_iff A fs past).2 under
    · rw [top,← classKey_map]
      exact Within.keep (A := A) (x := classKey q D σ) (p := s.coords (high V)) owner fs room
  | @ticket s u F D σ q x stamp b v past decoded owner guard field ih =>
    have under {p : Position m} (lt : p < s.coords 0) : (through A fs p).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs lt.le)
      rw [← rows 0 (by exact le_rfl)]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image (A := A) u fs (under past)
    have update := ih (t := w) (fun i _ => eq.row i)
    rw [payload_map] at update
    apply Stored.ticket (u := w) (q := moved A fs q) _
      (decoded.keep (fun i _ => eq.row i)) _ (guard.keep fs (under (owner 0))) update
    · rw [eq.budget,rows 0 (by exact le_rfl)]
      exact (through_gap_iff A fs past).2 (under past)
    · intro i
      rw [rows 0 (by exact le_rfl)]
      exact (through_gap_iff A fs (owner i)).2 (under (owner i))
  | @nestedTicket s u F D σ q p x stamp b v past decoded owner guard field ih =>
    have zero := rows 0 (show 0 ≤ 0 from le_rfl)
    have under {z : Position m} (lt : z < s.coords 0) : (through A fs z).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs lt.le)
      rw [← zero]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image (A := A) u fs (under past)
    have update := ih (t := w) (fun i _ => eq.row i)
    rw [payload_map A fs D ((env A m F).act [b] σ) x] at update
    have own : Within (t.coords 0) (rename A fs (nested p q D σ)) :=
      rows.live (X := obj A m) (x := nested p q D σ) owner
    rw [MoveLiveNest.rename_nested] at own
    rw [Ty.map,MoveLiveNest.rename_nested]
    refine Stored.nestedTicket (u := w) ?_ (decoded.keep (fun i _ => eq.row i)) own
      (guard.keep fs (under (MoveLiveNest.guardAt_live owner guardAt_nested))) ?_
    · rw [eq.budget,zero]
      exact (through_gap_iff A fs past).2 (under past)
    · have same := MoveLiveNest.env_rebase A fs b σ
      exact Eq.mp (congrArg (fun τ : Tuple m F => Stored A Q w (payload D τ (rename A fs x)) v)
        same.symm) update
  | literal h => exact .literal h
  | bound _ ih => exact .bound (ih rows)
  | @fact s x c h live =>
    exact .fact (h.keep live rows) (rows.live (X := obj A m) (x := c) live)

theorem Stored.ofAtom (h : Atom A S) : Stored A Q s S .fact := by
  have eq := h.actual []
  rw [Ty.map_nil] at eq
  cases S with
  | suspended => exact .refl h
  | _ => exact False.elim (eq.elim id id)

theorem Stored.dormant {B F : Ctx} {p : Formula language B F} {β : Tuple m B} {σ : Tuple m F}
    (h : Stored A Q s (.suspended p β σ) v) :
    Atom A (.suspended p β σ) ∨ Positive (.suspended p β σ) := by
  generalize e : Ty.suspended p β σ = W at *
  cases h with
  | fn _ mode => subst W; exact False.elim mode
  | arith pos => exact .inr pos
  | refl yes => exact .inl yes
  | _ => contradiction

/-- Recheck a slot at an equivalent signature. No cell, stamp or capture
is replaced. A stored procedure takes the converted arguments back to
its declared type, even at a later image of the allocation. -/
theorem Stored.convert (h : Stored A Q s S v) {T : Ty m} (eq : Conv A S T) : Stored A Q s T v := by
  induction h generalizing T with
  | @fn s u S body caps stamp j L mode rank slot paid kept checked _ =>
    have mode' : Callable T := by cases eq <;> exact mode
    refine Stored.fn L mode' (rank.trans eq.rank) slot paid kept ?_
    intro gs w image money G keep known args supply
    exact checked gs w image money G keep known args (supply.convert keep (eq.map gs).symm)
  | refl h => exact .ofAtom (h.convert eq)
  | arith given =>
    exact .arith (by simpa only [Positive,← eq.sign] using given)
  | pair l r ih jh =>
    cases eq with
    | same => exact .pair l r
    | pair a b => exact .pair (ih a) (jh b)
  | left l ih =>
    cases eq with
    | same => exact .left l
    | either a _ => exact .left (ih a)
  | right r ih =>
    cases eq with
    | same => exact .right r
    | either _ b => exact .right (ih b)
  | @witness s B F i p β σ v y live value ih =>
    generalize e : Ty.someValue i p β σ = W at eq
    cases eq with
    | same => rw [← e]; exact .witness y live value
    | @someValue _ _ _ _ _ _ _ b d _ _ _ _ inst =>
      simp only [Ty.someValue.injEq] at e
      obtain ⟨rfl,rfl,rfl,ep,eb,ed⟩ := e
      cases eq_of_heq ep
      have same : Eq (α := Ty m) (read p (cons y b) d) (read p (cons y β) σ) :=
        congrArg₂ (fun z w => read p (cons y z) w) (eq_of_heq eb).symm (eq_of_heq ed).symm
      have q := inst [] y
      simp only [atBody_nil,same] at q
      exact .witness y live (ih q)
    | kont | arr | pair | either | all | suspended => contradiction
  | classTicket a b c d e => cases eq; exact .classTicket a b c d e
  | ticket a b c d e => cases eq; exact .ticket a b c d e
  | nestedTicket a b c d e => cases eq; exact .nestedTicket a b c d e
  | literal a => cases eq; exact .literal a
  | bound a => cases eq; exact .bound a
  | fact h live => cases eq; exact .fact h live

theorem preserve (A : BinaryFamily) (Q : Obj m → Obj m → Prop) : Keeps (m := m) (V := V) A (Stored A Q) :=
  ⟨fun h rows => h.keep rows,fun h eq => h.convert eq⟩

theorem smallness (h : Stored A Q s (.mem x c) v) : IsSmallAt V x c := by
  cases h with
  | fn _ mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | ticket _ _ _ mark => exact .inr ⟨_,guardAt_outer,mark⟩
  | nestedTicket _ _ _ mark => exact .inr ⟨_,guardAt_nested,mark⟩
  | literal lt => exact .inl ⟨_,_,rfl,rfl,lt⟩

/-- A smallness operand can come from a receipt or a scope fact. -/
theorem Stored.isSmall (h : Stored A Q s (.small x c) v) : IsSmallAt V x c := by
  cases h with
  | fn _ mode => exact False.elim mode
  | arith h => exact (positive_small h).elim
  | bound token => exact smallness token
  | fact h _ => exact h

end LaverWA0.MoveLive

/-! Paid operations on the opaque membership type. Opening first
identifies the owner and the actual retained field. Only this step
uses the descriptor. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (rebase square through_mono)
open MovePullFunding (Base)
open MoveEntryOwner (Obj Tuple Value Within env)
open MoveEntryDecoder (VectorAt Handle Decoded)
open MoveEntryReserve (image Image Save idle)
open MoveStructuralCutTransport (Program)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s t u : Base m V} {i : Fin (V+1)}
  {a b g : Nat} {r : Nat} {q : VectorAt m V} {L R : Program}
  {F : Ctx} {D : Desc F} {σ : Tuple m F} {x : Obj m} {v : Cell} {S : Ty m}

theorem lower (push : Save A s t u i g L R (fun _ => True)) :
    (s.coords 0).val ≤ signature m g := by
  rw [push.critical]
  exact s.ordered.monotone (Fin.zero_le _)

theorem after (push : Save A s t u i g L R (fun _ => True)) (h : Within (s.coords 0) x) :
    Within (t.coords 0) x := by
  have rows : Rows A [g] s t V := fun j _ => push.leftRows j
  have good := rows.live (X := MoveEntryOwner.obj A m) (x := x) h
  rw [(MoveEntryOwner.obj A m).fix (x := x) h g (lower push)] at good
  exact good

theorem capture (push : Save A s t u i g L R (fun _ => True))
    (old : Stored A Q s S v) : Stored A Q u S v := by
  have updated := old.keep (t := u) (fs := []) (fun j _ => push.rightRows j)
  rwa [Ty.map_nil] at updated

/-- The annotation on a marked value does not require any recursive
evidence. Captured parameters keep their own, stricter bound. -/
theorem raise {i : Kind} {z : Value m i} {p r : Position m} (h : Within p z) (le : p ≤ r) :
    Within r z := by
  induction z with
  | number => trivial
  | raw => exact fun _ e => lt_of_lt_of_le (h _ e) le
  | graph => exact lt_of_lt_of_le h le
  | marked => exact ⟨fun j => lt_of_lt_of_le (h.1 j) le,h.2⟩
  | classOf _ _ ih => exact fun j => ih j (h j)

/-- The old evidence is saved once. Its cell, including its allocation
stamp, appears literally as the single field of the new token. -/
theorem deposit (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ)) (guard : Within (q 0) x)
    (field : Stored A Q s (payload D σ x) v)
    (push : Save A s t u 0 g L idle (fun _ => True)) :
    Stored A Q t (.mem x (.marked q D σ)) (.token s.budget.val v) :=
  .ticket push.edge ⟨key.crit,fun i hi => (push.rightRows i).trans (key.row i hi)⟩
    (after push owner).1 guard (capture push field)

/-- The active marker supplies the syntax and assignment. No shared
history of the receipt and opener is assumed. -/
theorem inspect (token : Stored A Q s (.mem x (.marked q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within (q 0) x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords 0 ∧
        Decoded A q (formulaRank D) w b ∧ Stored A Q w (payload D σ x) field := by
  generalize eq : Value.marked q D σ = c at token
  cases token with
  | fn _ mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | literal => contradiction
  | nestedTicket =>
    unfold MoveLiveNest.nested at eq
    simp only [Value.marked.injEq] at eq
    omega
  | @ticket s w G E τ p x stamp b field past rows fit guard proof =>
    simp only [Value.marked.injEq,heq_eq_eq] at eq
    obtain ⟨_,rfl,rfl,eD,eσ⟩ := eq
    cases eq_of_heq eD
    have sub : payload D σ x = payload D τ x :=
      congrArg (fun ρ : Tuple m _ => payload D ρ x) (eq_of_heq eσ)
    exact ⟨stamp,field,rfl,guard,w,b,past,rows,sub.symm ▸ proof⟩

/-- Only the evaluator inspects the proof behind an incoming mark. -/
theorem Guard.recover {xs : List Cell} (g : Guard (Stored A Q) s xs x q D σ) :
    Within (q 0) x := by
  cases g with
  | scope h => exact h
  | argument _ mark =>
    exact (MoveLiveNest.small_iff MoveLiveNest.guardAt_outer).mp mark.isSmall

/-- Align the actual callback and the private field by different routes.
The callback action fixes the whole active raw environment. -/
theorem relay (key : Handle A q r s a) (saved : Decoded A q r u b)
    (edge : u.budget < s.coords 0) (slot : Entry s t i) (rank : i.val = r+1) :
    ∃ (f : Nat) (w : Base m V), Image A [f] t w ∧ w.budget < s.budget ∧
      signature m f = (s.coords 0).val ∧ Rows A [a] u w r := by
  let f := rebase A m [a] b
  have agree (j : Fin (V+1)) (hj : j.val ≤ r+1) :
      move A m f (s.coords j) = move A m a (u.coords j) := by
    rw [key.row j hj,saved.row j hj]
    exact square A [a] b (q j)
  obtain ⟨j,_,spare⟩ := key.spare
  have under : move A m f t.budget < s.budget := by
    apply lt_of_le_of_lt (through_mono A [f] slot.edge.le)
    change move A m f (s.coords i) < _
    rw [agree i rank.le]
    exact lt_of_le_of_lt (through_mono A [a] (((u.rows i).trans u.bounded).trans edge.le))
      (spare.trans_le ((s.rows j).trans s.bounded))
  obtain ⟨w,eq⟩ := image t [f] (A := A) (Nat.lt_trans under s.inside)
  refine ⟨f,w,eq,by rw [eq.budget]; exact under,?_,?_⟩
  · rw [key.row 0 (Nat.zero_le _)]
    exact MoveDecodedReserve.signatureAfter [a] b _ saved.crit
  · intro k hk
    rw [eq.row,← slot.low k (Fin.lt_def.mpr (by omega))]
    exact agree k (by omega)

theorem unpack (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ))
    (token : Stored A Q s (.mem x (.marked q D σ)) v)
    (slot : Entry s t i) (rank : i.val = formulaRank D + 1) :
    ∃ stamp field, v = .token stamp field ∧
      ∃ (f : Nat) (w : Base m V), Image A [f] t w ∧ w.budget < s.budget ∧
        signature m f = (s.coords 0).val ∧ Stored A Q w (payload D σ x) field := by
  obtain ⟨n,field,eq,guard,u,b,edge,saved,ref⟩ := inspect token
  obtain ⟨f,w,image,drop,crit,rows⟩ := relay key saved edge slot rank
  refine ⟨n,field,eq,f,w,image,drop,crit,?_⟩
  have aligned := ref.keep (show Rows A [a] u w (payload D σ x).rank by
    rw [payload_rank]; exact rows)
  rw [payload_map,guard.fix a key.crit.ge] at aligned
  have keep : Eq (α := Tuple m F) ((env A m F).act [a] σ) σ :=
    (env A m F).fix owner.2 a key.crit.ge
  exact Eq.mp (congrArg (fun ρ : Tuple m F => Stored A Q w (payload D ρ x) field) keep) aligned

/-- Redeem a formal receipt against a formal continuation. The actual
payload and the continuation's captures meet for the first time in w. -/
theorem dispatchOpen {k : Cell} (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ))
    (token : Stored A Q s (.mem x (.marked q D σ)) v)
    (caller : Stored A Q s (.kont (payload D σ x)) k) (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Checked A Q (Stored A Q) w body (field :: caps) := by
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i L mode rank slot paid kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank] using rank
    obtain ⟨n,field,hit,f,w,image,drop,crit,proof⟩ := unpack key owner token slot step
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (paid.keep image (fun _ _ => trivial)) (Stored A Q) (preserve A Q)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    obtain ⟨_,_,_,guard,_⟩ := inspect token
    have live := raise guard (owner.1 0).le
    have fixed : Eq (α := Tuple m F) ((env A m F).act [f] σ) σ :=
      (env A m F).fix owner.2 f (le_trans (owner.1 0).le crit.ge)
    apply Supply.ret
    rw [payload_map,live.fix f crit.ge]
    exact Eq.mp (congrArg (fun ρ : Tuple m F => Stored A Q w (payload D ρ x) field) fixed.symm) proof

end LaverWA0.MoveLive

/-! The operand fixes the private vector and its parameters. Either
decoder fixes the subject because a raw argument lives below row zero.
The actual payload enters the transported continuation at its saved
grade in a world with a strictly smaller budget. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open WA0Beeper.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple Within env)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt)
open MoveReserve (rebase)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s : Base m V}
    {q : VectorAt m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {x : Obj m} {v k : Cell} {a : Nat}

/-- Saving the field at the class row preserves the raw frontier.
No proof of smallness relative to the class is required. -/
theorem depositClass {t u : Base m V} {L : MoveStructuralCutTransport.Program} {f : Nat}
    (key : ClassHandle A q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ))
    (live : Within (s.coords 0) x) (field : Stored A Q s (payload D σ x) v)
    (push : MoveEntryReserve.Save A s t u (high V) f L MoveEntryReserve.idle (fun _ => True)) :
    Stored A Q t (.bel x (classKey q D σ)) (.token s.budget.val v) := by
  have below : (0 : Fin (V+1)) < high V :=
    lt_of_not_ge (fun h => key.gap.not_ge (by rw [le_antisymm h (Fin.zero_le _) ]))
  refine Stored.classTicket (b := a) push.edge
    ⟨key.crit,(push.rightRows 0).trans key.zero,key.gap,
      fun i hi => (push.rightRows i).trans (key.row i hi)⟩ ?_ ?_ (capture push field)
  · apply classKey_live.mpr
    have valid := (classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)
    refine ⟨fun i => ?_,valid.2⟩
    have old : s.coords (high V) < t.coords (high V) := by
      rw [← push.rightRows]
      exact lt_of_le_of_lt ((u.rows _).trans u.bounded) push.edge
    exact (valid.1 i).trans old
  · rw [push.low 0 below,push.rightRows]
    exact live

theorem inspectClass (token : Stored A Q s (.bel x (classKey q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within (s.coords 0) x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords (high V) ∧
        ClassSaved A q (formulaRank D) w b ∧ Stored A Q w (payload D σ x) field := by
  generalize eq : classKey q D σ = c at token
  cases token with
  | fn _ mode => exact False.elim mode
  | arith h => exact (positive_bel h).elim
  | @classTicket s w G R τ p x stamp b field past rows _ live proof =>
    obtain ⟨rfl,rfl,hD,hτ⟩ := classKey_inj eq
    cases eq_of_heq hD
    have same := congrArg (fun ρ : Tuple m _ => payload D ρ x) (eq_of_heq hτ)
    exact ⟨stamp,field,rfl,live,w,b,past,rows,same.symm ▸ proof⟩

theorem dispatchClass (key : ClassHandle A q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ))
    (token : Stored A Q s (.bel x (classKey q D σ)) v)
    (caller : Stored A Q s (.kont (payload D σ x)) k) (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Checked A Q (Stored A Q) w body (field :: caps) := by
  obtain ⟨n,field,hit,live,t,b,past,saved,ref⟩ := inspectClass token
  have old : Within (q (high V)) x := raise live (key.zero.le.trans key.gap.le)
  have params : (env A m F).live σ (q (high V)) := ((classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)).2
  have fixed (g : Nat) (highEnough : (q (high V)).val ≤ WA0Beeper.FiniteTable.signature m g) :
      (payload D σ x).map A [g] = payload D σ x := by
    rw [payload_map,old.fix g highEnough]
    exact congrArg (fun ρ : Tuple m F => payload D ρ x)
      ((env A m F).fix params g highEnough)
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i L mode rank slot paid kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank D σ x] using rank
    obtain ⟨w,image,drop,critical,rows⟩ := classRelay key saved past slot step
    let f := rebase A m [a] b
    have updated := ref.keep (t := w) (fs := [a]) (by rw [payload_rank D σ x]; exact rows)
    rw [fixed a key.crit.ge] at updated
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (paid.keep image (fun _ _ => trivial)) (Stored A Q) (preserve A Q)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    apply Supply.ret
    have bound := ((classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)).1 (high V)
    rw [fixed f (le_trans bound.le critical.ge)]
    exact updated

end LaverWA0.MoveLive
