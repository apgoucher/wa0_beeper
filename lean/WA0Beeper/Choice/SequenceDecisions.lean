import WA0Beeper.Choice.Simultaneous
import WA0Beeper.Choice.OldSequence

/-!
# A ground relation for the entries of a short sequence

Use amenability to talk about the images of a set of possible names.
A single condition in the later generic suffices to read off the whole
sequence using the earlier generic. The resulting relation is on pairs
of indices and names, so it can be used before interpreting those names.
-/

noncomputable section
namespace WA0Beeper.Choice.SetForcing.WholeLift
open LaverWA0 HereditaryModel VonNeumannArithmetic Theory Extension CheckName
open SetArithmetic (three Holds)
open Certificate (belowF)

variable {V : Type} {m : V → V → Prop} {j : V → V}
  {P Q : Order m} (h : SatisfiesZFWA0 m j)

private def test : HF.Formula 3 := entry 0 1 2

private def answer {l} (g t i a r c b : Fin l) : HF.Formula l :=
  ex (ex (andF (entry g.succ.succ a.succ.succ 1) (andF (formula h i.succ.succ 0)
    (atomic.translate test r.succ.succ c.succ.succ b.succ.succ (three t.succ.succ 0 1)))))

private def Yes (Q : Order m) (g t i a r : V) : Prop :=
  ∃ z, Entry m g a z ∧ atomic.Forces Q test (three t (check h i) z) r

private theorem answer_spec {l} (g t i a r c b : Fin l) (ξ : Fin l → V)
    (hc : ξ c = Q.carrier) (hb : ξ b = Q.relation) :
    Holds m (answer h g t i a r c b) ξ ↔ Yes h Q (ξ g) (ξ t) (ξ i) (ξ a) (ξ r) := by
  rw [answer,eval_ex]
  apply exists_congr
  intro z
  rw [eval_ex]
  have step (w : V) : Holds m
      (atomic.translate test r.succ.succ c.succ.succ b.succ.succ (three t.succ.succ 0 1))
      (Fin.cases w (Fin.cases z ξ)) ↔ atomic.Forces Q test (three (ξ t) w z) (ξ r) := by
    rw [atomic.translate_spec Q _ _ c.succ.succ b.succ.succ _ (Fin.cases w (Fin.cases z ξ)) (by exact hc) (by exact hb)]
    have eq : Fin.cases w (Fin.cases z ξ) ∘ three t.succ.succ 0 1 = three (ξ t) w z :=
      funext (Fin.cases rfl fun u => Fin.cases rfl (fun _ => rfl) u)
    rw [eq]
    rfl
  simp only [eval_and,eval_entry,formula_spec,step,Fin.cases_succ,Fin.cases_zero]
  exact ⟨fun ⟨_,e,eq,u⟩ => ⟨e,eq ▸ u⟩,fun ⟨e,u⟩ => ⟨_,e,rfl,u⟩⟩

private theorem record (Q : Order m) (k S C g t q : V) :
    ∃ R, ∀ i a d, m i k → m a S → m d C →
      ((∃ w, Ordered m i a w ∧ Entry m R w d) ↔
        ∀ r, Q.Below r q → Q.Below r d → Yes h Q g t i a r) := by
  obtain ⟨u,tr,hk,hS,hC⟩ := Certificate.hull h k S C
  obtain ⟨b,tb,inc,pairs⟩ := Certificate.doublePower h u tr
  obtain ⟨c,_,_,outer⟩ := Certificate.doublePower h b tb
  -- Slots under all binders are r, d, a, i, w, row, g, t, q, carrier, relation.
  let φ : HF.Formula 6 := ex (ex (ex (ex (andF (ordered 2 1 3) (andF (ordered 3 0 4)
    (.all (.imp (belowF 0 8 9 10) (.imp (belowF 0 1 9 10) (answer h 6 7 3 2 0 9 10)))))))))
  let η := Atomic.five g t q Q.carrier Q.relation
  obtain ⟨R,hR⟩ := h.separation φ η c
  have spec (w : V) : m w R ↔ m w c ∧ ∃ v i a d, Ordered m i a v ∧ Ordered m v d w ∧
      ∀ r, Q.Below r q → Q.Below r d → Yes h Q g t i a r := by
    apply (hR w).trans
    change (m w c ∧ Holds m φ _) ↔ _
    simp only [φ,eval_ex,eval_and,eval_ordered,eval_all,eval_imp,belowF,eval_mem,eval_entry]
    apply and_congr Iff.rfl
    apply exists_congr
    intro v
    apply exists_congr
    intro i
    apply exists_congr
    intro a
    apply exists_congr
    intro d
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro r
    exact imp_congr Iff.rfl (imp_congr Iff.rfl
      (answer_spec h _ _ _ _ _ _ _ _ (Q := Q) rfl rfl))
  refine ⟨R,fun i a d hi ha hd => ⟨?_,?_⟩⟩
  · rintro ⟨v,o,w,bw,hw⟩
    obtain ⟨_,v',i',a',d',o',bw',yes⟩ := (spec w).mp hw
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective bw bw'
    obtain ⟨rfl,rfl⟩ := Omega.ordered_injective o o'
    exact yes
  · intro yes
    obtain ⟨v,o,hv⟩ := pairs i a (tr _ hk _ hi) (tr _ hS _ ha)
    obtain ⟨w,bw,hw⟩ := outer v d hv (inc d (tr _ hC _ hd))
    exact ⟨v,o,w,bw,(spec w).mpr ⟨hw,v,i,a,d,o,bw,yes⟩⟩

variable [Countable V] {n : ℕ}

theorem preserves (π : Projection P Q) (F : Q.Generic) (L : WholeLift h (π.project h F) F n)
    (k : V) (ok : IsOrdinal m k) (fixed : j^[n] k = k)
    (below : ∀ i, m i k → j^[n] i = i)
    (closed : π.Closed h (π.project h F) k) : L.Preserves k := by
  intro dc X Y image t ht
  let G := π.project h F
  obtain ⟨x,rfl⟩ := rep h G X
  obtain ⟨a,rfl⟩ := rep h F t
  obtain ⟨S,tr,hx,_,_⟩ := Certificate.hull h x x x
  have cover (y c) (e : Entry m x y c) : m y S := by
    obtain ⟨w,⟨u,_,hu,_,hw⟩,wx⟩ := e
    exact tr _ (tr _ (tr _ hx _ wx) _ ((hw _).mpr (.inl rfl))) _ ((hu _).mpr (.inl rfl))
  obtain ⟨g,read,_⟩ := h.amenable S n
  let D (i r) := ∃ b, Yes h Q g a i b r
  let φ : HF.Formula 6 := ex (answer h 3 4 1 0 2 5 6)
  let ξ : Fin 4 → V := Fin.cases g (three a Q.carrier Q.relation)
  have spec (i r) : Holds m φ (Fin.cases i (Fin.cases r ξ)) ↔ D i r := by
    unfold φ
    rw [eval_ex]
    apply exists_congr
    intro b
    exact answer_spec h _ _ _ _ _ _ _ _ (Q := Q) rfl rfl
  have mono (i q t) (vq : Q.Valid q) (tq : Q.Below t q) (hit : D i q) : D i t := by
    obtain ⟨b,z,e,yes⟩ := hit
    exact ⟨b,z,e,(laws h Q).descend test _ vq tq yes⟩
  have truth (i b) : Entry (mem h F) (val h F a) (checkedSet h F i) (L.map (val h G b)) ↔
      ∃ r, F.holds r ∧ atomic.Forces Q test (three a (check h i) (j^[n] b)) r := by
    apply Iff.trans _ ((laws h Q).truth F h test _)
    exact (eval_entry _ 0 1 2 (val h F ∘ three a (check h i) (j^[n] b))).symm
  have hits (i) (hi : m i k) : ∃ r, F.holds r ∧ D i r := by
    let C := (atomic_equations h Q).checkMap h F
    obtain ⟨y,hy,ey⟩ := ht.2.1 (C.send i) (C.forward trivial hi)
    obtain ⟨z,hz,rfl⟩ := (image y).mp hy
    obtain ⟨_,_,b,⟨c,e,_⟩,rfl⟩ := (mem_iff_active h G z x).mp hz
    obtain ⟨r,hr,yes⟩ := (truth i b).mp ey
    exact ⟨r,hr,b,_,(read ..).mpr ⟨cover _ _ e,rfl⟩,yes⟩
  obtain ⟨q,hq,all⟩ := π.simultaneous h F k ok dc closed φ ξ D spec mono hits
  obtain ⟨R,hR⟩ := record h Q k S P.carrier g a q
  apply L.old_sequence k fixed below x S cover Y image _ ht R
  intro i hi b _
  constructor
  · intro e
    obtain ⟨r,hr,⟨d,hd,rd⟩,b',z,eg,yes⟩ := all i hi
    obtain ⟨hb',rfl⟩ := (read b' z).mp eg
    have eq := ht.1 _ _ _ ((truth i b').mpr ⟨_,hr,yes⟩) e
    refine ⟨b',hb',L.injective eq,d,hd,(hR _ _ _ hi hb' (G.valid hd)).mpr ?_⟩
    intro v vq vd
    exact ⟨_,eg,(laws h Q).descend test _ (F.valid hr) (rd v vq vd) yes⟩
  · rintro ⟨b',hb',same,d,hd,hit⟩
    obtain ⟨v,hv,vq,vd⟩ := F.directed hq ((π.project_iff h F (G.valid hd)).mp hd)
    obtain ⟨z,eg,yes⟩ := (hR _ _ _ hi hb' (G.valid hd)).mp hit v vq vd
    have eq := (read b' z).mp eg
    rw [← same]
    exact (truth i b').mpr ⟨v,hv,by rwa [← eq.2]⟩

end WA0Beeper.Choice.SetForcing.WholeLift
