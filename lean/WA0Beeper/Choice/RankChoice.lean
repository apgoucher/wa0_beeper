import WA0Beeper.Choice.EnumeratedChoice
import WA0Beeper.Choice.RankNames
import WA0Beeper.Choice.ReflectedRank

/-!
# Choice in a reflected rank

For each family the rank of its name bounds all names in the next two
generations. Only this single bounded ground level needs to have an
enumeration in the extension. The resulting transversal belongs to the
reflected rank because it is a subset of the union of the family.
-/

namespace WA0Beeper.Choice.SetForcing.Extension
open LaverWA0 HereditaryModel VonNeumannArithmetic WholenessProof
open DoughertyJech.Embeddings
open Ground.StageSystem (Index)

variable {V : Type} {m : V → V → Prop} {j : V → V}

/-- Restrict the transversal to the type of elements of the rank. -/
private theorem restrictChoice {U W : V} (ref : ReflectedRank m U W) (Z : ModelsZF m)
    (pick : ∀ a, m a U → (∀ x, m x a → ∃ y, m y x) →
      (∀ x, m x a → ∀ w, m w a → ∀ z, m z x → m z w → x = w) →
      ∃ c, (∀ z, m z c → ∃ x, m x a ∧ m z x) ∧
        ∀ x, m x a → ∃ y, m y x ∧ m y c ∧ ∀ z, m z x → m z c → z = y) :
    SatisfiesChoice (fun x y : {x // m x U} => m x.val y.val) := by
  intro a ne dis
  have inhabited (x) (hx : m x a.val) : ∃ y, m y x := by
    obtain ⟨y,hy⟩ := ne ⟨x,ref.tr a.property hx⟩ hx
    exact ⟨y.val,hy⟩
  have pairwise (x) (hx : m x a.val) (w) (hw : m w a.val) (z) (zx : m z x) (zw : m z w) :
      x = w :=
    congrArg Subtype.val (dis ⟨x,ref.tr a.property hx⟩ hx ⟨w,ref.tr a.property hw⟩ hw
      ⟨z,ref.tr (ref.tr a.property hx) zx⟩ zx zw)
  obtain ⟨c,sub,hc⟩ := pick a.val a.property inhabited pairwise
  obtain ⟨u,hu,union⟩ := (PureZFCore.sentence_spec ..).mp (ref.core Z .union) a.val a.property
  have inside : m c U := by
    apply ref.sub hu
    intro z hz
    obtain ⟨x,hx,zx⟩ := sub z hz
    have xu := ref.tr a.property hx
    exact (union z (ref.tr xu zx)).mpr ⟨x,xu,hx,zx⟩
  refine ⟨⟨c,inside⟩,fun x hx => ?_⟩
  obtain ⟨y,yx,yc,unique⟩ := hc x.val hx
  exact ⟨⟨y,ref.tr x.property yx⟩,yx,yc,fun z zx zc => Subtype.ext (unique z.val zx zc)⟩

private theorem child_rank (H : Hierarchy m) {x y c : V} (e : Entry m x y c) :
    m (H.rank y) (H.rank x) := by
  obtain ⟨t,⟨s,_,hs,_,ht⟩,tx⟩ := e
  exact H.trans (H.lower ((hs _).mpr (.inl rfl)))
    (H.trans (H.lower ((ht _).mpr (.inl rfl))) (H.lower tx))

theorem rankChoice {G : Ground m j} {ρ : V} (P : Index G ρ → Order m) (s : Index G ρ)
    {δ} (F : (P δ).Generic) {W : Obj G.theory F}
    (enumerated : ∀ β : Ordinal G.theory (Cumulative.ofModel G.theory),
      β < s.val → Enumerated G.theory F β.level)
    (ref : ReflectedRank (mem G.theory F)
      (val G.theory F (Listing.name G.theory (RankNames.names P s))) W) :
    SatisfiesChoice (fun x y : {x // mem G.theory F x
      (val G.theory F (Listing.name G.theory (RankNames.names P s)))} =>
      mem G.theory F x.val y.val) := by
  apply restrictChoice ref (modelsZF G.theory F)
  intro a ha
  obtain ⟨t,ht,rfl⟩ := (Listing.value G.theory F (RankNames.names P s) a).mp ha
  let H := Cumulative.ofModel G.theory
  have low := (H.level_spec ..).mp ((RankNames.mem P s t).mp ht).1
  let β : Ordinal G.theory H := ⟨H.rank t,H.ordinal low⟩
  have lt : β < s.val := by
    rw [s.val.fixed] at low
    exact low
  apply enumeratedChoice G.theory F t β.level _ (enumerated β lt)
  intro x y p q tx xy
  exact (β.low y).mpr (H.trans (child_rank H xy) (child_rank H tx))

end WA0Beeper.Choice.SetForcing.Extension
