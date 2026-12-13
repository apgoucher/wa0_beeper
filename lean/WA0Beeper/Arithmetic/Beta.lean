import WA0Beeper.Arithmetic.ModelOrder

/-!
# Gödel's β function in the model's own natural numbers

No external finite product or enumeration is used. A common multiple
provides inverses between the moduli. To extend a partial code, carry a
second number divisible by all past moduli and invertible at all future
ones. Both induction predicates will be translated into pure formulas.
-/
namespace WA0Beeper.Arithmetic.Model.Beta
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

def modulus (b i : N h F) := (i + 1) * b + 1

def Scale (n B : N h F) : Prop :=
  ∃ b, B < b ∧ ∀ i, i < n → ∃ t, b = (i + 1) * t

theorem scale_zero (B : N h F) : Scale 0 B :=
  ⟨succ B, (lt_succ ..).mpr le_rfl, fun _ hi => (not_lt_of_ge zero_le hi).elim⟩

theorem scale_step (B n : N h F) (ih : Scale n B) : Scale (succ n) B := by
  obtain ⟨b,hb,div⟩ := ih
  refine ⟨(n+1)*b, lt_of_lt_of_le hb (le_mul_of_one_le_left zero_le le_add_self), ?_⟩
  intro i hi
  rcases (lt_succ ..).mp hi with lt|rfl
  · obtain ⟨t,rfl⟩ := div i lt
    exact ⟨(n+1)*t, mul_left_comm ..⟩
  · exact ⟨b,rfl⟩

def UnitAt (d r : N h F) : Prop := ∃ u v, d*u = 1 + r*v

theorem UnitAt.mul {a b r : N h F} (ha : UnitAt a r) (hb : UnitAt b r) :
    UnitAt (a*b) r := by
  obtain ⟨u,v,hu⟩ := ha
  obtain ⟨w,z,hw⟩ := hb
  refine ⟨u*w, v+z+r*v*z, ?_⟩
  rw [mul_mul_mul_comm,hu,hw]
  grind

/-- A positive Bézout identity. If j = i + k and b = kt, then
μᵢ (j+1)²t + 1 = μⱼ ((j+1)(i+1)t + 1). Multiply by μⱼ − 1
to obtain the required inverse without introducing signed numbers. -/
theorem unit_modulus {b i l n : N h F} (bp : 0 < b)
    (div : ∀ x, x < n → ∃ t, b = (x + 1) * t) (il : i < l) (ln : l < n) :
    UnitAt (modulus b i) (modulus b l) := by
  obtain ⟨k,rfl⟩ := (lt_iff ..).mp il
  have kn : k < n := lt_trans (lt_of_lt_of_le ((lt_succ k k).mpr le_rfl)
    (show succ k ≤ i + succ k from le_add_self)) ln
  obtain ⟨t,bt⟩ := div k kn
  let l := i + succ k
  let u := (l+1)*(l+1)*t
  let v := (l+1)*(i+1)*t+1
  let w := (l+1)*b
  have aux : modulus b i * u + 1 = (w + 1) * v := by
    dsimp [modulus,u,v,w,l]
    rw [bt,succ_eq]
    grind
  have wp : 0 < w := lt_of_lt_of_le bp (le_mul_of_one_le_left zero_le le_add_self)
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one le_add_self
  obtain ⟨q,eq⟩ := (lt_iff ..).mp (mul_pos vp wp)
  rw [zero_add,succ_eq] at eq
  refine ⟨u*w,q,?_⟩
  change modulus b i * (u*w) = 1 + (w+1)*q
  apply cancel (c := w)
  rw [← mul_assoc,← add_one_mul,aux,mul_assoc,← eq]
  grind

def Code (r : N h F → N h F → Prop) (n b k : N h F) : Prop :=
  ¬n < k → ∃ a d,
    (∀ i, i < k → ∃ v, d = modulus b i * v) ∧
    (∀ l, ¬l < k → l < n → UnitAt d (modulus b l)) ∧
    (∀ i y, i < k → r i y → ∃ q, a = y + modulus b i * q)

variable {r : N h F → N h F → Prop} {n b : N h F}

theorem code_zero : Code r n b 0 := by
  intro _
  exact ⟨0,1,fun _ hi => (not_lt_of_ge zero_le hi).elim,
    fun _ _ _ => ⟨1,0,by simp⟩,fun _ _ hi => (not_lt_of_ge zero_le hi).elim⟩

theorem code_step (bp : 0 < b) (div : ∀ x, x < n → ∃ t, b = (x+1)*t)
    (single : ∀ i y z, r i y → r i z → y = z)
    (k : N h F) (ih : Code r n b k) : Code r n b (succ k) := by
  intro le
  have kn := (succ_le ..).mp (le_of_not_gt le)
  obtain ⟨a,d,dvd,inv,prev⟩ := ih (not_lt_of_ge kn.le)
  obtain ⟨u,v,hu⟩ := inv k (lt_irrefl _) kn
  obtain ⟨y,hy⟩ : ∃ y, ∀ z, r k z → z = y := by
    by_cases ex : ∃ z, r k z
    · obtain ⟨z,hz⟩ := ex
      exact ⟨z, fun w hw => single k w z hw hz⟩
    · exact ⟨0, fun w hw => (ex ⟨w,hw⟩).elim⟩
  let t := y + a*((k+1)*b)
  refine ⟨a + d*u*t,d*modulus b k,?_,?_,?_⟩
  · intro i hi
    rcases (lt_succ ..).mp hi with lt|rfl
    · obtain ⟨w,e⟩ := dvd _ lt
      exact ⟨w*modulus b k,by rw [e,mul_assoc]⟩
    · exact ⟨d,mul_comm ..⟩
  · intro l hl ln
    have kl := (succ_le ..).mp (le_of_not_gt hl)
    exact (inv l (not_lt_of_ge kl.le) ln).mul (unit_modulus bp div kl ln)
  · intro i z hi hz
    rcases (lt_succ ..).mp hi with lt|rfl
    · obtain ⟨q,hq⟩ := prev _ _ lt hz
      obtain ⟨w,e⟩ := dvd _ lt
      exact ⟨q+w*u*t,by rw [e,hq]; grind⟩
    · refine ⟨a+v*t,?_⟩
      rw [hy _ hz,hu]
      dsimp [t,modulus]
      grind

end WA0Beeper.Arithmetic.Model.Beta
