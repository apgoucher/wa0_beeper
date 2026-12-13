import WA0Beeper.DoughertyJechCycle
import WA0Beeper.Arithmetic.TableCoding

/-!
# From returning powers to an internal arithmetic witness

We work in the number sort of a model, including when the first return
has a nonstandard index. Only the column K is an external natural number.
-/

set_option autoImplicit false

namespace WA0Beeper.DoughertyJech

open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)
open WA0Beeper.Arithmetic Arithmetic.Model

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
  {h : SatisfiesZFWA0 m j} {F : Numbers m I}

namespace InternalCycle.Powers

variable {B : Type*} (P : InternalCycle.Powers h F B)

private theorem mod_small {s n : N h F} (lt : n < s) : n % s = n :=
  (Model.rem_iff ..).mp ⟨Or.inr lt,0,zero_le,by rw [mul_zero,add_zero]⟩

private theorem mod_self {s : N h F} (pos : 0 < s) : s % s = 0 := by
  refine (Model.rem_iff ..).mp ⟨Or.inr pos,1,?_,by rw [mul_one,zero_add]⟩
  exact (Model.succ_le ..).mpr pos

private theorem mod_succ {s : N h F} (pos : 0 < s) (n : N h F) :
    Model.succ n % s = Model.succ (n % s) % s := by
  rcases ((Model.succ_le ..).mpr (Model.mod_lt n pos)).eq_or_lt with eq|lt
  · rw [eq,mod_self pos]
    refine (Model.rem_iff ..).mp ⟨.inr pos,Model.succ (n/s),Model.succ_mono (Model.div_le ..),?_⟩
    rw [zero_add,Model.mul_succ,add_comm,show s + s * (n/s) = Model.succ (n%s) + s * (n/s) by rw [eq],
      Model.succ_add,Model.mod_add_div]
  · rw [mod_small lt]
    refine (Model.rem_iff ..).mp ⟨.inr lt,n/s,le_trans (Model.div_le ..) (Model.le_succ _),?_⟩
    rw [Model.succ_add,Model.mod_add_div]

private theorem step_mod {s n : N h F} (pos : 0 < s) (stop : P.pow s = P.id) (lt : n < s) :
    P.pow (Model.succ n % s) = P.op (P.pow n) P.gen := by
  rw [← P.step]
  rcases ((Model.succ_le ..).mpr lt).eq_or_lt with eq|inside
  · rw [eq,mod_self pos,P.zero,stop]
  · rw [mod_small inside]

private theorem pow_num {s : N h F} (pos : 0 < s) (stop : P.pow s = P.id) (k : Nat) :
    P.pow ((show N h F from Number.numeral I k) % s) = P.pow (Number.numeral I k) := by
  induction k with
  | zero => exact congrArg P.pow (mod_small pos)
  | succ k ih =>
    let x : N h F := Number.numeral I k
    change P.pow (Model.succ x % s) = P.pow (Model.succ x)
    rw [mod_succ pos,P.step_mod pos stop (Model.mod_lt _ pos),P.step,ih]

private theorem column (K : Nat) (pos : 0 < K)
    (alive : (LDTerm.comb K).eval P.op P.gen ≠ P.id)
    (stop : (LDTerm.comb (K+1)).eval P.op P.gen = P.id) :
    P.op P.gen (P.pow (Number.numeral I K)) ≠ P.id := by
  have num (k : Nat) (pk : 0 < k) :
      ∃ u : LDTerm, u.depth < k ∧ u.eval P.op P.gen = P.pow (Number.numeral I k) := by
    induction k, pk using Nat.le_induction with
    | base =>
      refine ⟨.gen,by decide,?_⟩
      change P.gen = P.pow (Model.succ 0)
      rw [P.step,P.zero,P.left]
    | succ k _ ih =>
      obtain ⟨t,lt,e⟩ := ih
      refine ⟨.app t .gen,?_,?_⟩
      · change max t.depth 0 + 1 < k+1
        omega
      · change P.op _ P.gen = P.pow (Model.succ (Number.numeral I k))
        rw [e]
        exact (P.step (Number.numeral I k)).symm
  obtain ⟨u,lt,e⟩ := num K pos
  have fit : (LDTerm.app .gen u).depth ≤ K := by
    change max 0 u.depth + 1 ≤ K
    omega
  intro eq
  have abs := LDTerm.absorb P.ld P.gen _ K fit
  rw [LDTerm.eval, LDTerm.eval,e,eq,P.left,stop] at abs
  exact alive abs

/-- A return at any positive exponent suffices. The first return supplies
the table size. Uniqueness and closure make the graph a function, which
can be read by the model's β function. -/
theorem table
    (some : ∃ x, 0 < x ∧ P.pow x = P.id) (K : Nat) (pk : 0 < K)
    (alive : (LDTerm.comb K).eval P.op P.gen ≠ P.id)
    (high : (LDTerm.comb (K+1)).eval P.op P.gen = P.id) :
    ∃ c : InternalCode I, c.Valid (modelNumberSystem h F) ∧
      c.Nonzero (modelNumberSystem h F) K := by
  obtain ⟨s,pos,stop,first⟩ := P.first_return some
  have total (x : N h F) (lx : x < s) (y : N h F) (ly : y < s) :
      ∃! z, z < s ∧ P.op (P.pow x) (P.pow y) = P.pow z := by
    obtain ⟨z,lz,rel⟩ := P.closure pos stop x lx y ly
    exact ⟨z,⟨lz,rel⟩,fun w hw => P.unique stop first hw.1 lz (hw.2.symm.trans rel)⟩
  obtain ⟨a,b,read⟩ := Model.tableCoding h F s pos _ P.graph total
  let c := InternalCode.mk s a b
  let prod (x y : N h F) : N h F := c.entry (modelNumberSystem h F) x y
  have entry (x y : N h F) (lx : x < s) (ly : y < s) :
      prod x y < s ∧ P.op (P.pow x) (P.pow y) = P.pow (prod x y) := by
    obtain ⟨z,⟨lz,rel⟩,_⟩ := total x lx y ly
    have e : prod x y = z := read x lx y ly z lz rel
    rw [e]
    exact ⟨lz,rel⟩
  have one : P.pow (1 % s) = P.gen := by
    change P.pow (Model.succ 0 % s) = P.gen
    rw [P.step_mod pos stop pos,P.zero,P.left]
  refine ⟨c,⟨pos,?_,?_,?_⟩,?_⟩
  · exact fun x lx y ly => (entry x y lx ly).1
  · intro x lx y ly z lz
    obtain ⟨lxy,xy⟩ := entry x y lx ly
    obtain ⟨lxz,xz⟩ := entry x z lx lz
    obtain ⟨lyz,yz⟩ := entry y z ly lz
    obtain ⟨ll,left⟩ := entry _ _ lxy lxz
    obtain ⟨lr,right⟩ := entry _ _ lx lyz
    apply P.unique stop first ll lr
    rw [← left,← right,← xy,← xz,← yz,← P.ld]
  · intro x lx
    obtain ⟨bound,eq⟩ := entry x  _ lx (Model.mod_lt 1 pos)
    apply P.unique stop first (Model.mod_lt (Model.succ x) pos) bound
    rw [P.step_mod pos stop lx,← eq,one]
  · let k : N h F := Number.numeral I K
    change prod (1 % s) (k % s) ≠ 0
    intro zero
    have eq := (entry _ _ (Model.mod_lt 1 pos) (Model.mod_lt k pos)).2
    rw [one,zero,P.zero] at eq
    apply P.column K pk alive high
    rw [← P.pow_num pos stop]
    exact eq

end InternalCycle.Powers

end WA0Beeper.DoughertyJech
