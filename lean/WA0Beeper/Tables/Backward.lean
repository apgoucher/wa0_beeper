-- Adapted from hzyhhzy/laver-table-results, BackwardTables.lean.
import WA0Beeper.Tables.Canonical
namespace WA0Beeper.Backward
open WA0Beeper.FiniteTable
def neg (d x : Nat) : Nat := if x%2^d=0 then 0 else 2^d-x%2^d

theorem neg_lt (d x : Nat) : neg d x<2^d := by
  have p := Nat.two_pow_pos d
  unfold neg; split <;> omega

theorem neg_zero (d : Nat) : neg d 0=0 := by simp [neg]

theorem neg_small {d x : Nat} (pos : 0<x) (small : x<2^d) : neg d x=2^d-x := by
  simp [neg,Nat.mod_eq_of_lt small,Nat.ne_of_gt pos]

theorem neg_neg (d x : Nat) : neg d (neg d x)=x%2^d := by
  by_cases z : x%2^d=0
  · simp [neg,z]
  · have r := Nat.mod_lt x (Nat.two_pow_pos d)
    have n : neg d x=2^d-x%2^d := if_neg z
    have nz : 0<neg d x := by omega
    rw [neg_small nz (neg_lt d x),n]; omega

theorem neg_is_inverse (d x : Nat) : (x+neg d x)%2^d=0 := by
  rw [Nat.add_mod,Nat.mod_eq_of_lt (neg_lt d x)]
  by_cases eqv : x%2^d=0
  · rw [show neg d x=0 from if_pos eqv,eqv,Nat.zero_add,Nat.zero_mod]
  · have small := Nat.mod_lt x (Nat.two_pow_pos d)
    rw [show neg d x=2^d-x%2^d from if_neg eqv,show x%2^d+(2^d-x%2^d)=2^d by omega,Nat.mod_self]

theorem unique_inverse {d x y : Nat} (fit : y<2^d) (sum : (x+y)%2^d=0) : y=neg d x := by
  have adjust := Nat.mod_add_mod_eq (a:=x) (b:=y) (c:=2^d)
  rw [Nat.mod_eq_of_lt fit,sum,Nat.zero_add] at adjust
  have xx := Nat.mod_lt x (Nat.two_pow_pos d)
  unfold neg
  split <;> split at adjust <;> omega

theorem neg_project {s d : Nat} (within : s≤d) (x : Nat) : neg d x%2^s=neg s x := by
  apply unique_inverse (Nat.mod_lt _ (Nat.two_pow_pos s))
  rw [Nat.add_mod_mod,← Nat.mod_mod_of_dvd (x+neg d x) (Nat.pow_dvd_pow 2 within),
    neg_is_inverse,Nat.zero_mod]

def finite (d x y : Nat) := neg d ((tables d).mul (neg d x) (neg d y))

theorem finite_zero_left (d y : Nat) : finite d 0 y=y%2^d := by
  rw [finite,neg_zero,(tables _).zero_mul,Nat.mod_eq_of_lt (neg_lt ..),neg_neg]

theorem finite_projects {s d : Nat} (within : s≤d) (x y : Nat) :
    finite d x y%2^s=finite s x y := by
  have modNeg (a : Nat) : neg s a=neg s (a%2^s) := by simp only [neg,Nat.mod_mod]
  rw [finite,neg_project within,modNeg, (tables d).projection (tables s) (Nat.pow_dvd_pow 2 within)]
  unfold finite
  rw [← (tables s).mul_mod_left (neg d x),← (tables s).mul_mod_right _ (neg d y),
    neg_project within,neg_project within]

/-- A nonzero left argument bounds its entire row independently of the
ambient degree. This is what permits a union of ordinary finite sets. -/
theorem finite_below_left {d x : Nat} (pos : 0<x) (fit : x<2^d) (y : Nat) : finite d x y<x := by
  let a := neg d x
  let b := (tables d).mul a (neg d y)
  have below : b<2^d := (tables d).mul_lt ..
  have grow := (tables d).row_grows a (neg d y) (neg_lt ..)
  change b=0 ∨ a<b at grow
  change neg d b<x
  rcases grow with z|gt
  · rw [z,neg_zero]; exact pos
  · have av : a=2^d-x := neg_small pos fit
    rw [neg_small (by omega : 0<b) below]; omega

theorem finite_stable {s d x : Nat} (within : s≤d) (pos : 0<x) (fit : x<2^s) (y : Nat) :
    finite d x y=finite s x y := by
  have large := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) within)
  have less := Nat.lt_trans (finite_below_left pos large y) fit
  exact (Nat.mod_eq_of_lt less).symm.trans (finite_projects within x y)

/-- Row zero is the identity; for every positive left argument even an
arbitrarily large right argument can be read in the same finite table. -/
def mul (x y : Nat) : Nat := if x=0 then y else finite (x.log2+1) x y

theorem at_degree {d x : Nat} (pos : 0<x) (fit : x<2^d) (y : Nat) : mul x y=finite d x y := by
  rw [mul,if_neg (Nat.ne_of_gt pos)]
  have minimal : x.log2<d := (Nat.log2_lt (by omega)).mpr fit
  exact (finite_stable minimal pos (Nat.lt_log2_self (n:=x)) y).symm

theorem mul_projects (d x y : Nat) : mul x y%2^d=finite d x y := by
  by_cases zero : x=0
  · subst x; rw [mul,if_pos rfl,finite_zero_left]
  · let h := max d (x.log2+1)
    have fit : x<2^h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=x))
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
    rw [at_degree (Nat.pos_of_ne_zero zero) fit,finite_projects (Nat.le_max_left ..)]

theorem mul_zero_left (y : Nat) : mul 0 y=y := by simp [mul]

theorem mul_lt_left {x : Nat} (pos : 0<x) (y : Nat) : mul x y<x := by
  rw [at_degree pos (Nat.lt_log2_self (n:=x))]
  exact finite_below_left pos (Nat.lt_log2_self (n:=x)) y

theorem neg_eq_zero_iff (d x : Nat) : neg d x=0 ↔ x%2^d=0 := by
  have fit := Nat.mod_lt x (Nat.two_pow_pos d)
  unfold neg
  split <;> omega

theorem neg_mul (d x y : Nat) : neg d (mul x y)=(tables d).mul (neg d x) (neg d y) := by
  have same : neg d (mul x y)=neg d (mul x y%2^d) := by simp only [neg,Nat.mod_mod]
  rw [same,mul_projects,finite,neg_neg,Nat.mod_eq_of_lt ((tables d).mul_lt ..)]

theorem negate_succ (d x : Nat) : (neg d (x+1)+1)%2^d=neg d x := by
  apply unique_inverse (Nat.mod_lt _ (Nat.two_pow_pos d))
  rw [Nat.add_mod_mod,show x+(neg d (x+1)+1)=x+1+neg d (x+1) by omega,neg_is_inverse]

theorem eq_of_neg_all {x y : Nat} (same : ∀ d, neg d x=neg d y) : x=y := by
  let d := (max x y).log2+1
  have bound : max x y<2^d := Nat.lt_log2_self
  have pr := congrArg (neg d) (same d)
  change neg d (neg d x)=neg d (neg d y) at pr
  rwa [neg_neg,neg_neg,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left ..) bound),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right ..) bound)] at pr

end WA0Beeper.Backward
