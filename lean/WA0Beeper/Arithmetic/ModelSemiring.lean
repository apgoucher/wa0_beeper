import WA0Beeper.Arithmetic.ModelInduction

/-!
# Semiring laws for the internal naturals

Each induction below includes the bounded formula justifying it. The
terms use slot zero for the induction variable, followed by the fixed
parameters. No induction on an external representation is needed.
-/

namespace WA0Beeper.Arithmetic.Model
open YesMetaZFC.Logic FirstOrder LaverWA0 HereditaryModel
open Item1SchemaChallenge (sig)
open WA0Beeper.Choice (Numbers)

variable {V : Type} {m : V → V → Prop} {j : V → V} {I : Structure sig}
variable {h : SatisfiesZFWA0 m j} {F : Numbers m I}

theorem add_succ (a b : N h F) : a + succ b = succ (a+b) := F.asuc a b
theorem mul_succ (a b : N h F) : a * succ b = a*b + a := F.msuc a b

private theorem az (a : N h F) : a + 0 = a := F.az a
private theorem mz (a : N h F) : a * 0 = 0 := F.mz a

private abbrev x : Expr [ns,ns,ns] := here
private abbrev p : Expr [ns,ns,ns] := up here
private abbrev q : Expr [ns,ns,ns] := up (up here)

private theorem byDelta (a b : N h F) (φ : Delta [ns,ns,ns]) (P : N h F → Prop)
    (spec : ∀ z : N h F, φ.raw.satisfies (push (I := I) (push (push Env.empty b) a) z) ↔ P z)
    (base : P 0) (step : ∀ z, P z → P (succ z)) : ∀ z, P z :=
  inductDelta h F φ _ P spec base step

private theorem za (a : N h F) : 0 + a = a := by
  refine byDelta a a (.eq (add (num 0) x) x) (fun z => 0 + z = z)
    (fun _ => Iff.rfl) (az _) ?_ a
  intro z ih
  rw [add_succ, ih]

theorem succ_add (a b : N h F) : succ a + b = succ (a+b) := by
  refine byDelta a a (.eq (add (suc p) x) (suc (add p x))) (fun z => succ a + z = succ (a+z))
    (fun _ => Iff.rfl) ?_ ?_ b
  · rw [az, az]
  · intro z ih
    rw [add_succ, add_succ, ih]

private theorem ac (a b : N h F) : a + b = b + a := by
  refine byDelta a a (.eq (add p x) (add x p)) (fun z => a + z = z + a)
    (fun _ => Iff.rfl) ?_ ?_ b
  · rw [za, az]
  · intro z ih
    rw [add_succ, succ_add, ih]

private theorem aa (a b c : N h F) : a+b+c = a+(b+c) := by
  refine byDelta a b (.eq (add (add p q) x) (add p (add q x))) (fun z => a+b+z = a+(b+z))
    (fun _ => Iff.rfl) ?_ ?_ c
  · rw [az, az]
  · intro z ih
    rw [add_succ, add_succ, add_succ, ih]

theorem cancel {a b c : N h F} (e : a + c = b + c) : a = b := by
  refine byDelta a b (.imp (.eq (add p x) (add q x)) (.eq p q))
    (fun z => a + z = b + z → a = b) (fun _ => Iff.rfl) ?_ ?_ c e
  · rw [az, az]
    exact id
  · intro z ih
    rw [add_succ, add_succ]
    exact fun eq => ih (succ_inj eq)

theorem succ_eq (a : N h F) : succ a = a + 1 := by
  change succ a = a + succ 0
  rw [add_succ, az]

private theorem zm (a : N h F) : 0 * a = 0 := by
  refine byDelta a a (.eq (mul (num 0) x) (num 0)) (fun z => 0 * z = 0)
    (fun _ => Iff.rfl) (mz _) ?_ a
  intro z ih
  rw [mul_succ, az, ih]

theorem succ_mul (a b : N h F) : succ a * b = a*b + b := by
  refine byDelta a a (.eq (mul (suc p) x) (add (mul p x) x)) (fun z => succ a * z = a*z + z)
    (fun _ => Iff.rfl) ?_ ?_ b
  · rw [mz, mz, az]
  · intro z ih
    rw [mul_succ, mul_succ, ih, aa, aa, add_succ, add_succ, ac z a, add_succ, add_succ]

private theorem mc (a b : N h F) : a * b = b * a := by
  refine byDelta a a (.eq (mul p x) (mul x p)) (fun z => a*z = z*a)
    (fun _ => Iff.rfl) ?_ ?_ b
  · rw [zm, mz]
  · intro z ih
    rw [mul_succ, succ_mul, ih]

private theorem mo (a : N h F) : a * 1 = a := by
  change a * succ 0 = _
  rw [mul_succ, mz, za]

private theorem md (a b c : N h F) : a * (b+c) = a*b + a*c := by
  refine byDelta a b (.eq (mul p (add q x)) (add (mul p q) (mul p x)))
    (fun z => a * (b+z) = a*b + a*z) (fun _ => Iff.rfl) ?_ ?_ c
  · rw [az, mz, az]
  · intro z ih
    rw [add_succ, mul_succ, mul_succ, ih, aa]

private theorem ma (a b c : N h F) : a*b*c = a*(b*c) := by
  refine byDelta a b (.eq (mul (mul p q) x) (mul p (mul q x))) (fun z => a*b*z = a*(b*z))
    (fun _ => Iff.rfl) ?_ ?_ c
  · rw [mz, mz, mz]
  · intro z ih
    rw [mul_succ, mul_succ, ih, md]

instance : CommSemiring (N h F) where
  add_assoc := aa
  add_comm := ac
  zero_add := za
  add_zero := az
  nsmul := nsmulRec
  mul_assoc := ma
  mul_comm := mc
  zero_mul := zm
  mul_zero := mz
  mul_one := mo
  one_mul a := (mc _ _).trans (mo a)
  left_distrib := md
  right_distrib a b c := by rw [mc _ c, md, mc c a, mc c b]

end WA0Beeper.Arithmetic.Model
