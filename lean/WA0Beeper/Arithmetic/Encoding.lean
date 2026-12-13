import WA0Beeper.Arithmetic.Witness
import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Coding a finite Laver table by three naturals

The first parameter is the size. The other two give a Gödel β code for
the entries read row by row. The reader uses just addition, multiplication
and remainder, so its graph has a bounded arithmetic definition.
-/

namespace WA0Beeper.Arithmetic

structure Code where
  size : Nat
  a : Nat
  b : Nat

namespace Code

variable (c : Code)

def entry (x y : Nat) : Nat := c.a % ((c.size * x + y + 1) * c.b + 1)

def Closed : Prop := ∀ x < c.size, ∀ y < c.size, c.entry x y < c.size
def LD : Prop := ∀ x < c.size, ∀ y < c.size, ∀ z < c.size,
  c.entry (c.entry x y) (c.entry x z) = c.entry x (c.entry y z)
def RightOne : Prop := ∀ x < c.size, (x + 1) % c.size = c.entry x (1 % c.size)
def Valid : Prop := 0 < c.size ∧ c.Closed ∧ c.LD ∧ c.RightOne
def Nonzero (K : Nat) : Prop := c.entry (1 % c.size) (K % c.size) ≠ 0

def table (h : c.Valid) : FiniteTable c.size where
  positive := h.1
  op x y := ⟨c.entry x y, h.2.1 x x.isLt y y.isLt⟩
  left_distrib x y z := Fin.ext (h.2.2.1 x x.isLt y y.isLt z z.isLt).symm
  right_one x := Fin.ext (h.2.2.2 x x.isLt).symm

theorem witness {K : Nat} (h : c.Valid) (hn : c.Nonzero K) : TableWitness K :=
  ⟨_, c.table h, hn⟩

variable {s : Nat} (T : FiniteTable s)

/-- Encode all s² entries, including those in the zeroth row and column. -/
private def rows : List Nat :=
  List.ofFn (fun i : Fin (s * s) => T.mul (i.val / s) (i.val % s))

def encode : Code :=
  let fields := (Nat.unbeta (rows T)).unpair
  ⟨s, fields.1, fields.2⟩

theorem encode_entry (x y : Nat) (hx : x < s) (hy : y < s) :
    (encode T).entry x y = T.mul x y := by
  have index : s * x + y < s * s := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left s (show x + 1 ≤ s from hx))
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left hy _
  let i : Fin (rows T).length := ⟨s * x + y, by simpa only [rows, List.length_ofFn] using index⟩
  change Nat.beta (Nat.unbeta (rows T)) i.val = _
  rw [Nat.beta_unbeta_coe]
  change (rows T)[s * x + y]'(i.isLt) = _
  simp only [rows, List.getElem_ofFn]
  rw [Nat.add_comm (s*x), Nat.add_mul_div_left _ _ T.positive, Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem encode_valid : (encode T).Valid := by
  refine ⟨T.positive, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [encode_entry T x y hx hy]
    exact T.mul_lt ..
  · intro x hx y hy z hz
    rw [encode_entry T x y hx hy, encode_entry T x z hx hz, encode_entry T y z hy hz,
      encode_entry T _ _ (T.mul_lt ..) (T.mul_lt ..), encode_entry T x _ hx (T.mul_lt ..),
      T.mul_distrib x y z]
  · intro x hx
    change (x + 1) % s = (encode T).entry x (1 % s)
    rw [encode_entry T x _ hx (Nat.mod_lt _ T.positive), T.mul_mod_right, T.mul_one]

theorem encode_nonzero {K : Nat} (h : T.mul 1 K ≠ 0) : (encode T).Nonzero K := by
  change (encode T).entry (1 % s) (K % s) ≠ 0
  rw [encode_entry T _ _ (Nat.mod_lt _ T.positive) (Nat.mod_lt _ T.positive),
    T.mul_mod_left, T.mul_mod_right]
  exact h

theorem exists_iff (K : Nat) : (∃ c : Code, c.Valid ∧ c.Nonzero K) ↔ TableWitness K := by
  constructor
  · rintro ⟨c,h,hn⟩
    exact c.witness h hn
  · rintro ⟨s,T,h⟩
    exact ⟨encode T, encode_valid T, encode_nonzero T h⟩

end Code

end WA0Beeper.Arithmetic
