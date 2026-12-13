import WA0Beeper.Tape
namespace WA0Beeper
open Tape

theorem bits_add (b : Bool) (a : Nat) (n : Nat) (t : Side) :
    bits b (a+n) t = bits b n (bits b a t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (push b) ih

theorem zeros_blank (n : Nat) : zeros n blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg O ih).trans push_blank

def Fpoint (a m : Nat) (rest : Side) := L .F (O (ones a blank)) (ones m rest)

private theorem copyLoop (s a m u : Nat) (tail : Side) :
    Path (R .K (ones s (O (ones a blank))) (O (ones m (O (ones u tail))))) 0
      (Fpoint (a+s) (m+1) (O (ones (u+s) tail))) := by
  induction s generalizing a u with
  | zero => exact copyEnd a m u tail
  | succ s ih =>
    have h := copyPass a m s u tail
    simp only [ones, I, bits_in] at h
    have scan := scanK s (O (ones (a+1) blank)) (O (ones m (O (ones (u+1) tail))))
    have p := h.trans (scan.trans (ih (a+1) (u+1)))
    rw [show a+(s+1)=(a+1)+s by omega, show u+(s+1)=(u+1)+s by omega]
    exact p

theorem seeded (s m : Nat) (tail : Side) :
    Path (L .N (ones s blank) (O (ones m (O tail)))) 0
      (Fpoint (s+1) (m+1) (O (ones s tail))) := by
  have h := seed 0 m s 0 tail
  simp only [ones, bits, push_blank] at h
  have p := h.trans ((scanK s (O (I blank)) (O (ones m (O tail)))).trans
    (copyLoop s 1 m 0 tail))
  simpa [Nat.one_add] using p

theorem lastCopy (s m : Nat) :
    Path (L .K (ones (s+1) blank) (O (ones m blank))) 0
      (Fpoint (s+1) (m+1) (O (ones (s+1) blank))) := by
  have p := copyLoop (s+1) 0 m 0 blank
  simp only [Nat.zero_add] at p
  simp only [show ones 0 blank = blank from rfl, O, push_blank] at p
  exact (singleL .K true (ones s blank) (O (ones m blank))).trans p

theorem transferAll (a r : Nat) :
    Path (Fpoint a 1 (O (ones r blank))) 0 (Fpoint (a+2*r) 1 blank) := by
  induction r generalizing a with
  | zero => simpa [Fpoint, ones, bits, O] using Path.refl (Fpoint a 1 blank)
  | succ r ih =>
    have h := transfer a r
    have z := seed (a+1) 0 0 r blank
    simp only [ones,I,bits_in] at z
    have p := h.trans (z.trans (copyEnd (a+2) 0 r blank))
    have result := p.trans (ih (a+2))
    rw [show a+2*(r+1)=(a+2)+2*r by omega]
    exact result

/-- A zero result on a spare of length N−1 constructs the next fresh trial at 3N. -/
def fresh (N : Nat) := Fpoint (N-1) (N-1) (O (ones (N-1) blank))

theorem prepare (s : Nat) :
    Path (R .T blank (ones (s+3) blank)) 0 (fresh (3*(s+4))) := by
  let a := (s+2)+2*(s+2)
  have h₁ := retryStart (s+1)
  have h₂ := lastCopy (s+1) 0
  simp only [show ones 0 blank = blank from rfl, O, push_blank] at h₂
  have h₃ := transferAll (s+2) (s+2)
  have h₄ := emptyTransfer a
  have h₅ := lastCopy (a+2) 1
  have h₆ := finalCopy (a+3) (a+3)
  have h₇ := lastCopy (a+4) (a+4)
  have p := h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))
  have size : 3*(s+4)-1=a+5 := by dsimp [a]; omega
  unfold fresh; rw [size]; exact p

end WA0Beeper
