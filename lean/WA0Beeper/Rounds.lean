import WA0Beeper.Evaluator
namespace WA0Beeper
open Backward Tape

private theorem even_product {n : Nat} (h : 2 ∣ n) (x : Nat) : 2 ∣ mul x n := by
  apply Nat.dvd_of_mod_eq_zero
  have pr := mul_projects 1 x n
  have z : neg 1 n = 0 := (neg_eq_zero_iff ..).2 (Nat.mod_eq_zero_of_dvd h)
  simpa only [finite,z,(tables 1).mul_zero,neg_zero] using pr

def spare (M x : Nat) := active x (ones (M-1) blank)

theorem fresh_result (M : Nat) (hm : 4 ≤ M) :
    Path (fresh M) 0 (spare M (trial M)) := by
  have h := enterF (M-3) (M-4) (ones (M-1) blank)
  rw [show M-3+2=M-1 by omega,show M-4+3=M-1 by omega,show M-4+4=M by omega] at h
  have done := evaluateCounter (M-3) M (by omega) (ones (M-2) blank)
  rw [show M-3+1=M-2 by omega] at done
  unfold fresh spare trial
  rw [show M-1=M-2+1 by omega] at h ⊢
  exact h.trans done

private theorem spare_count (M a : Nat) (hm : 4 ≤ M) :
    Path (spare M (a+1)) 0 (counter a (M-2) (O blank)) := by
  have h := enterCounter a (M-3) blank
  rw [show M-3+2=M-1 by omega,show M-3+1=M-2 by omega] at h
  simpa only [spare,O,push_blank] using h

private theorem zero_retry (M : Nat) (hm : 4 ≤ M) :
    Path (spare M 0) 0 (fresh (3*M)) := by
  have h := prepare (M-4)
  rw [show M-4+3=M-1 by omega,show M-4+4=M by omega] at h
  exact h

/-- At the end of the count, W is the next power strictly above M−2. -/
def width (M : Nat) := 2^((M-2).log2+1)
def nextSize (M : Nat) := countI (M-2)+4

private theorem width_eq (M : Nat) : width M = 2*band (M-2) := by
  simp [width,band,Nat.pow_succ,Nat.mul_comm]

private theorem spare_bounds {M : Nat} (hm : 4≤M) (even : 2 ∣ M) :
    M ≤ width M ∧ nextSize M + width M = 2*M ∧
    countJ (M-2) = width M - M + 1 ∧ 4≤nextSize M ∧ 2 ∣ nextSize M := by
  have bounds := band_range (show 0<M-2 by omega)
  rw [width_eq]
  unfold nextSize countI countJ
  omega

/-- For a nonempty last result one burst emits at least two beeps. If the
spare does not have power-of-two size, its new size is strictly smaller. -/
private theorem burst {M x : Nat} (hm : 4≤M) (em : 2 ∣ M)
    (hx : 0<x) (ex : 2 ∣ x) :
    ∃ b y, 0<b ∧ 2 ∣ y ∧ (width M=M → y=0) ∧
      Path (spare M x) b (spare (nextSize M) y) := by
  obtain ⟨mw,_,jval,_,_⟩ := spare_bounds hm em
  let i := countI (M-2)
  obtain ⟨a,ha⟩ : ∃ a, x=a+2 := ⟨x-2,by omega⟩
  subst x
  have h := spare_count M (a+1) hm
  by_cases eqw : width M=M
  · have j1 : countJ (M-2)=1 := by omega
    have k := beepReset a i
    simp only [O,zeros_blank,push_blank] at k
    have shape : I (ones i (I (I blank))) = ones (nextSize M-1) blank := by
      rw [show nextSize M-1=i+3 by unfold nextSize; omega]
      simp only [I,ones,bits_in,bits]
    rw [shape] at k
    unfold counter at h; rw [j1] at h
    exact ⟨2+i,0,by omega,Nat.dvd_zero _,fun _ => rfl,by have res := h.trans k; simp only [Nat.zero_add] at res; exact res⟩
  · let j := countJ (M-2)-2
    have ej : 2 ∣ width M := by rw [width_eq]; exact Nat.dvd_mul_right ..
    have j2 : countJ (M-2)=j+2 := by dsimp [j]; omega
    have jpos : 1 ≤ j := by dsimp [j]; omega
    have k := beepPush a i j
    have shape : I (ones i (I (I blank))) = ones (nextSize M-1) blank := by
      rw [show nextSize M-1=i+3 by unfold nextSize; omega]
      simp only [I,ones,bits_in,bits]
    rw [shape] at k
    unfold counter at h; rw [j2] at h
    let tail := ones (nextSize M-1) blank
    have cp := seeded (a+1) (j+1) (O tail)
    have enter := enterF a (j-1) (ones (a+1) (O tail))
    rw [show j-1+3=j+2 by omega,show j-1+4=j+3 by omega] at enter
    let n := j+3
    let d := ceiling n
    obtain ⟨lo,hi⟩ := ceiling_spec (show 0<n by dsimp [n]; omega)
    let big := (max (a+1) (2^d)).log2+1
    have bigFit : max (a+1) (2^d) < 2^big := Nat.lt_log2_self
    let pad := 2^big-2^d
    have wrap : mul (a+1) (2^d+pad)=0 := by
      rw [show 2^d+pad=2^big by dsimp [pad]; omega]
      exact power_zero (by omega) (by omega)
    have inner := evalWindow a n d pad lo hi wrap (ones a (O tail))
    let z := mul (a+1) (n+pad)
    have lt : z < a+1 := mul_lt_left (by omega) _
    obtain ⟨rr,hr⟩ : ∃ rr, tail=I rr := ⟨ones (nextSize M-2) blank, by
      dsimp [tail]; rw [show nextSize M-1=nextSize M-2+1 by unfold nextSize; omega]; rfl⟩
    have outer : Path (active z (ones (a+1) (O tail))) 0 (active (mul z a) tail) := by
      rw [hr]
      cases hz : z with
      | zero => rw [mul_zero_left]; exact eatZero a rr
      | succ v =>
        have start := enterCounter v (a-1) (I rr)
        rw [show a-1+2=a+1 by omega,show a-1+1=a by omega] at start
        exact start.trans (evaluateCounter v a (by omega) rr)
    exact ⟨2+i,mul z a,by omega,even_product (by omega) _,fun he => False.elim (eqw he),
      by have res := h.trans (k.trans (cp.trans (enter.trans (inner.trans outer)))); simp only [Nat.zero_add,Nat.add_zero] at res; exact res⟩


private theorem size_gain {M k : Nat} (hm : 4≤M) (em : 2 ∣ M) (more : M < width M)
    (div : 2^k ∣ M) : 2^(k+1) ∣ nextSize M := by
  have mk := Nat.le_of_dvd (by omega : 0<M) div
  have lt : k < (M-2).log2+1 := by
    apply Nat.lt_of_not_ge
    intro le
    have h := Nat.pow_le_pow_right (n:=2) (by decide) le
    change M < 2^((M-2).log2+1) at more
    omega
  have wd : 2^(k+1) ∣ width M := Nat.pow_dvd_pow 2 lt
  have total := (spare_bounds hm em).2.1
  have dv : 2^(k+1) ∣ nextSize M+width M := by
    rw [total,Nat.pow_succ,Nat.mul_comm 2 M]
    exact Nat.mul_dvd_mul_right div 2
  exact (Nat.dvd_add_iff_left wd).mpr dv

/-- Finish all the bursts from the current result. Each nonfinal burst
reduces M. Throughout the sequence every binary divisor is retained. -/
private theorem finish {M x k : Nat} (hm : 4≤M) (em : 2 ∣ M) (ex : 2 ∣ x)
    (div : 2^k ∣ M) : ∃ K b, 4≤K ∧ 2 ∣ K ∧ 2^k ∣ K ∧ Path (spare M x) b (fresh K) := by
  by_cases zx : x=0
  · subst x
    exact ⟨3*M,0,by omega,Nat.dvd_mul_left_of_dvd em _,Nat.dvd_mul_left_of_dvd div _,zero_retry M hm⟩
  obtain ⟨b,y,_,ey,reset,p⟩ := burst hm em (by omega : 0<x) ex
  obtain ⟨mw,total,_,mn,en⟩ := spare_bounds hm em
  by_cases eqw : width M=M
  · rw [reset eqw,show nextSize M=M by omega] at p
    exact ⟨3*M,b,by omega,Nat.dvd_mul_left_of_dvd em _,Nat.dvd_mul_left_of_dvd div _,
      p.trans (zero_retry M hm)⟩
  · obtain ⟨K,c,hK,eK,dK,q⟩ := finish mn en ey
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ k)) (size_gain hm em (by omega) div))
    exact ⟨K,b+c,hK,eK,dK,p.trans q⟩
termination_by M
decreasing_by omega

theorem retry {M : Nat} (hm : 4≤M) (z : trial M = 0) :
    ∃ t, 0<t ∧ run t (fresh M) = (0,fresh (3*M)) := by
  have h := fresh_result M hm
  rw [z] at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := zero_retry M hm
  have pos : 0<t := by
    cases t with
    | zero => have bad := congrArg (fun r : Nat × Cfg => r.2.q) ht; contradiction
    | succ => omega
  exact ⟨t+u,by omega,by simp [Path.run_add,ht,hu]⟩

theorem success {M k : Nat} (hm : 4≤M) (em : 2 ∣ M) (div : 2^k ∣ M) (z : trial M ≠ 0) :
    ∃ K b, 4≤K ∧ 2 ∣ K ∧ 2^(k+1) ∣ K ∧ 0<b ∧ Path (fresh M) b (fresh K) := by
  have ex : 2 ∣ trial M := even_product em _
  obtain ⟨b,y,bp,ey,_,p⟩ := burst hm em (Nat.pos_of_ne_zero z) ex
  obtain ⟨mw,_,_,mn,en⟩ := spare_bounds hm em
  have more : M<width M := by
    apply Nat.lt_of_le_of_ne mw
    intro eqw
    apply z
    unfold trial
    conv => lhs; arg 2; rw [eqw]
    exact power_zero (by omega) (show M-2≤width M by omega)
  obtain ⟨K,c,hK,eK,dK,q⟩ := finish mn en ey (size_gain hm em more div)
  exact ⟨K,b+c,hK,eK,dK,by omega,by simpa only [Nat.zero_add] using (fresh_result M hm).trans (p.trans q)⟩

end WA0Beeper
