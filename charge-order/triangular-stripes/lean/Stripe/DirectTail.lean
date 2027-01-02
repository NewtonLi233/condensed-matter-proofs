import Stripe.DirectPowers

/-!
# A geometric majorant, uniform in 0 ≤ q ≤ 1/3

The terms from d = n+4 have quadratic size at most
q^3 (15/128) (1/16)^n. Their sum costs at most q^3/8.
-/
noncomputable section
namespace Stripe.Direct
open Finset

def derivShell (q : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range (d+1), q ^ (shellQ i (d-i)) * derivH i (d-i)

def slope (q : ℝ) : ℝ := (∑' d, derivShell q d) / 2

def major (q : ℝ) (n : ℕ) : ℝ := (q^3 * (15/128)) * (1/16)^n

private def factor (n : ℕ) : ℝ := (n+4 : ℝ)^2 * (2*4^(n+4))/18
private def wt (q : ℝ) (n : ℕ) : ℝ := (n+5:ℝ) * (q^(12+6*n) * factor n)

private theorem shellQ_lower {n i j : ℕ} (h : i+j=n+4) :
    12+6*n ≤ shellQ i j := by
  have hq : 6*(i+j) ≤ shellQ i j + 12 := by
    unfold shellQ
    have h' : 6*((i:ℤ)+j) ≤ (i:ℤ)^2+i*(j:ℤ)+j^2+12 := by
      nlinarith [sq_nonneg ((i:ℤ) - j), sq_nonneg ((i:ℤ)+j-4)]
    exact_mod_cast h'
  omega

variable {q : ℝ}

private theorem wt_step (hq : 0 ≤ q) (hs : q ≤ 1/3) (n : ℕ) :
    wt q (n+1) ≤ wt q n * (1/16) := by
  have hh : q^6 ≤ (1/729:ℝ) := by
    exact (pow_le_pow_left₀ hq hs 6).trans (by norm_num)
  have he : q^(12+6*(n+1)) = q^(12+6*n)*q^6 := by
    rw [← pow_add]
    congr 1
  have he' : (4:ℝ)^(n+1+4) = 4^(n+4)*4 := by
    rw [← pow_succ]
  unfold wt factor
  rw [he,he']
  push_cast
  calc
    _ ≤ (2*((n:ℝ)+5)) * ((q^(12+6*n)*(1/729)) *
        ((2*((n:ℝ)+4))^2 * (2*(4^(n+4)*4))/18)) := by
          gcongr <;> linarith [show (0:ℝ) ≤ n by positivity]
    _ = ((n:ℝ)+5) * (q^(12+6*n) * (((n:ℝ)+4)^2 * (2*4^(n+4))/18)) * (32/729) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

private theorem wt_le_major (hq : 0 ≤ q) (hs : q ≤ 1/3) (n : ℕ) :
    wt q n ≤ major q n := by
  induction n with
  | zero =>
    have h9 : q^9 ≤ (1/19683:ℝ) :=
      (pow_le_pow_left₀ hq hs 9).trans (by norm_num)
    norm_num [wt, factor, major]
    linarith [mul_le_mul_of_nonneg_left h9 (pow_nonneg hq 3), pow_nonneg hq 3]
  | succ n ih =>
    refine (wt_step hq hs n).trans ?_
    rw [major, pow_succ (1/16:ℝ) n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

theorem summable_major (q : ℝ) : Summable (major q) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).mul_left _

theorem tsum_major (q : ℝ) : (∑' n, major q n) = q^3/8 := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  unfold major
  rw [h.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private theorem grouped_bound (hq : 0 ≤ q) (hs : q ≤ 1/3)
    (n : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (F : ℕ → ℕ → ℝ)
    (hf : ∀ i j, i+j=n+4 → |F i j| ≤ factor n * Y) :
    |∑ i ∈ range (n+4+1), q^shellQ i (n+4-i) * F i (n+4-i)| ≤ major q n * Y := by
  calc
    _ ≤ ∑ i ∈ range (n+4+1), |q^shellQ i (n+4-i) * F i (n+4-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range (n+4+1), q^(12+6*n) * (factor n * Y) := by
      refine sum_le_sum (fun i hi => ?_)
      have h : i+(n+4-i) = n+4 := by rw [mem_range] at hi; omega
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq _)]
      exact mul_le_mul (pow_le_pow_of_le_one hq (by linarith) (shellQ_lower h))
        (hf _ _ h) (abs_nonneg _) (pow_nonneg hq _)
    _ = wt q n * Y := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold wt
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (wt_le_major hq hs n) hY

theorem shell_tail (hq : 0 ≤ q) (hs : q ≤ 1/3) {z : ℂ} (hz : ‖z‖ ≤ 3) (n : ℕ) :
    |shell q z (n+4)| ≤ major q n * 2 := by
  apply grouped_bound hq hs n 2 (by norm_num) (fun i j => (H z i j).re)
  intro i j h
  refine (Complex.abs_re_le_norm _).trans ((bound_H hz i j).value.trans ?_)
  rw [h]
  unfold factor
  have hh : (9:ℝ) ≤ (n+4:ℝ)^2 := by nlinarith [show (0:ℝ) ≤ n by positivity]
  linarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2*4^(n+4) by positivity)]

theorem deriv_tail (hq : 0 ≤ q) (hs : q ≤ 1/3) (n : ℕ) :
    |derivShell q (n+4)| ≤ major q n * 2 := by
  apply grouped_bound hq hs n 2 (by norm_num) derivH
  intro i j h
  refine (bound_H (by norm_num : ‖(0:ℂ)‖ ≤ 3) i j).slope.trans ?_
  rw [h,Nat.cast_add,Nat.cast_ofNat]
  unfold factor
  have hh : 3*((n:ℝ)+4) ≤ (n+4:ℝ)^2 := by nlinarith [show (0:ℝ) ≤ n by positivity]
  linarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2*4^(n+4) by positivity)]

theorem error_tail (hq : 0 ≤ q) (hs : q ≤ 1/3) {z : ℂ} (hz : ‖z‖ ≤ 3) (n : ℕ) :
    |shell q z (n+4) - shell q (-1) (n+4) - derivShell q (n+4)*(z.re+1)|
      ≤ major q n * ‖z+1‖^2 := by
  let F := fun i j => (H z i j).re - (H (-1) i j).re - derivH i j*(z.re+1)
  have h := grouped_bound hq hs n _ (sq_nonneg ‖z+1‖) F (by
    intro i j hi
    unfold F
    rw [H_center]
    have he := (bound_H hz i j).err
    rw [hi,Nat.cast_add,Nat.cast_ofNat] at he
    exact he)
  simp only [F,mul_sub,sum_sub_distrib, ← mul_assoc,← sum_mul] at h
  exact h

end Stripe.Direct
