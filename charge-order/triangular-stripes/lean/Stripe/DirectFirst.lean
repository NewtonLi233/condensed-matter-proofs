import Stripe.DirectTail

/-!
# The first four shells

Write z=p+is, X=p+1. Through d=3 the remainder after the affine
term is explicit. Its two diagonal coefficients are at least q^3/4
on the disk |z| ≤ 3, leaving a factor two beyond the estimated tail.
-/
noncomputable section
namespace Stripe.Direct
open Finset

def remShell (q : ℝ) (z : ℂ) (d : ℕ) : ℝ :=
  shell q z d - shell q (-1) d - derivShell q d * (z.re+1)

theorem rem_zero (q : ℝ) (z : ℂ) : remShell q z 0 = 0 := by
  simp [remShell,shell,derivShell,H,derivH]

theorem rem_one (q : ℝ) (z : ℂ) : remShell q z 1 = 0 := by
  norm_num [remShell,shell,derivShell,sum_range_succ,shellQ,H,derivH,P,derivP]
  ring

theorem rem_two (q : ℝ) (z : ℂ) : remShell q z 2 =
    q^3*((z.re+1)^2+z.im^2)+2*q^4*((z.re+1)^2-z.im^2) := by
  norm_num [remShell,shell,derivShell,sum_range_succ,shellQ,H,derivH,P,derivP,centerP,
    pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem rem_three (q : ℝ) (z : ℂ) : remShell q z 3 =
    2*q^7*((z.re-4)*(z.re+1)^2+(z.re+2)*z.im^2)+
    2*q^9*((z.re-5)*(z.re+1)^2-3*(z.re+1)*z.im^2) := by
  norm_num [remShell,shell,derivShell,sum_range_succ,shellQ,H,derivH,P,derivP,centerP,
    pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem slope_head (q : ℝ) : (∑ d ∈ range 4, derivShell q d) =
    2*q - 2*q^3 - 8*q^4 + 12*q^7 + 18*q^9 := by
  norm_num [derivShell,sum_range_succ,shellQ,derivH,derivP,centerP]
  ring

private theorem re_lower {p q : ℝ} (hp : -3 ≤ p) (hq : 0 ≤ q) (hs : q ≤ 1/3) :
    1/4 ≤ 1+2*q + 2*q^4*(p-4) + 2*q^6*(p-5) := by
  have q4 := pow_le_pow_left₀ hq hs 4
  have q6 := pow_le_pow_left₀ hq hs 6
  linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg hq 4),
    mul_le_mul_of_nonneg_left hp (pow_nonneg hq 6)]

private theorem im_lower {p q : ℝ} (hl : -3 ≤ p) (hu : p ≤ 3)
    (hq : 0 ≤ q) (hs : q ≤ 1/3) :
    1/4 ≤ 1-2*q + 2*q^4*(p+2) - 6*q^6*(p+1) := by
  have q4 := pow_le_pow_left₀ hq hs 4
  have q6 := pow_le_pow_left₀ hq hs 6
  linarith [mul_le_mul_of_nonneg_left hl (pow_nonneg hq 4),
    mul_le_mul_of_nonneg_left hu (pow_nonneg hq 6)]

theorem norm_distance (z : ℂ) : ‖z+1‖^2 = (z.re+1)^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,add_zero,pow_two]

theorem head_lower {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    q^3/4 * ‖z+1‖^2 ≤ ∑ d ∈ range 4, remShell q z d := by
  have hp := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hr := mul_le_mul_of_nonneg_right (re_lower hp.1 hq hs) (sq_nonneg (z.re+1))
  have hi := mul_le_mul_of_nonneg_right (im_lower hp.1 hp.2 hq hs) (sq_nonneg z.im)
  have h := mul_le_mul_of_nonneg_left (add_le_add hr hi) (pow_nonneg hq 3)
  rw [norm_distance]
  simp only [sum_range_succ,sum_range_zero,rem_zero,rem_one,rem_two,rem_three]
  linarith only [h]

theorem slope_head_lower {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) :
    q + q^3/4 ≤ ∑ d ∈ range 4, derivShell q d := by
  rw [slope_head]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hs 2) hq
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hs 3) hq
  linarith [pow_nonneg hq 7,pow_nonneg hq 9]

end Stripe.Direct
