import Stripe.PoissonLine

/-! Reflection pairing at a reciprocal row center and at a half-period. -/
noncomputable section
namespace Stripe.Poisson
open Real

theorem peak_pair (t x : ℝ) (j n : ℤ) :
    peak t (j*π+x) n + peak t (j*π+x) (j-n) =
      (2 * exp (-(x^2)/t)) * peak t (j*π) n *
        cosh (2*(j*π-2*π*n)*x/t) := by
  simp only [peak,Int.cast_sub,cosh_eq]
  rw [show ∀ a b c d : ℝ, (2*a)*b*((c+d)/2) = (a*b)*d+(a*b)*c by intros; ring]
  simp only [← exp_add]
  congr 2 <;> ring

theorem peaks_pair_lower {t : ℝ} (ht : 0 < t) (j : ℤ) (x c : ℝ)
    (hc : ∀ n : ℤ, c ≤ cosh (2*(j*π-2*π*n)*x/t)) :
    peaks t (j*π) * exp (-(x^2)/t) * c ≤ peaks t (j*π+x) := by
  let e := Equiv.subLeft j
  have hp := peak_sum ht (j*π+x)
  have he : Summable (fun n => peak t (j*π+x) (e n)) := hp.comp_injective e.injective
  have ha := ((peak_sum ht (j*π)).mul_left (2 * exp (-(x^2)/t))).mul_right c
  have h := ha.tsum_le_tsum (fun n => by
    change _ ≤ peak t (j*π+x) n + peak t (j*π+x) (j-n)
    rw [peak_pair]
    exact mul_le_mul_of_nonneg_left (hc n)
      (mul_nonneg (by positivity) (peak_pos _).le)) (hp.add he)
  rw [hp.tsum_add he,e.tsum_eq,tsum_mul_right,tsum_mul_left] at h
  unfold peaks
  linarith only [h]

theorem row_lower {t : ℝ} (ht : 0 < t) (x : ℝ) :
    peaks t 0 * exp (-(x^2)/t) ≤ peaks t x := by
  simpa only [Int.cast_zero,zero_mul,zero_add,mul_one] using
    peaks_pair_lower ht 0 x 1 (fun _ => one_le_cosh _)

theorem half_lower {t : ℝ} (ht : 0 < t) (x : ℝ) :
    peaks t π * exp (-(x^2)/t) * cosh (2*π*x/t) ≤ peaks t (π+x) := by
  have h (n : ℤ) : π ≤ |π - 2*π*n| := by
    rcases le_or_gt n 0 with hn|hn
    · have nn : (n:ℝ) ≤ 0 := by exact_mod_cast hn
      exact le_trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos pi_pos.le nn]) (le_abs_self _)
    · have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left nn pi_pos.le]) (neg_le_abs _)
  have h' (n : ℤ) : cosh (2*π*x/t) ≤ cosh (2*((1:ℤ)*π-2*π*n)*x/t) := by
    rw [cosh_le_cosh,Int.cast_one,one_mul,abs_div,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,
      abs_of_pos pi_pos]
    gcongr
    exact h n
  simpa only [Int.cast_one,one_mul] using peaks_pair_lower ht 1 x _ h'

theorem row_zero_pos {t : ℝ} (ht : 0 < t) : 1 ≤ peaks t 0 := by
  have h := (peak_sum ht 0).le_tsum 0 (fun _ _ => (peak_pos _).le)
  simpa [peaks,peak] using h

end Stripe.Poisson
