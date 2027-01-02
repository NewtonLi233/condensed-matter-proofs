import Stripe.Unified
import Stripe.HubbardFourGap

/-!
# Full on-site Gaussian and the M-point cost above t = 3/4

The uniform first-harmonic slope lies strictly below the M value in
this range. Direct shells give an explicit surplus for q ≤ 1/3. In
the reciprocal range the first coset alone covers the entire slope.
-/
noncomputable section
namespace Stripe
open Real Finset

namespace Direct

theorem stripe_head (q : ℝ) : (∑ d ∈ range 4, shell q (-1) d) =
    -2*q - 2*q^3 + 6*q^4 - 4*q^7 - 2*q^9 := by
  norm_num [shell,sum_range_succ,shellQ,H,P,pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem tail_cost {q : ℝ} {a : ℕ → ℝ} (ha : Summable a)
    (he : ∀ n, |a (n+4)| ≤ major q n * 2) :
    |(∑' n, a n) - ∑ n ∈ range 4, a n| ≤ q^3/4 := by
  have hm := (summable_major q).mul_right 2
  have hs : Summable (fun n => ‖a (n+4)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact he n) hm
  rw [← ha.sum_add_tsum_nat_add 4,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact he n) hm).trans_eq ?_
  rw [(summable_major q).tsum_mul_right,tsum_major]
  ring

theorem stripe_surplus {q : ℝ} (hp : 0 ≤ q) (hq : q ≤ 1/3) :
    slope q + q^3 ≤ theta q (-1) := by
  have hz : ‖(-1:ℂ)‖ ≤ 3 := by norm_num
  have hs := (abs_le.mp (tail_cost (summable_shell hp hq hz) (shell_tail hp hq hz))).1
  have hd := (abs_le.mp (tail_cost (summable_derivShell hp hq) (deriv_tail hp hq))).2
  rw [stripe_head] at hs
  rw [slope_head] at hd
  have he : 0 ≤ (1-3*q)*(1-(10/3)*q^3) := mul_nonneg
    (by linarith only [hq]) (by linarith only [pow_le_pow_left₀ hp hq 3])
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 4) (pow_nonneg hp 3)
  have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 6) (pow_nonneg hp 3)
  unfold slope theta
  linarith only [hs,hd,he,h7,h9,pow_nonneg hp 3]

end Direct

theorem thetaM_pos {t : ℝ} (ht : 0 < t) : 0 < theta t π 0 := by
  rw [Poisson.theta_stripe ht]
  exact mul_pos (Poisson.pref_pos ht)
    (add_pos (Poisson.mainWeight_pos ht) (Poisson.otherWeight_pos ht))

theorem gaussianSlope_lt_thetaM {t : ℝ} (ht : 3/4 ≤ t) :
    gaussianSlope t < theta t π 0 := by
  have hp : 0 < t := by linarith
  rw [gaussianSlope]
  split
  · have hm := mul_pos (Poisson.pref_pos hp) (Poisson.mainWeight_pos hp)
    have ho := mul_pos (Poisson.pref_pos hp) (Poisson.otherWeight_pos hp)
    rw [Poisson.lowSlope,Poisson.theta_stripe hp,mul_add]
    refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ ho)
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht]) hm.le
  · rename_i hs
    have hq := Chamber.exp_cutoff (le_of_not_ge hs)
    have he := Direct.stripe_surplus (exp_pos _).le hq
    rw [theta_eq_direct t _ _ hp,Direct.freq_M]
    linarith only [he,pow_pos (exp_pos (-t)) 3]

theorem hubbardFourCost_gauss_pos {t : ℝ} (ht : 3/4 ≤ t) :
    0 < hubbardFourCost (gauss t) (gaussianSlope t) (gaussianMargin t) := by
  have hp : 0 < t := by linarith
  exact add_pos (sub_pos.mpr (gaussianSlope_lt_thetaM ht))
    (lt_min (gaussianSlope_pos hp) (gaussianMargin_pos hp))

end Stripe
