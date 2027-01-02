import Stripe.DirectFirst
import Stripe.Shell

/-!
# The Gaussian certificate on the direct-space branch

This covers q=exp(-t) ≤ 1/3. The functional is compared to a single
affine lower support at z=-1 on the entire disk |z| ≤ 3. The extra
quadratic term gives a positive second-harmonic defect in the certificate.
-/
noncomputable section
namespace Stripe
namespace Direct
open Finset

private theorem after_four {q Y : ℝ} (a : ℕ → ℝ)
    (h : ∀ n, |a (n+4)| ≤ major q n * Y) :
    Summable a ∧ |(∑' d, a d) - (∑ d ∈ range 4, a d)| ≤ q^3/8 * Y := by
  have hm := (summable_major q).mul_right Y
  have hs : Summable a := (summable_nat_add_iff 4).mp
    (Summable.of_norm_bounded _ hm (fun n => by rw [Real.norm_eq_abs]; exact h n))
  have hab : Summable (fun n => ‖a (n+4)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact h n) hm
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add 4,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hab).trans ?_
  refine (hab.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact h n) hm).trans_eq ?_
  rw [(summable_major q).tsum_mul_right,tsum_major]

theorem summable_shell {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    Summable (shell q z) :=
  (after_four _ (shell_tail hq hs hz)).1

theorem summable_derivShell {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) :
    Summable (derivShell q) := (after_four _ (deriv_tail hq hs)).1

theorem slope_lower {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) : q/2 ≤ slope q := by
  have h := (abs_le.mp (after_four (derivShell q) (deriv_tail hq hs)).2).1
  unfold slope
  linarith only [h,slope_head_lower hq hs]

theorem rem_sum {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/3) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    (∑' d, remShell q z d) = theta q z - theta q (-1) - 2*slope q*(z.re+1) := by
  have h := summable_shell hq hs hz
  have h' := summable_shell hq hs (by norm_num : ‖(-1:ℂ)‖ ≤ 3)
  have hd := summable_derivShell hq hs
  unfold remShell theta slope
  rw [(h.sub h').tsum_sub (hd.mul_right _), h.tsum_sub h',hd.tsum_mul_right]
  ring

theorem support {q : ℝ} {z : ℂ} (hq : 0 < q) (hsmall : q ≤ 1/3) (hz : ‖z‖ ≤ 3) :
    theta q (-1) + slope q * (2*z.re + 2) + q^3/8 * ‖z+1‖^2 ≤ theta q z := by
  have h := (abs_le.mp (after_four (remShell q z) (error_tail hq.le hsmall hz)).2).1
  rw [rem_sum hq.le hsmall hz] at h
  linarith only [h,head_lower hq.le hsmall hz]

theorem direct_pos {q : ℝ} (hq : 0 < q) (hs : q ≤ 1/3) :
    0 < slope q - 2*(q^3/8) := by
  have h3 : q^3 ≤ q := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hq.le (by linarith) (show 1 ≤ 3 by decide))
  linarith [slope_lower hq.le hs]

theorem direct_supports (t : ℝ) (ht : 0 < t) (hq : Real.exp (-t) ≤ 1/3) :
    Supports (gauss t) (slope (Real.exp (-t)) - 2*(Real.exp (-t)^3/8))
      (Real.exp (-t)^3/8) := by
  intro x y
  let q := Real.exp (-t)
  have hp : 0 < q := Real.exp_pos _
  have hi := support hp hq (freq_norm x y)
  change Stripe.theta t Real.pi 0 + (slope q - 2*(q^3/8)) * (nn x y + 2) +
    (q^3/8) * defect x y ≤ Stripe.theta t x y
  rw [theta_eq_direct t _ _ ht, theta_eq_direct t _ _ ht, freq_M, freq_re, defect_freq]
  rw [norm_distance] at hi
  have hnon : 0 ≤ q^3 * ((freq x y).re+1)^2 := by positivity
  change theta q (-1) + _ + _ ≤ theta q (freq x y)
  linarith only [hi,hnon]

end Direct

theorem direct_certificate (t : ℝ) (ht : 0 < t) (hq : Real.exp (-t) ≤ 1/3) :
    Certificate (gauss t) :=
  ⟨_,_,Direct.direct_pos (Real.exp_pos _) hq, by positivity, Direct.direct_supports t ht hq⟩

end Stripe
