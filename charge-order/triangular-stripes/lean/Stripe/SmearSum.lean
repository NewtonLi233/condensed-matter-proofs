import Stripe.SmearWeight

/-!
# Absolute lattice summability with a finite value at the origin

At small t use the inverse-square Laplace transform at (Q+1)/2.
At large t use the Coulomb majorant times the projected width factor.
Both comparisons include the on-site term.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

/-- The physical projected gate, including its finite self term. -/
def smearedGate (d ξ h : ℝ) (w : Site) : ℝ :=
  ∫ t in Ioi (0:ℝ), Smear.integrand d ξ h w t

namespace Smear

variable {d ξ h : ℝ}

theorem rate_summable : Summable (fun w => rate w ^ (-(2:ℝ))) := by
  let f := fun w : Site => if w = 0 then rate w ^ (-(2:ℝ)) else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := {0}) fun w hw =>
    if_neg (show w ≠ 0 from fun hw' => hw (by simp [hw']))
  have hp := (power_summable (by norm_num : (1:ℝ)<2)).mul_left ((1/2:ℝ)^(-(2:ℝ)))
  refine Summable.of_nonneg_of_le (fun w => Real.rpow_nonneg (rate_pos w).le _) ?_ (hf.add hp)
  intro w
  by_cases hw : w = 0
  · simp [f,hw,powerLaw_zero (by norm_num : (0:ℝ)<2)]
  · simp only [f,if_neg hw,zero_add,powerLaw]
    rw [←Real.mul_rpow (by norm_num) (lattice_Q_nonneg _)]
    have hq := lattice_Q_pos_real hw
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold rate; linarith) (by norm_num)

theorem low_integrable (d h : ℝ) (w : Site) : IntegrableOn (low d h w) (Ioi 0) :=
  Integrable.const_mul (power_integrable (by norm_num : (0:ℝ)<2) (rate_pos w)) _

theorem tail_integrable (hh : 0 < h) : Integrable (tail h) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1)
      (by positivity : 0 < 1/h)) _)

theorem high_integrable (hh : 0 < h) (w : Site) : IntegrableOn (high h w) (Ioi 0) :=
  ((tail_integrable hh).mul_const _).integrableOn

theorem integrand_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (w : Site) : IntegrableOn (integrand d ξ h w) (Ioi 0) := by
  refine ((low_integrable d h w).integrable.add (high_integrable hh w)).mono'
    (integrand_measurable d ξ h w).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_of_nonneg (integrand_pos hd h0 h1 hh ht w).le]
  exact dominated hd h0 h1 hh ht w

theorem majorant (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (w : Site) :
    smearedGate d ξ h w ≤ (offsetConstant d * exp (1/(2*h))) * rate w ^ (-(2:ℝ)) +
      (∫ t in Ioi (0:ℝ), tail h t) * gauss (1/(2*h)) w := by
  have hl := low_integrable d h w
  have hu := high_integrable hh w
  refine (setIntegral_mono_on (integrand_integrable hd h0 h1 hh w)
    (hl.integrable.add hu) measurableSet_Ioi
    (fun _ ht => dominated hd h0 h1 hh ht w)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hl hu]
  unfold low high
  rw [integral_const_mul,power_laplace (by norm_num) (rate_pos w),integral_mul_const]

end Smear
open Smear

variable {d ξ h : ℝ}

theorem smearedGate_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (w : Site) : 0 < smearedGate d ξ h w := by
  have he : Function.support (integrand d ξ h w) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun _ ht => (integrand_pos hd h0 h1 hh ht w).ne'
  rw [smearedGate,setIntegral_pos_iff_support_of_nonneg_ae _
    (integrand_integrable hd h0 h1 hh w),he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      (integrand_pos hd h0 h1 hh ht w).le

theorem smearedGate_summable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    Summable (smearedGate d ξ h) :=
  Summable.of_nonneg_of_le (fun w => (smearedGate_pos hd h0 h1 hh w).le)
    (majorant hd h0 h1 hh) ((rate_summable.mul_left _).add
      ((gauss_summable (by positivity : 0 < 1/(2*h))).mul_left _))

end Stripe
