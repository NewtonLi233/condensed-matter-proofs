import Stripe.Chamber
import Stripe.ChamberMeasurable
import Stripe.PoissonBound

/-!
# A uniform positive certificate for the entire Gaussian family

At t = 11/10 the direct and reciprocal estimates overlap. No interpolation
in t or unrestricted choice of a supporting coefficient is used.
-/
noncomputable section
namespace Stripe
open Real

def gaussianSlope (t : ℝ) : ℝ :=
  if t ≤ 11/10 then Poisson.lowSlope t else
    Direct.slope (exp (-t)) - 2*(exp (-t)^3/8)

def gaussianMargin (t : ℝ) : ℝ :=
  if t ≤ 11/10 then Poisson.lowMargin t / 12 else exp (-t)^3/8

theorem gaussianSlope_pos {t : ℝ} (ht : 0 < t) : 0 < gaussianSlope t := by
  unfold gaussianSlope
  split
  · exact Poisson.lowSlope_pos ht
  next h => exact Direct.direct_pos (exp_pos _) (Chamber.exp_cutoff (le_of_not_ge h))

theorem gaussianMargin_pos {t : ℝ} (ht : 0 < t) : 0 < gaussianMargin t := by
  unfold gaussianMargin
  split
  next h => exact div_pos (Poisson.lowMargin_pos ht h) (by norm_num)
  · positivity

theorem gaussian_supports {t : ℝ} (ht : 0 < t) :
    Supports (gauss t) (gaussianSlope t) (gaussianMargin t) := by
  by_cases h : t ≤ 11/10
  · rw [gaussianSlope, gaussianMargin, if_pos h, if_pos h]
    exact Chamber.sector_supports t _ _ (Poisson.lowMargin_pos ht h).le
      (Poisson.sector_bound t ht h)
  · rw [gaussianSlope, gaussianMargin, if_neg h, if_neg h]
    exact Direct.direct_supports t ht (Chamber.exp_cutoff (le_of_not_ge h))

theorem gaussian_certificate {t : ℝ} (ht : 0 < t) : Certificate (gauss t) :=
  ⟨_,_,gaussianSlope_pos ht,gaussianMargin_pos ht,gaussian_supports ht⟩

namespace Poisson

private theorem tripleM : Measurable (fun t : ℝ => 3*t) :=
  measurable_const.mul measurable_id

theorem pref_measurable : Measurable pref :=
  ((scale_measurable.comp tripleM).mul scale_measurable).div_const _

theorem mainWeight_measurable : Measurable mainWeight :=
  ((peaks_measurable π).comp tripleM).mul (peaks_measurable 0)

theorem otherWeight_measurable : Measurable otherWeight :=
  ((peaks_measurable 0).comp tripleM).mul (peaks_measurable π)

theorem lowSlope_measurable : Measurable lowSlope :=
  ((pref_measurable.mul mainWeight_measurable).mul_const 3).div
    ((measurable_const (a := (4:ℝ))).mul measurable_id)

theorem lowMargin_measurable : Measurable lowMargin :=
  (pref_measurable.mul ((mainWeight_measurable.div_const 100).sub otherWeight_measurable)).div
    measurable_id

end Poisson

private theorem highMargin_measurable : Measurable (fun t : ℝ => exp (-t)^3/8) :=
  (((Real.continuous_exp.comp continuous_neg).measurable).pow_const (3:ℕ)).div_const 8

theorem gaussianSlope_measurable : Measurable gaussianSlope :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) Poisson.lowSlope_measurable
    (Direct.exp_slope_measurable.sub
      ((measurable_const (a := (2:ℝ))).mul highMargin_measurable))

theorem gaussianMargin_measurable : Measurable gaussianMargin :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (Poisson.lowMargin_measurable.div_const 12) highMargin_measurable

end Stripe
