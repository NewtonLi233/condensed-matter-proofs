import Stripe.DirectMeasurable
import Stripe.PoissonLine
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Measurability of the elementary factors of the reciprocal-space branch. -/
noncomputable section
namespace Stripe.Poisson
open Real

theorem scale_measurable : Measurable scale := by
  have hp := (Real.continuous_rpow_const (q := (1/2:ℝ)) (by norm_num)).measurable
  exact measurable_const.div (hp.comp (measurable_id.div_const (4*π)))

theorem peaks_measurable (x : ℝ) : Measurable (fun t => peaks t x) := by
  apply Direct.real_tsum_measurable (f := fun n t => peak t x n)
  intro n
  exact Real.continuous_exp.measurable.comp
    ((measurable_const (a := -((x-2*π*n)^2))).div measurable_id)

end Stripe.Poisson
