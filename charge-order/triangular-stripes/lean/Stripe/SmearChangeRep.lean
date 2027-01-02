import Stripe.SmearMeasure
import Stripe.GateRates
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Density after the finite-width change of variable

The map t ↦ s=t/(1+h t) takes the positive half-line bijectively to
(0,1/h). Its Jacobian cancels one factor of the inverse denominator.
The representation is absolutely integrable even at zero separation.
-/
noncomputable section
namespace Stripe.SmearChange
open Real MeasureTheory Set

def inverse (h s : ℝ) := s/(1-h*s)

def weight (d ξ h s : ℝ) := offsetWeight d ξ (s/(1-h*s))/(1-h*s)

variable {d ξ h t s : ℝ}

theorem denominator_pos (hh : 0 < h) (hs : s ∈ Ioo 0 (1/h)) : 0 < 1-h*s := by
  linarith only [(lt_div_iff₀ hh).mp hs.2]

theorem inverse_pos (hh : 0 < h) (hs : s ∈ Ioo 0 (1/h)) : 0 < inverse h s :=
  div_pos hs.1 (denominator_pos hh hs)

theorem inverse_ge (hh : 0 < h) (hs : s ∈ Ioo 0 (1/h)) : s ≤ inverse h s := by
  rw [inverse,le_div_iff₀ (denominator_pos hh hs)]
  linarith only [mul_nonneg hh.le (sq_nonneg s)]

theorem width_mem (hh : 0 < h) (ht : 0 < t) : Smear.width h t ∈ Ioo 0 (1/h) := by
  refine ⟨Smear.width_pos hh ht,?_⟩
  rw [Smear.width,div_lt_div_iff₀ (by positivity) hh]
  linarith

theorem denominator_width (hh : 0 < h) (ht : 0 < t) :
    1-h*Smear.width h t = 1/(1+h*t) := by
  rw [Smear.width]
  field_simp

theorem inverse_width (hh : 0 < h) (ht : 0 < t) : inverse h (Smear.width h t) = t := by
  rw [inverse,denominator_width hh ht, Smear.width]
  field_simp

theorem width_inverse (hh : 0 < h) (hs : s ∈ Ioo 0 (1/h)) :
    Smear.width h (inverse h s) = s := by
  have hd := denominator_pos hh hs
  have he : 1+h*(s/(1-h*s)) = 1/(1-h*s) := by field_simp
  rw [Smear.width,inverse,he]
  field_simp

theorem width_image (hh : 0 < h) : Smear.width h '' Ioi 0 = Ioo 0 (1/h) := by
  ext s
  exact ⟨fun ⟨_,ht,he⟩ => he ▸ width_mem hh ht,
    fun hs => ⟨_,inverse_pos hh hs,width_inverse hh hs⟩⟩

theorem width_inj (hh : 0 < h) : InjOn (Smear.width h) (Ioi 0) := by
  intro t ht u hu e
  exact (inverse_width hh ht).symm.trans ((congrArg (inverse h) e).trans (inverse_width hh hu))

theorem width_deriv (hh : 0 < h) :
    ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (Smear.width h) (1/(1+h*t)^2) (Ioi 0) t := by
  intro t ht
  have ht' : 0 < t := ht
  have hd : HasDerivAt (fun t : ℝ => 1+h*t) h t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul h).const_add (1:ℝ)
  have he := (hasDerivAt_id' t).div hd (by dsimp; positivity)
  convert he.hasDerivWithinAt using 1
  ring

theorem weight_measurable (d ξ h : ℝ) : Measurable (weight d ξ h) := by
  have hd : Measurable (fun s : ℝ => 1-h*s) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  exact ((offsetWeight_measurable_all d ξ).comp (measurable_id.div hd)).div hd

theorem weight_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hs : s ∈ Ioo 0 (1/h)) : 0 < weight d ξ h s :=
  div_pos (offsetWeight_pos hd h0 h1 (inverse_pos hh hs)) (denominator_pos hh hs)

theorem weight_lower (hd : 0 < d) (ξ : ℝ) (hh : 0 < h) (hs : s ∈ Ioo 0 (1/h)) :
    offsetWeight d ξ s ≤ weight d ξ h s := by
  apply le_of_mul_le_mul_left _ hs.1
  refine (offsetWeight_mono hd ξ hs.1 (inverse_ge hh hs)).trans_eq ?_
  rw [inverse,weight]
  ring

theorem jacobian (hh : 0 < h) (ht : 0 < t) (d ξ : ℝ) (w : Site) :
    |1/(1+h*t)^2| • (weight d ξ h (Smear.width h t) * gauss (Smear.width h t) w) =
      Smear.integrand d ξ h w t := by
  rw [abs_of_pos (by positivity),smul_eq_mul,weight,←inverse,inverse_width hh ht,
    denominator_width hh ht,Smear.integrand,Smear.weight]
  field_simp
  ring

theorem rep (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (w : Site) :
    IntegrableOn (fun s => weight d ξ h s * gauss s w) (Ioo 0 (1/h)) ∧
    smearedGate d ξ h w = ∫ s in Ioo (0:ℝ) (1/h), weight d ξ h s * gauss s w := by
  let f := fun s => weight d ξ h s * gauss s w
  let g := fun t => |1/(1+h*t)^2| • f (Smear.width h t)
  have he : EqOn g (Smear.integrand d ξ h w) (Ioi 0) := fun _ ht => jacobian hh ht d ξ w
  rw [←width_image hh,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (width_deriv hh) (width_inj hh) f,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (width_deriv hh) (width_inj hh) f]
  exact ⟨(Smear.integrand_integrable hd h0 h1 hh w).congr_fun he.symm measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi he.symm⟩

theorem widths (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    Widths (smearedGate d ξ h) (MeasureTheory.volume.restrict (Ioo 0 (1/h))) (weight d ξ h) :=
  ⟨smearedGate_summable hd h0 h1 hh,smearedGate_pos hd h0 h1 hh _,
    ae_restrict_of_forall_mem measurableSet_Ioo
      (fun _ hs => ⟨hs.1,(weight_pos hd h0 h1 hh hs).le⟩),
    fun w _ => rep hd h0 h1 hh w⟩

theorem onsite (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    IntegrableOn (weight d ξ h) (Ioo 0 (1/h)) ∧
    smearedGate d ξ h 0 = ∫ s in Ioo (0:ℝ) (1/h), weight d ξ h s := by
  simpa [gauss,Q] using rep hd h0 h1 hh 0

end Stripe.SmearChange
