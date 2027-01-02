import Stripe.OffsetWeight

/-! Absolute lattice summability for every gate separation and sheet height. -/
noncomputable section
namespace Stripe
open MeasureTheory Real Set

variable {d ξ : ℝ}

theorem offsetGate_zero (d ξ : ℝ) : offsetGate d ξ 0 = 0 := by
  simp [offsetGate]

theorem offsetGate_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (w : Site) (hw : w ≠ 0) :
    IntegrableOn (fun t => offsetWeight d ξ t * gauss t w) (Ioi 0) := by
  have hdom := Integrable.const_mul (power_offsite (show (0:ℝ) < 2 by norm_num) w hw).1
    (offsetConstant d)
  have hg : Measurable (fun t => gauss t w) := (measurable_id.neg.mul measurable_const).exp
  refine hdom.mono' ((offsetWeight_measurable hd ξ).mul hg.aestronglyMeasurable) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change ‖offsetWeight d ξ t * gauss t w‖ ≤ offsetConstant d * (powerWeight 2 t * gauss t w)
  have hp : 0 < offsetWeight d ξ t * gauss t w :=
    mul_pos (offsetWeight_pos hd h0 h1 ht) (exp_pos _)
  rw [Real.norm_eq_abs,abs_of_pos hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (offsetWeight_le hd ht ξ) (exp_pos _).le

theorem offsetGate_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) {w : Site} (hw : w ≠ 0) :
    0 < offsetGate d ξ w := by
  rw [offsetGate,if_neg hw]
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < offsetWeight d ξ t * gauss t w :=
    mul_pos (offsetWeight_pos hd h0 h1 ht) (exp_pos _)
  have he : Function.support (fun t => offsetWeight d ξ t * gauss t w) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hp t ht).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (offsetGate_integrable hd h0 h1 w hw),he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hp t ht).le

theorem offsetGate_le (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (w : Site) :
    offsetGate d ξ w ≤ offsetConstant d * powerLaw 2 w := by
  by_cases hw : w = 0
  · rw [hw,offsetGate_zero,powerLaw_zero (by norm_num : (0:ℝ) < 2),mul_zero]
  obtain ⟨hi,he⟩ := power_offsite (by norm_num : (0:ℝ) < 2) w hw
  rw [he,offsetGate,if_neg hw,← integral_const_mul]
  apply setIntegral_mono_on (offsetGate_integrable hd h0 h1 w hw) (Integrable.const_mul hi _)
    measurableSet_Ioi
  intro t ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (offsetWeight_le hd ht ξ) (exp_pos _).le

theorem offsetGate_summable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    Summable (offsetGate d ξ) := by
  have hp (w : Site) : 0 ≤ offsetGate d ξ w := by
    by_cases hw : w = 0
    · rw [hw,offsetGate_zero]
    · exact (offsetGate_pos hd h0 h1 hw).le
  exact Summable.of_nonneg_of_le hp (offsetGate_le hd h0 h1)
    ((power_summable (by norm_num : (1:ℝ) < 2)).mul_left _)

theorem offsetGate_blend (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    GaussianBlend (offsetGate d ξ) := by
  refine ⟨offsetGate_summable hd h0 h1,offsetGate_pos hd h0 h1 (by decide),offsetWeight d ξ,
    fun _ ht => (offsetWeight_pos hd h0 h1 ht).le,?_⟩
  exact fun w hw => ⟨offsetGate_integrable hd h0 h1 w hw,by rw [offsetGate,if_neg hw]⟩

end Stripe

