import Stripe.Power

/-!
# Two parallel conducting planes, with charges on the middle plane

The separation d is the full inter-gate distance. We use the positive
half-integer transverse-mode representation. An elementary Gaussian
bound controls the entire kernel by a multiple of the s = 2 density.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter Topology

def gateMode (d t : ℝ) (n : ℤ) : ℝ :=
  exp (-(π^2*((n:ℝ)-1/2)^2/(d^2*t)))

def doubleWeight (d t : ℝ) : ℝ :=
  1/(d*t) * ∑' n : ℤ, gateMode d t n

def doubleGate (d : ℝ) (w : Site) : ℝ :=
  if w = 0 then 0 else ∫ t : ℝ in Ioi 0, doubleWeight d t * gauss t w

def modeMajor (n : ℤ) : ℝ := 1 / |(n:ℝ)-1/2|^4

def doubleConstant (d : ℝ) : ℝ := 2*d^3/π^4 * ∑' n : ℤ, modeMajor n

theorem modeMajor_summable : Summable modeMajor := by
  have h := Real.summable_one_div_int_add_rpow (-(1/2)) ((4:ℕ):ℝ)
  simpa only [modeMajor,sub_eq_add_neg,Real.rpow_natCast]
    using h.mpr (by norm_num)

theorem gateMode_le {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (n : ℤ) :
    gateMode d t n ≤ (2*d^4*t^2/π^4) * modeMajor n := by
  let x : ℝ := (n:ℝ)-1/2
  have hx : x ≠ 0 := abs_pos.mp (half_axis_pos _)
  let u := π^2*x^2/(d^2*t)
  have hu : 0 < u := by unfold u; positivity
  have hle : u^2/2 ≤ exp u := by
    linarith [Real.quadratic_le_exp_of_nonneg hu.le]
  calc
    _ = (exp u)⁻¹ := Real.exp_neg _
    _ ≤ (u^2/2)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hle
    _ = _ := by
      change _ = (2*d^4*t^2/π^4) * (1 / |x|^4)
      rw [show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]]
      unfold u
      field_simp
      ring

theorem gateMode_summable {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Summable (gateMode d t) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (gateMode_le hd ht)
    (modeMajor_summable.mul_left _)

theorem doubleWeight_pos {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    0 < doubleWeight d t :=
  mul_pos (by positivity : 0 < 1/(d*t)) ((gateMode_summable hd ht).tsum_pos
    (fun _ => (exp_pos _).le) 0 (exp_pos _))

theorem doubleWeight_le {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    doubleWeight d t ≤ doubleConstant d * powerWeight 2 t := by
  have hle := (gateMode_summable hd ht).tsum_le_tsum (gateMode_le hd ht)
    (modeMajor_summable.mul_left _)
  rw [tsum_mul_left] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1/(d*t))).trans_eq ?_
  have hΓ : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
  rw [doubleConstant,powerWeight,hΓ,show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one]
  field_simp
  ring

theorem doubleWeight_measurable {d : ℝ} (hd : 0 < d) :
    AEStronglyMeasurable (doubleWeight d) (MeasureTheory.volume.restrict (Ioi 0)) := by
  have hm : Measurable (fun t : ℝ => 1/(d*t)) :=
    measurable_const.div (measurable_const.mul measurable_id)
  have hf (n : ℤ) : Measurable (fun t : ℝ => gateMode d t n) :=
    (measurable_const.div (measurable_const.mul measurable_id)).neg.exp
  have hg : AEStronglyMeasurable (fun t => ∑' n : ℤ, gateMode d t n)
      (MeasureTheory.volume.restrict (Ioi 0)) := by
    apply aestronglyMeasurable_of_tendsto_ae (f := fun (s : Finset ℤ) t => ∑ n ∈ s, gateMode d t n)
      atTop (fun s => (Finset.measurable_sum s (fun n _ => hf n)).aestronglyMeasurable)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (gateMode_summable hd ht).hasSum
  exact hm.aestronglyMeasurable.mul hg

theorem doubleGate_integrable {d : ℝ} (hd : 0 < d) (w : Site) (hw : w ≠ 0) :
    IntegrableOn (fun t => doubleWeight d t * gauss t w) (Ioi 0) := by
  have hdom := Integrable.const_mul (power_offsite (show (0:ℝ) < 2 by norm_num) w hw).1
    (doubleConstant d)
  have hg : Measurable (fun t => gauss t w) := (measurable_id.neg.mul measurable_const).exp
  refine hdom.mono' ((doubleWeight_measurable hd).mul hg.aestronglyMeasurable) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change ‖doubleWeight d t * gauss t w‖ ≤ doubleConstant d * (powerWeight 2 t * gauss t w)
  have h0 : 0 < doubleWeight d t * gauss t w := mul_pos (doubleWeight_pos hd ht) (exp_pos _)
  rw [Real.norm_eq_abs,abs_of_pos h0,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (doubleWeight_le hd ht) (exp_pos _).le

theorem doubleGate_pos {d : ℝ} (hd : 0 < d) {w : Site} (hw : w ≠ 0) :
    0 < doubleGate d w := by
  rw [doubleGate,if_neg hw]
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < doubleWeight d t * gauss t w :=
    mul_pos (doubleWeight_pos hd ht) (exp_pos _)
  have he : Function.support (fun t => doubleWeight d t * gauss t w) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hp t ht).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (doubleGate_integrable hd w hw),he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hp t ht).le

theorem doubleGate_le {d : ℝ} (hd : 0 < d) (w : Site) :
    doubleGate d w ≤ doubleConstant d * powerLaw 2 w := by
  by_cases hw : w = 0
  · rw [hw,doubleGate,if_pos rfl,powerLaw_zero (by norm_num : (0:ℝ) < 2),mul_zero]
  obtain ⟨hi,he⟩ := power_offsite (by norm_num : (0:ℝ) < 2) w hw
  rw [he,doubleGate,if_neg hw,← integral_const_mul]
  apply setIntegral_mono_on (doubleGate_integrable hd w hw) (Integrable.const_mul hi _)
    measurableSet_Ioi
  intro t ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (doubleWeight_le hd ht) (exp_pos _).le

theorem doubleGate_summable {d : ℝ} (hd : 0 < d) : Summable (doubleGate d) := by
  have h0 (w : Site) : 0 ≤ doubleGate d w := by
    by_cases hw : w = 0
    · rw [hw,doubleGate,if_pos rfl]
    · exact (doubleGate_pos hd hw).le
  exact Summable.of_nonneg_of_le h0 (doubleGate_le hd)
    ((power_summable (by norm_num : (1:ℝ) < 2)).mul_left _)

theorem doubleGate_blend {d : ℝ} (hd : 0 < d) : GaussianBlend (doubleGate d) := by
  refine ⟨doubleGate_summable hd,doubleGate_pos hd (by decide),doubleWeight d,
    fun _ ht => (doubleWeight_pos hd ht).le,?_⟩
  exact fun w hw => ⟨doubleGate_integrable hd w hw,by rw [doubleGate,if_neg hw]⟩

end Stripe

