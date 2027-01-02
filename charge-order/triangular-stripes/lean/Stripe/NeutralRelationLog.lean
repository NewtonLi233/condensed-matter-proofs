import Stripe.NeutralRelationMellin

/-!
# The removable Mellin degeneracy at s = 1

Multiplication by log t before integrating the commuting dilations
extracts the missing identity. Only nonzero modes occur.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set
namespace NeutralRelation

def logWave (x y t : ℝ) := log t * wave 1 x y t

def logDelta (b x y t : ℝ) :=
  b * logWave x y (b*t) - logWave x y t - log b * (b * wave 1 x y (b*t))

theorem wave_one (x y t : ℝ) : wave 1 x y t = theta t x y - 1 := by
  simp [wave,powerWeight,Real.Gamma_one]

theorem log_wave_integrable {x y : ℝ} (h : Neutral.away x y) :
    IntegrableOn (logWave x y) (Ioi 0) := by
  have hi (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t => t^(s-1)*|theta t x y - 1|) (Ioi 0) := by
    have hw := Integrable.const_mul (Integrable.abs (Neutral.integrable_mode hs h)) (Real.Gamma s)
    refine hw.congr (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro t ht
    change Real.Gamma s * |powerWeight s t * (theta t x y - 1)| = _
    rw [abs_mul,abs_of_pos (powerWeight_pos hs ht),powerWeight,←mul_assoc,
      mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hs).ne']
  have hm : AEStronglyMeasurable (logWave x y)
      (MeasureTheory.volume.restrict (Ioi (0:ℝ))) := by
    unfold logWave
    simp_rw [wave_one]
    exact Real.measurable_log.aestronglyMeasurable.mul
      ((Neutral.theta_meas x y).sub aestronglyMeasurable_const)
  have hu := Integrable.add (hi 2 (by norm_num))
    (Integrable.const_mul (hi (1/2) (by norm_num)) 2)
  refine hu.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro t ht
  have ht' : 0 < t := ht
  have hp := Real.rpow_pos_of_pos ht' (1/2-1)
  have h1 := log_le_sub_one_of_pos ht'
  have h2 := log_le_sub_one_of_pos hp
  rw [Real.log_rpow ht'] at h2
  have hl : |log t| ≤ t + 2*t^((1:ℝ)/2-1) := by
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hp,ht']
  change ‖logWave x y t‖ ≤ t^((2:ℝ)-1)*|theta t x y - 1| +
    2 * (t^((1:ℝ)/2-1)*|theta t x y - 1|)
  rw [Real.norm_eq_abs,logWave,wave_one,abs_mul,show (2:ℝ)-1=1 by norm_num,
    Real.rpow_one,←mul_assoc (2:ℝ),←add_mul]
  exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)

theorem log_delta_integral {b x y : ℝ} (hb : 0 < b) (h : Neutral.away x y) :
    (∫ t : ℝ in Ioi 0, logDelta b x y t) = -log b * neutralSymbol 1 x y := by
  have hw : IntegrableOn (wave 1 x y) (Ioi 0) := Neutral.integrable_mode zero_lt_one h
  have hl := log_wave_integrable h
  have hs (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) :
      IntegrableOn (fun t => b*f (b*t)) (Ioi 0) := by
    have hi : IntegrableOn (fun t => f (b*t)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff _ 0 hb,mul_zero]
      exact hf
    exact Integrable.const_mul hi b
  have he (f : ℝ → ℝ) : (∫ t : ℝ in Ioi 0, b*f (b*t)) = ∫ t : ℝ in Ioi 0, f t := by
    rw [integral_const_mul,integral_comp_mul_left_Ioi _ 0 hb,mul_zero,smul_eq_mul,
      mul_inv_cancel_left₀ hb.ne']
  have hm : IntegrableOn (fun t => b * logWave x y (b*t) - logWave x y t) (Ioi 0) :=
    Integrable.sub (hs _ hl) hl
  unfold logDelta
  rw [integral_sub hm (Integrable.const_mul (hs _ hw) _),integral_sub (hs _ hl) hl,he,
    integral_const_mul,he,sub_self,zero_sub,neg_mul]
  rfl

theorem log_delta_eq {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (x y : ℝ) :
    logDelta b x y t = log t * (b*(theta (b*t) x y - 1) - (theta t x y - 1)) := by
  simp only [logDelta,logWave,wave_one,log_mul hb.ne' ht.ne']
  ring

end NeutralRelation
open NeutralRelation

theorem neutral_MK_log :
    3 * log 3 * neutralSymbol 1 π 0 = 2 * log 4 * kNeutralM 1 := by
  have he : (∫ t : ℝ in Ioi 0, 3*logDelta 3 π 0 t) =
      ∫ t : ℝ in Ioi 0, 2*logDelta 4 Kx Ky t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 3 * logDelta 3 π 0 t = 2 * logDelta 4 Kx Ky t
    rw [log_delta_eq ht (by norm_num : (0:ℝ)<3),log_delta_eq ht (by norm_num : (0:ℝ)<4),
      mul_left_comm,mul_left_comm (2:ℝ),heat_relation ht]
  rw [integral_const_mul,integral_const_mul,
    log_delta_integral (by norm_num : (0:ℝ)<3) Neutral.away_M,
    log_delta_integral (by norm_num : (0:ℝ)<4) KNeutral.corner_away] at he
  unfold kNeutralM
  linarith only [he]

theorem neutral_MK_one : 8*kNeutralM 1 < 9*neutralSymbol 1 π 0 := by
  have he := Real.log_lt_log (by norm_num : (0:ℝ)<4^3) (by norm_num : (4:ℝ)^3 < 3^4)
  rw [log_pow,log_pow] at he
  push_cast at he
  apply lt_of_mul_lt_mul_left _ (Real.log_pos (by norm_num : (1:ℝ)<3)).le
  linarith only [neutral_MK_log,mul_neg_of_neg_of_pos (kNeutralM_neg zero_lt_one) (sub_pos.mpr he)]

end Stripe
