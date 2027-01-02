import Stripe.KNeutralAverage

/-!
# Neutral three-sublattice bound at all densities and inverse powers

Every t uses the same corner and the same triangle statistic. A fixed
fraction of the slope can be retained on every Gaussian before
integration. At the target density one may retain the entire slope.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set
variable {L : ℕ} [NeZero L] {s : ℝ} {f : Cell L → ℝ}

def kNeutralMargin (s : ℝ) := neutralAverage s cornerMargin

def kNeutralM (s : ℝ) := neutralSymbol s Kx Ky

def kNeutralFloor (s : ℝ) (m : ℕ) := kNeutralM s * kDensity m * (1-kDensity m) / 2

def kNeutralMu (s : ℝ) (m : ℕ) := kNeutralM s * (1 - 2*kDensity m) / 2

def kNeutralCurvature (s : ℝ) := -(kNeutralM s + 3*kNeutralMargin s) / 2

namespace KNeutral

theorem margin_integrable (hs : 0 < s) :
    IntegrableOn (fun t => powerWeight s t * cornerMargin t) (Ioi 0) := by
  have hm := Integrable.neg (Neutral.integrable_mode hs corner_away)
  refine hm.mono' ((Neutral.weight_meas s).mul cornerMargin_measurable).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  have h0 := powerWeight_pos hs ht
  have hp := cornerMargin_pos ht
  change ‖powerWeight s t * cornerMargin t‖ ≤ -(powerWeight s t * (theta t Kx Ky - 1))
  rw [Real.norm_of_nonneg (mul_pos h0 hp).le,←mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [heat_mean ht,hp]) h0.le

theorem margin_pos (hs : 0 < s) : 0 < kNeutralMargin s := by
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < powerWeight s t * cornerMargin t :=
    mul_pos (powerWeight_pos hs ht) (cornerMargin_pos ht)
  have he : Function.support (fun t => powerWeight s t * cornerMargin t) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hp _ ht).ne'
  unfold kNeutralMargin neutralAverage
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (margin_integrable hs),he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hp t ht).le)

theorem curvature_nonneg (hs : 0 < s) : 0 ≤ kNeutralCurvature s := by
  have hm := Neutral.integrable_mode hs corner_away
  have ha := Integrable.const_mul (margin_integrable hs) 3
  have h : (∫ t : ℝ in Ioi 0, powerWeight s t * (theta t Kx Ky - 1) +
      3*(powerWeight s t * cornerMargin t)) ≤ 0 := by
    apply integral_nonpos_of_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change powerWeight s t * (theta t Kx Ky - 1) + 3*(powerWeight s t * cornerMargin t) ≤ 0
    have hle := mul_le_mul_of_nonneg_left (heat_mean ht) (powerWeight_pos hs ht).le
    linarith only [hle]
  rw [integral_add hm ha,integral_const_mul] at h
  exact div_nonneg (neg_nonneg.mpr h) (by norm_num : (0:ℝ) ≤ 2)

def lossCoeff (f : Cell L → ℝ) :=
  2*NN f + 3*volume L*density f - 9*volume L*density f^2

private theorem reduced {t c : ℝ} (ht : 0 < t) (hc : c ≤ 1) :
    KSupports (gauss t) (c*cornerMargin t) := by
  intro x y
  have hn : 0 ≤ nn x y + 3 := K.X_nonneg _ _
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (cornerMargin_pos ht).le hc) hn))
      (corner_supports ht x y)

theorem gaussian_lower {t c : ℝ} (ht : 0 < t) (hc : c ≤ 1) (hf : IsBinary f) :
    (theta t Kx Ky - 1) * Neutral.cm f + cornerMargin t * (c * lossCoeff f) ≤
      neutralGaussian t f := by
  have h := kFinite_bound (gauss_summable ht) (reduced ht hc) hf
  unfold kGamma at h
  unfold Neutral.cm lossCoeff neutralGaussian theta
  linarith only [h]

theorem ordered_lower {c : ℝ} (hs : 0 < s) (hc : c ≤ 1) (hf : IsBinary f) :
    kNeutralM s * Neutral.cm f + kNeutralMargin s * (c * lossCoeff f) ≤
      ∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f := by
  have hm := Integrable.mul_const (Neutral.integrable_mode hs corner_away) (Neutral.cm f)
  have ha := Integrable.mul_const (margin_integrable hs) (c * lossCoeff f)
  have hi : IntegrableOn (fun t => powerWeight s t * (theta t Kx Ky - 1) * Neutral.cm f +
      powerWeight s t * cornerMargin t * (c * lossCoeff f)) (Ioi 0) := hm.add ha
  have h := setIntegral_mono_on hi (neutral_integrable hs hf) measurableSet_Ioi (by
    intro t ht
    have hx := mul_le_mul_of_nonneg_left (gaussian_lower ht hc hf) (powerWeight_pos hs ht).le
    simpa only [mul_add,mul_assoc] using hx)
  rw [integral_add hm ha,integral_mul_const,integral_mul_const] at h
  exact h

theorem fundamental (hs : 0 < s) (hf : IsBinary f) (m : ℕ) {c : ℝ} (hc : c ≤ 1) :
    kNeutralFloor s m + kNeutralMu s m * (density f-kDensity m) -
      (kNeutralM s + 9*c*kNeutralMargin s)/2 * (density f-kDensity m)^2 +
      c*kNeutralMargin s*kLoss f m / (4*volume L) ≤ neutralEnergy s f := by
  have hv := volume_pos L
  rw [neutralEnergy, le_div_iff₀ (mul_pos (by norm_num) hv)]
  refine le_trans ?_ (ordered_lower hs hc hf)
  apply le_of_eq
  rw [kLoss_sum hf]
  unfold kNeutralFloor kNeutralMu kDensity Neutral.cm lossCoeff
  field_simp
  ring

end KNeutral

theorem kNeutralMargin_pos (hs : 0 < s) : 0 < kNeutralMargin s := KNeutral.margin_pos hs

theorem kNeutralCurvature_nonneg (hs : 0 < s) : 0 ≤ kNeutralCurvature s :=
  KNeutral.curvature_nonneg hs

theorem kNeutral_at_density (hs : 0 < s) (hf : IsBinary f) {m : ℕ}
    (hd : density f = kDensity m) :
    kNeutralFloor s m + kNeutralMargin s * kLoss f m / (4*volume L) ≤ neutralEnergy s f := by
  have h := KNeutral.fundamental hs hf m (le_refl (1:ℝ))
  simpa only [hd,sub_self,mul_zero,one_mul,zero_pow (by decide : (2:ℕ)≠0),
    add_zero,sub_zero] using h

theorem kNeutral_bound (hs : 0 < s) (hf : IsBinary f) (m : ℕ) :
    kNeutralFloor s m + kNeutralMu s m * (density f-kDensity m) +
      kNeutralCurvature s * (density f-kDensity m)^2 +
      kNeutralMargin s*kLoss f m / (12*volume L) ≤ neutralEnergy s f := by
  exact le_trans (le_of_eq (by unfold kNeutralCurvature;ring))
    (KNeutral.fundamental hs hf m (by norm_num : (1:ℝ)/3 ≤ 1))

end Stripe

