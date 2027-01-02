import Stripe.NeutralEnergy
import Stripe.Unified

/-!
# Strict positive inverse-power margins

The Gaussian slope and defect margin are bounded by a difference
of two nonzero-frequency symbols. This supplies an integrable
majorant without any estimate near the deleted reciprocal zero mode.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

def neutralAverage (s : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, powerWeight s t * F t

def neutralConstant (s : ℝ) : ℝ := neutralAverage s gaussianMargin / 4

def neutralSlope (s : ℝ) : ℝ := neutralAverage s gaussianSlope

def neutralMin (s : ℝ) : ℝ :=
  neutralAverage s (fun t => min (gaussianSlope t) (gaussianMargin t))

namespace Neutral

theorem margin_test {t : ℝ} (ht : 0 < t) :
    4 * (gaussianSlope t + gaussianMargin t) ≤
    (theta t (π/2) 0 - 1) - (theta t π 0 - 1) := by
  have hn : nn (π/2) 0 = 2 := by norm_num [nn]
  have hd : defect (π/2) 0 = 4 := by norm_num [defect,show 2*(π/2) = π by ring]
  have h := gaussian_supports ht (π/2) 0
  rw [hn,hd] at h
  unfold theta
  linarith only [h]

theorem coefficient {s : ℝ} (hs : 0 < s) {F : ℝ → ℝ} (hm : Measurable F)
    (hb : ∀ t, 0 < t → 0 < F t ∧ F t ≤ gaussianSlope t + gaussianMargin t) :
    IntegrableOn (fun t => powerWeight s t * F t) (Ioi 0) ∧ 0 < neutralAverage s F := by
  have hg : away (π/2) 0 :=
    ⟨by positivity,by linarith [pi_pos],le_rfl,by positivity,by positivity⟩
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < powerWeight s t * F t :=
    mul_pos (powerWeight_pos hs ht) (hb t ht).1
  have hi : IntegrableOn (fun t => powerWeight s t * F t) (Ioi 0) := by
    have hi₁ := integrable_mode hs hg
    have hi₂ := integrable_mode hs away_M
    refine (Integrable.sub hi₁ hi₂).mono'
      ((weight_meas s).mul hm).aestronglyMeasurable ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change ‖powerWeight s t * F t‖ ≤ powerWeight s t * (theta t (π/2) 0 - 1) -
      powerWeight s t * (theta t π 0 - 1)
    rw [Real.norm_eq_abs,abs_of_pos (hp t ht),← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (powerWeight_pos hs ht).le
    have h := hb t ht
    linarith only [margin_test ht,h.1,h.2]
  refine ⟨hi,?_⟩
  have he : Function.support (fun t => powerWeight s t * F t) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hp _ ht).ne'
  unfold neutralAverage
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi,he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hp t ht).le)

theorem margin_weight {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => powerWeight s t * gaussianMargin t) (Ioi 0) ∧
      0 < neutralAverage s gaussianMargin :=
  coefficient hs gaussianMargin_measurable fun _ ht =>
    ⟨gaussianMargin_pos ht,le_add_of_nonneg_left (gaussianSlope_pos ht).le⟩

theorem slope_weight {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => powerWeight s t * gaussianSlope t) (Ioi 0) ∧
      0 < neutralSlope s :=
  coefficient hs gaussianSlope_measurable fun _ ht =>
    ⟨gaussianSlope_pos ht,le_add_of_nonneg_right (gaussianMargin_pos ht).le⟩

theorem min_weight {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => powerWeight s t * min (gaussianSlope t) (gaussianMargin t))
      (Ioi 0) ∧ 0 < neutralMin s :=
  coefficient hs (gaussianSlope_measurable.min gaussianMargin_measurable) fun _ ht =>
    ⟨lt_min (gaussianSlope_pos ht) (gaussianMargin_pos ht),
     (min_le_left _ _).trans (le_add_of_nonneg_right (gaussianMargin_pos ht).le)⟩

end Neutral

theorem neutralConstant_pos {s : ℝ} (hs : 0 < s) : 0 < neutralConstant s :=
  div_pos (Neutral.margin_weight hs).2 (by norm_num)

theorem neutralSlope_pos {s : ℝ} (hs : 0 < s) : 0 < neutralSlope s :=
  (Neutral.slope_weight hs).2

theorem neutralMin_pos {s : ℝ} (hs : 0 < s) : 0 < neutralMin s :=
  (Neutral.min_weight hs).2

end Stripe

