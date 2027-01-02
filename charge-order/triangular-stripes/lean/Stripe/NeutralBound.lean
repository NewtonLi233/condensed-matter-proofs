import Stripe.NeutralCoefficients

/-!
# Neutral inverse-power inequality on every finite cell

Only the nonzero-frequency margin is integrated. Neither the average
of theta(t,0,0) nor the bare real-space inverse power needs to exist.
-/
noncomputable section
namespace Stripe
open Real Finset MeasureTheory Set
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {s : ℝ}

namespace Neutral

def cm (f : Cell L → ℝ) := volume L * density f * (1-density f)
def ca (f : Cell L → ℝ) := 2 * (NN f + volume L * (density f - 4*density f^2))
def cb (f : Cell L → ℝ) := defects f / 2

theorem gaussian_lower {t : ℝ} (ht : 0 < t) (hf : IsBinary f) :
    (theta t π 0 - 1) * cm f + gaussianSlope t * ca f +
      gaussianMargin t * cb f ≤ neutralGaussian t f := by
  have h := gas_bound_slack (gauss_summable ht) (gaussian_supports ht) hf
  unfold gasFloor at h
  unfold theta cm ca cb neutralGaussian
  unfold theta
  linarith only [h]

theorem ordered_lower (hs : 0 < s) (hf : IsBinary f) :
    neutralSymbol s π 0 * cm f + neutralSlope s * ca f +
      neutralAverage s gaussianMargin * cb f ≤
    ∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f := by
  let m := fun t : ℝ => powerWeight s t * (theta t π 0 - 1)
  let a := fun t : ℝ => powerWeight s t * gaussianSlope t
  let b := fun t : ℝ => powerWeight s t * gaussianMargin t
  have hm := Integrable.mul_const (integrable_mode hs away_M) (cm f)
  have ha := Integrable.mul_const (slope_weight hs).1 (ca f)
  have hb := Integrable.mul_const (margin_weight hs).1 (cb f)
  have hfront : IntegrableOn (fun t => m t * cm f + a t * ca f) (Ioi 0) :=
    hm.add ha
  have hall : IntegrableOn (fun t => m t * cm f + a t * ca f + b t * cb f) (Ioi 0) :=
    Integrable.add hfront hb
  have h := setIntegral_mono_on hall (neutral_integrable hs hf) measurableSet_Ioi (by
    intro t ht
    have hx := mul_le_mul_of_nonneg_left (gaussian_lower ht hf) (powerWeight_pos hs ht).le
    simpa only [m,a,b,mul_add,mul_assoc] using hx)
  rw [integral_add hfront hb,integral_add hm ha,integral_mul_const,integral_mul_const,
    integral_mul_const] at h
  exact h

end Neutral

/-- Full triangle packing slack, uniform in the linear cell size. -/
theorem neutral_bound (hs : 0 < s) (hf : IsBinary f) :
    neutralFloor s (density f) +
      neutralSlope s * (NN f / volume L + density f - 4*density f^2) +
      neutralConstant s * defects f / volume L ≤ neutralEnergy s f := by
  have hv := volume_pos L
  rw [neutralEnergy, le_div_iff₀ (mul_pos (by norm_num) hv)]
  refine le_trans ?_ (Neutral.ordered_lower hs hf)
  apply le_of_eq
  unfold neutralFloor neutralConstant Neutral.cm Neutral.ca Neutral.cb
  field_simp
  ring

theorem neutral_periodTwo (hf : IsBinary f) (hp : periodTwo f) :
    neutralEnergy s f = neutralFloor s (density f) := by
  have he : (∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f) =
      ∫ t : ℝ in Ioi 0,
        powerWeight s t * (theta t π 0 - 1) * Neutral.cm f := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    change powerWeight s t * neutralGaussian t f =
      powerWeight s t * (theta t π 0 - 1) * Neutral.cm f
    rw [neutralGaussian,energy_periodTwo (gauss_summable ht) (gauss_equalM t) hf hp]
    unfold theta Neutral.cm
    ring
  rw [neutralEnergy,he,integral_mul_const]
  change neutralSymbol s π 0 * Neutral.cm f / (2*volume L) = _
  unfold neutralFloor Neutral.cm
  have hv := volume_pos L
  field_simp
  ring

theorem neutral_excess (hs : 0 < s) (hf : IsBinary f) (hd : commensurate (density f)) :
    neutralFloor s (density f) + neutralConstant s * defects f / volume L ≤
      neutralEnergy s f := by
  have h0 : 0 ≤ NN f / volume L + density f - 4*density f^2 := by
    have h := (le_div_iff₀ (volume_pos L)).mpr
      (show nnFloor (density f) * volume L ≤ NN f by rw [mul_comm];exact NN_bound hf)
    have he : nnFloor (density f) + density f - 4*density f^2 = 0 := by
      rcases hd with hh|hh|hh <;> rw [hh] <;> norm_num [nnFloor,max_def]
    linarith
  have hx := mul_nonneg (neutralSlope_pos hs).le h0
  linarith only [hx,neutral_bound hs hf]

theorem neutral_eq_iff (hs : 0 < s) (hf : IsBinary f) (hd : commensurate (density f)) :
    neutralEnergy s f = neutralFloor s (density f) ↔ periodTwo f := by
  constructor
  · intro he
    have hu := neutral_excess hs hf hd
    rw [he] at hu
    by_contra h
    have hz : defects f ≠ 0 := fun hh => h ((defects_zero_iff _).mp hh)
    have hpos := div_pos
      (mul_pos (neutralConstant_pos hs) (lt_of_le_of_ne (defects_nonneg f) hz.symm))
      (volume_pos L)
    linarith only [hu,hpos]
  · exact neutral_periodTwo hf

end Stripe

