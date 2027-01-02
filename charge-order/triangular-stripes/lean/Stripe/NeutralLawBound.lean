import Stripe.NeutralLawCut

/-!
# Integrable comparison functions for the neutral stationary problem

The test frequencies M and K are away from the reciprocal zero mode.
Their self-subtracted transforms and the supporting coefficients are
integrable for every positive Mellin exponent. The competitor need not be.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {s : ℝ} {m : ℕ}

def neutralLawBound (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) (m : ℕ) : ℝ :=
  neutralFloor s (refDensity m) + neutralMin s / 4 * lawLoss μ F m +
    neutralConstant s / 2 * lawDefect μ F

def kNeutralLawBound (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) (m : ℕ) : ℝ :=
  kNeutralFloor s m + kNeutralMargin s / 4 * kLawLoss μ F m

def neutralModeTerm (s x y ν t : ℝ) : ℝ :=
  (powerWeight s t * (theta t x y - 1)) * (ν*(1-ν)/2)

theorem neutralModeTerm_integrable {x y : ℝ} (hs : 0 < s) (h : Neutral.away x y) (ν : ℝ) :
    IntegrableOn (neutralModeTerm s x y ν) (Ioi 0) :=
  Integrable.mul_const (Neutral.integrable_mode hs h) _

theorem neutralModeTerm_integral (s x y ν : ℝ) :
    (∫ t in Ioi 0, neutralModeTerm s x y ν t) = neutralSymbol s x y * ν * (1-ν)/2 := by
  unfold neutralModeTerm neutralSymbol
  rw [integral_mul_const]
  ring

def lawMinorant (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  neutralModeTerm s π 0 (refDensity m) t +
    (powerWeight s t * min (gaussianSlope t) (gaussianMargin t)) * (lawLoss μ F m / 4) +
    (powerWeight s t * gaussianMargin t) * (lawDefect μ F / 8)

def kLawMinorant (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  neutralModeTerm s Kx Ky (kDensity m) t +
    (powerWeight s t * cornerMargin t) * (kLawLoss μ F m / 4)

theorem lawMinorant_integrable (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    IntegrableOn (lawMinorant μ F s m) (Ioi 0) :=
  Integrable.add (Integrable.add (neutralModeTerm_integrable hs Neutral.away_M _)
    (Integrable.mul_const (Neutral.min_weight hs).1 _))
    (Integrable.mul_const (Neutral.margin_weight hs).1 _)

theorem kLawMinorant_integrable (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    IntegrableOn (kLawMinorant μ F s m) (Ioi 0) :=
  Integrable.add (neutralModeTerm_integrable hs KNeutral.corner_away _)
    (Integrable.mul_const (KNeutral.margin_integrable hs) _)

theorem lawMinorant_integral (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    (∫ t in Ioi 0, lawMinorant μ F s m t) = neutralLawBound μ F s m := by
  have h₁ := neutralModeTerm_integrable hs Neutral.away_M (refDensity m)
  have h₂ := Integrable.mul_const (Neutral.min_weight hs).1 (lawLoss μ F m/4)
  have h₃ := Integrable.mul_const (Neutral.margin_weight hs).1 (lawDefect μ F/8)
  have h₁₂ : IntegrableOn (fun t => neutralModeTerm s π 0 (refDensity m) t +
      powerWeight s t * min (gaussianSlope t) (gaussianMargin t) * (lawLoss μ F m/4))
      (Ioi 0) := Integrable.add h₁ h₂
  unfold lawMinorant
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂,integral_mul_const,integral_mul_const,
    neutralModeTerm_integral]
  unfold neutralLawBound neutralFloor neutralMin neutralConstant neutralAverage
  ring

theorem kLawMinorant_integral (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    (∫ t in Ioi 0, kLawMinorant μ F s m t) = kNeutralLawBound μ F s m := by
  have h₁ := neutralModeTerm_integrable hs KNeutral.corner_away (kDensity m)
  have h₂ := Integrable.mul_const (KNeutral.margin_integrable hs) (kLawLoss μ F m/4)
  unfold kLawMinorant
  rw [integral_add h₁ h₂,integral_mul_const,neutralModeTerm_integral]
  unfold kNeutralLawBound kNeutralFloor kNeutralM kNeutralMargin neutralAverage
  ring

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem neutralLaw_integrand_lower (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) (t : ℝ) (ht : 0 < t) :
    lawMinorant μ F s m t ≤ neutralLawIntegrand μ F s t := by
  have hg := h.law_gap (gauss_summable ht) (gaussianSlope_pos ht).le
    (gaussianMargin_pos ht).le (gaussian_supports ht) h1 h3
  rw [hd,sub_self,mul_zero,add_zero] at hg
  have hw := mul_le_mul_of_nonneg_left hg (powerWeight_pos hs ht).le
  rw [neutralLawIntegrand,hd]
  unfold lawMinorant neutralModeTerm theta
  unfold refEnergy gapDelta at hw
  linarith only [hw]

theorem kNeutralLaw_integrand_lower (hs : 0 < s) (hd : lawDensity μ F = kDensity m)
    (t : ℝ) (ht : 0 < t) :
    kLawMinorant μ F s m t ≤ neutralLawIntegrand μ F s t := by
  have hg := h.kLaw_gap (gauss_summable ht) (cornerMargin_pos ht).le (corner_supports ht) m
  rw [hd,sub_self,mul_zero,add_zero] at hg
  have hw := mul_le_mul_of_nonneg_left hg (powerWeight_pos hs ht).le
  rw [neutralLawIntegrand,hd]
  unfold kLawMinorant neutralModeTerm theta
  unfold kEnergy at hw
  linarith only [hw]

theorem neutralLaw_lower (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) :
    HeatLower (neutralLawCut μ F s) (neutralLawBound μ F s m) :=
  heatCut_lower (h.heat_window_integrable hs) (lawMinorant_integrable μ F hs m)
    (h.neutralLaw_integrand_lower hs h1 h3 hd) (lawMinorant_integral μ F hs m)

theorem kNeutralLaw_lower (hs : 0 < s) (hd : lawDensity μ F = kDensity m) :
    HeatLower (neutralLawCut μ F s) (kNeutralLawBound μ F s m) :=
  heatCut_lower (h.heat_window_integrable hs) (kLawMinorant_integrable μ F hs m)
    (h.kNeutralLaw_integrand_lower hs hd) (kLawMinorant_integral μ F hs m)

end StationaryBinary
end Stripe
