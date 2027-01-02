import Stripe.OffsetBlend
import Stripe.PoissonLine

/-!
# Poisson summation for the off-center sheet

Use a single denominator d for the total gate spacing. The transverse
series has a factor sin²(π n ξ). In image space it is the difference of
the unshifted heat sum and its translate by ξ in units of one image pair.
-/
noncomputable section
namespace Stripe
open Real Poisson

def offsetPulse (d ξ t : ℝ) (n : ℤ) : ℝ :=
  exp (-(4*d^2*t)*((n:ℝ)-ξ)^2)

namespace Offset

def parameter (d t : ℝ) : ℝ := π^2/(d^2*t)

theorem parameter_pos {d t : ℝ} (hd : 0 < d) (ht : 0 < t) : 0 < parameter d t := by
  unfold parameter
  positivity

theorem mode_difference (d ξ t : ℝ) (n : ℤ) :
    2 * offsetMode d ξ t n =
    wave (parameter d t) 0 n - wave (parameter d t) (2*π*ξ) n := by
  let x := π*(n:ℝ)*ξ
  have hc : cos ((n:ℝ)*(2*π*ξ)) = 1 - 2*sin (π*n*ξ)^2 := by
    rw [show (n:ℝ)*(2*π*ξ) = x+x by unfold x;ring,cos_add]
    change cos x*cos x - sin x*sin x = 1-2*sin x^2
    nlinarith only [sin_sq_add_cos_sq x]
  have he : -(parameter d t/4)*(n:ℝ)^2 = -(π^2*(n:ℝ)^2/(4*d^2*t)) := by
    unfold parameter
    ring
  rw [offsetMode,wave,wave,hc,he,mul_zero,cos_zero]
  ring

theorem peak_pulse {d t : ℝ} (_hd : 0 < d) (_ht : 0 < t) (ξ : ℝ) (n : ℤ) :
    peak (parameter d t) (2*π*ξ) n = offsetPulse d ξ t n := by
  unfold peak parameter offsetPulse
  congr 1
  field_simp
  ring

theorem pulse_summable {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) :
    Summable (offsetPulse d ξ t) := by
  refine (peak_sum (parameter_pos hd ht) (2*π*ξ)).congr ?_
  exact peak_pulse hd ht ξ

theorem peaks_pulses {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) :
    peaks (parameter d t) (2*π*ξ) = ∑' n, offsetPulse d ξ t n :=
  tsum_congr (peak_pulse hd ht ξ)

theorem scale_eq {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    scale (parameter d t) = (2*d*t)*powerWeight (1/2) t := by
  have he : parameter d t/(4*π) = π / ((2*d)^2 * t) := by
    unfold parameter
    field_simp
    ring
  rw [scale,he,←Real.sqrt_eq_rpow,Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    powerWeight,Real.Gamma_one_half_eq,show (1:ℝ)/2-1 = -(1/2) by ring,
    Real.rpow_neg ht.le,←Real.sqrt_eq_rpow]
  have hπ := Real.sqrt_pos_of_pos Real.pi_pos
  have h0 := Real.sqrt_pos_of_pos ht
  field_simp
  rw [show 2*d*√t*(√t*√π) = 2*d*(√t)^2*√π by ring,Real.sq_sqrt ht.le]

end Offset

theorem offsetWeight_poisson {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) :
    offsetWeight d ξ t = powerWeight (1/2) t *
      ∑' n : ℤ, (offsetPulse d 0 t n - offsetPulse d ξ t n) := by
  let e := Offset.parameter d t
  have he := Offset.parameter_pos hd ht
  have hw : 2 * ∑' n : ℤ, offsetMode d ξ t n =
      waves e 0 - waves e (2*π*ξ) := by
    rw [←tsum_mul_left,waves,waves,← (wave_sum he _).tsum_sub (wave_sum he _)]
    exact tsum_congr (Offset.mode_difference d ξ t)
  have h0 : peaks e 0 = ∑' n, offsetPulse d 0 t n := by
    simpa only [mul_zero] using Offset.peaks_pulses hd ht 0
  rw [waves_eq he,waves_eq he,h0,Offset.peaks_pulses hd ht,Offset.scale_eq hd ht] at hw
  rw [offsetWeight,(Offset.pulse_summable hd ht 0).tsum_sub (Offset.pulse_summable hd ht ξ)]
  field_simp
  linarith only [hw]

end Stripe

