import Stripe.PoissonSum
import Stripe.PoissonRatio
import Stripe.Scalar

/-!
# A supporting nearest-neighbour term and a strict two-step remainder

Each reciprocal coset is factored into two one-dimensional Gaussian rows.
The second coset may lose at most its mass times the dimensionless squared
distance. The first coset supplies a larger positive multiple of that distance.
-/
noncomputable section
namespace Stripe
open Real
namespace Poisson

def pref (t : ℝ) : ℝ := scale (3*t)*scale t/2
def lowSlope (t : ℝ) : ℝ := pref t * mainWeight t * 3/(4*t)
def lowMargin (t : ℝ) : ℝ := pref t * (mainWeight t/100 - otherWeight t)/t

theorem pref_pos {t : ℝ} (ht : 0 < t) : 0 < pref t :=
  div_pos (mul_pos (scale_pos (by positivity)) (scale_pos ht)) (by norm_num)

theorem mainWeight_pos {t : ℝ} (ht : 0 < t) : 0 < mainWeight t :=
  mul_pos (peaks_pos (by positivity) _) (peaks_pos ht _)

theorem otherWeight_pos {t : ℝ} (ht : 0 < t) : 0 < otherWeight t :=
  mul_pos (peaks_pos (by positivity) _) (peaks_pos ht _)

theorem lowSlope_pos {t : ℝ} (ht : 0 < t) : 0 < lowSlope t :=
  div_pos (mul_pos (mul_pos (pref_pos ht) (mainWeight_pos ht)) (by norm_num)) (by positivity)

theorem lowMargin_pos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10) : 0 < lowMargin t :=
  div_pos (mul_pos (pref_pos ht) (sub_pos.mpr (weight_gap ht ht'))) ht

theorem main_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10)
    (h v : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v) (htri : h+3*v ≤ π) :
    mainWeight t * (1 + (3 * cos v * (cos v - cos h) + (h^2/3+v^2)/100)/t) ≤
      peaks (3*t) (π-h) * peaks t v := by
  have h3 : 0 < 3*t := by positivity
  have ha := half_lower h3 (-h)
  rw [neg_sq,mul_neg,neg_div (3*t) (2*π*h),cosh_neg,← sub_eq_add_neg] at ha
  have hb := row_lower ht v
  have hc := poisson_scalar t h v ht ht' hh (by linarith) hv (by linarith) htri
  refine (mul_le_mul_of_nonneg_left hc (mainWeight_pos ht).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul ha hb
    (mul_nonneg (peaks_pos ht _).le (exp_pos _).le) (peaks_pos h3 _).le)
  rw [show -(h^2/3+v^2)/t = -(h^2)/(3*t) + -(v^2)/t by ring,exp_add,mainWeight]
  ring

theorem other_lower {t : ℝ} (ht : 0 < t) (h v : ℝ) :
    otherWeight t * (1 - (h^2/3+v^2)/t) ≤ peaks (3*t) (-h) * peaks t (π+v) := by
  have h3 : 0 < 3*t := by positivity
  have ha := row_lower h3 (-h)
  rw [neg_sq] at ha
  have hb : peaks t π * exp (-(v^2)/t) ≤ peaks t (π+v) := by
    refine le_trans ?_ (half_lower ht v)
    exact le_mul_of_one_le_right (mul_nonneg (peaks_pos ht _).le (exp_pos _).le) (one_le_cosh _)
  have hc : 1 - (h^2/3+v^2)/t ≤ exp (-(h^2/3+v^2)/t) := by
    rw [neg_div]
    linarith only [add_one_le_exp (-((h^2/3+v^2)/t))]
  refine (mul_le_mul_of_nonneg_left hc (otherWeight_pos ht).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul ha hb
    (mul_nonneg (peaks_pos ht _).le (exp_pos _).le) (peaks_pos h3 _).le)
  rw [show -(h^2/3+v^2)/t = -(h^2)/(3*t) + -(v^2)/t by ring,exp_add,otherWeight]
  ring

theorem theta_chart {t : ℝ} (ht : 0 < t) (h v : ℝ) :
    theta t (π-h+v) (π-h-v) = pref t *
      (peaks (3*t) (π-h) * peaks t v + peaks (3*t) (-h) * peaks t (π+v)) := by
  unfold pref
  linarith only [split_peaks ht h v]

theorem theta_stripe {t : ℝ} (ht : 0 < t) :
    theta t π 0 = pref t * (mainWeight t + otherWeight t) := by
  have h := theta_chart ht 0 0
  have hh : theta t π π = theta t π 0 := (gauss_equalM t).2
  simpa only [sub_zero,add_zero,neg_zero,hh,mainWeight,otherWeight] using h

theorem nn_chart (h v : ℝ) :
    nn (π-h+v) (π-h-v) + 2 = 4*cos v*(cos v-cos h) := by
  unfold nn
  rw [show π-h+v-(π-h-v) = 2*v by ring, cos_two_mul,
    show π-h+v = π-(h-v) by ring,show π-h-v = π-(h+v) by ring,
    cos_pi_sub,cos_pi_sub,cos_sub,cos_add]
  ring

theorem sector_bound (t : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (h v : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v) (htri : h+3*v ≤ π) :
    theta t π 0 + (lowSlope t * (nn (π-h+v) (π-h-v) + 2) +
      lowMargin t * (h^2/3 + v^2)) ≤ theta t (π-h+v) (π-h-v) := by
  rw [theta_chart ht,theta_stripe ht,nn_chart,lowSlope,lowMargin]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add (main_lower ht ht' h v hh hv htri) (other_lower ht h v)) (pref_pos ht).le)
  ring

end Poisson
open Poisson

theorem poisson_bound (t : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t π 0 + (A * (nn (π-h+v) (π-h-v) + 2) + B * (h^2/3 + v^2)) ≤
        theta t (π-h+v) (π-h-v) :=
  ⟨_,_,lowSlope_pos ht, lowMargin_pos ht ht', sector_bound t ht ht'⟩

end Stripe
