import Stripe.TripleBase
import Stripe.KTrig
import Stripe.FullHigh
import Stripe.Vertical

/-!
# Nonlinear supporting functions at the stripe wave vectors

This step retains the exponential envelope of both Poisson cosets.
The common reduction of the Brillouin zone is used only for affine
supports. An elementary tangent inequality recovers every power.
-/
noncomputable section
namespace Stripe
open Real Poisson
namespace FullLow

theorem envelope {t : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10) (h v : ℝ) :
    theta t π 0 * Vertical.S t h v ≤ theta t (π-h+v) (π-h-v) := by
  have h3 : 0 < 3*t := by positivity
  have hA : mainWeight t * exp (-(h^2/3+v^2)/t) * cosh (2*π*h/(3*t)) ≤
      peaks (3*t) (π-h) * peaks t v := by
    have ha := half_lower h3 (-h)
    rw [neg_sq,mul_neg,neg_div (3*t) (2*π*h),cosh_neg,← sub_eq_add_neg] at ha
    refine le_trans (le_of_eq ?_) (mul_le_mul ha (row_lower ht v)
      (mul_nonneg (peaks_pos ht _).le (exp_pos _).le) (peaks_pos h3 _).le)
    rw [show -(h^2/3+v^2)/t = -(h^2)/(3*t) + -(v^2)/t by ring,exp_add,mainWeight]
    ring
  have hB : otherWeight t * exp (-(h^2/3+v^2)/t) ≤ peaks (3*t) (-h) * peaks t (π+v) := by
    have ha := row_lower h3 (-h)
    rw [neg_sq] at ha
    have hb : peaks t π * exp (-(v^2)/t) ≤ peaks t (π+v) :=
      (le_mul_of_one_le_right (mul_nonneg (peaks_pos ht _).le (exp_pos _).le)
        (one_le_cosh _)).trans (half_lower ht v)
    refine le_trans (le_of_eq ?_) (mul_le_mul ha hb
      (mul_nonneg (peaks_pos ht _).le (exp_pos _).le) (peaks_pos h3 _).le)
    rw [show -(h^2/3+v^2)/t = -(h^2)/(3*t) + -(v^2)/t by ring,exp_add,otherWeight]
    ring
  have hp : 0 ≤ mainWeight t-99*otherWeight t := by
    linarith only [weight_gap ht ht',otherWeight_pos ht]
  have hc := mul_nonneg (mul_nonneg hp (exp_pos (-(h^2/3+v^2)/t)).le)
    (sub_nonneg.mpr (one_le_cosh (2*π*h/(3*t))))
  rw [theta_stripe ht,theta_chart ht,mul_assoc,Vertical.S]
  apply mul_le_mul_of_nonneg_left _ (pref_pos ht).le
  linarith only [hA,hB,hc]

theorem tangent {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ∃ a : ℝ, ∀ z : ℝ, 0 ≤ z → p^n+a*(z-p) ≤ z^n := by
  induction n with
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨p*a+p^n,?_⟩
    intro z hz
    have h : 0 ≤ (z^n-p^n)*(z-p) := by
      rcases le_total p z with he|he
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp he n)) (sub_nonneg.mpr he)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hz he n))
          (sub_nonpos.mpr he)
    rw [pow_succ,pow_succ]
    linarith only [h,mul_le_mul_of_nonneg_left (ha z hz) hp]

theorem from_sector {t b : ℝ} (ht : 0 < t) (n : ℕ)
    (hs : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t π 0 * (nn (π-h+v) (π-h-v) + 3)^n +
        b * defect (π-h+v) (π-h-v) ≤ theta t (π-h+v) (π-h-v)) :
    TripleSupport (gauss t) n b := by
  intro x y
  let p := nn x y + 3
  obtain ⟨a,ha⟩ := tangent (p := nn x y + 3) (K.X_nonneg x y) n
  have h : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t π 0 * (p^n+a*(1-p)) ≤ Chamber.score t (theta t π 0*a) b (π-h+v) (π-h-v) := by
    intro h v hh hv hc
    have he := mul_le_mul_of_nonneg_left (ha (nn (π-h+v) (π-h-v)+3) (K.X_nonneg (π-h+v) (π-h-v))) (thetaM_pos ht).le
    unfold Chamber.score p
    linarith only [he,hs h v hh hv hc]
  have hi := Chamber.global_lower t _ _ h x y
  unfold Chamber.score p at hi
  change theta t π 0 * (nn x y + 3)^n + b * defect x y ≤ theta t x y
  linarith only [hi]

theorem nonlinear {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10) (n : ℕ) (hc : 0 < c)
    (hs : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      (1+4*cos v*(cos v-cos h))^n + c*(h^2/3+v^2)/100 ≤ Vertical.S t h v) :
    TripleSupport (gauss t) n (theta t π 0 * c / 1200) := by
  have hp := thetaM_pos ht
  refine from_sector ht n ?_
  intro h v hh hv hvh
  have h1 := mul_le_mul_of_nonneg_left (hs h v hh hv hvh) hp.le
  have h2 := mul_le_mul_of_nonneg_left (Chamber.defect_bound h v) (mul_pos hp hc).le
  rw [show nn (π-h+v) (π-h-v) + 3 = 1+4*cos v*(cos v-cos h) by
    linarith only [nn_chart h v]]
  linarith only [h1,h2,envelope ht ht' h v]

end FullLow
end Stripe
