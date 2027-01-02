import Stripe.VerticalPoly
import Stripe.ScalarAnalytic
import Stripe.ScalarCos

/-!
# A vertical-sector estimate for the nearest images

The exponent and the hyperbolic factor are bounded at opposite
endpoints of the temperature interval. The constraint h ≤ v and the
chamber edge imply 7h² + 9v² ≤ π², the triangle used in the certificate.
-/
noncomputable section
namespace Stripe.Vertical
open Real
variable {t h v : ℝ}

def S (t h v : ℝ) :=
  exp (-(h^2/3+v^2)/t) * (99/100 * cosh (2*π*h/(3*t)) + 1/100)

theorem upper_trig (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ target (h^2) (v^2) := by
  have hv' : v ≤ π/3 := by linarith
  have hl : 1/2 ≤ cos v := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hv (by linarith [pi_pos]) hv'
  have hu := Small.cos_small_upper v hv
  have hr : 0 ≤ Small.cUp (v^2) + cos v - cos h := by linarith only [hl,hu,cos_le_one h]
  have h1 := mul_nonneg (sub_nonneg.mpr hu) hr
  have h2 := mul_nonneg (by linarith only [hl,hu] : 0 ≤ Small.cUp (v^2))
    (sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x := h)))
  unfold target
  linarith only [h1,h2]

theorem core_lower (ht : 0 < t) (ht' : t ≤ 3/4) (hh : 0 ≤ h) :
    core (h^2) ≤ 99/100 * cosh (2*π*h/(3*t)) + 1/100 := by
  let r := 11/4*h
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : r ≤ 2*π*h/(3*t) := by
    rw [le_div_iff₀ (by positivity)]
    unfold r
    linarith only [hh,mul_le_mul_of_nonneg_right ht' hh,
      mul_le_mul_of_nonneg_right (le_of_lt pi_gt_d2) hh]
  have he : core (h^2) = 99/100 *
      (∑ n ∈ Finset.range 3, r^(2*n)/(Nat.factorial (2*n) : ℝ)) + 1/100 := by
    unfold core r
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  have hh' : cosh r ≤ cosh (2*π*h/(3*t)) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg hr,abs_of_nonneg (hr.trans ha)]
    exact ha
  rw [he]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ hh'
  rw [Real.cosh_eq_tsum]
  exact Summable.sum_le_tsum _ (fun _ _ => by positivity) (Real.hasSum_cosh r).summable

theorem lower (ht : 3/5 ≤ t) (ht' : t ≤ 3/4)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (hhv : h ≤ v) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ S t h v := by
  have ht0 : 0 < t := by linarith
  have hd : 16*h^2 + 9*(v^2-h^2) ≤ 10 := by
    have he := pow_le_pow_left₀ (by positivity) hc 2
    nlinarith only [he,Small.h_sq_le pi_pos.le (le_refl π),
      mul_le_mul_of_nonneg_left hhv hh]
  have hu := cert (h^2) (v^2-h^2) (sq_nonneg _)
    (sub_nonneg.mpr (pow_le_pow_left₀ hh hhv 2)) hd
  rw [add_sub_cancel] at hu
  let z := arg (h^2) (v^2)
  have hz : 0 ≤ z := by unfold z arg; positivity
  have he : exp (-z) ≤ exp (-(h^2/3+v^2)/t) := by
    rw [exp_le_exp,neg_div,neg_le_neg_iff]
    unfold z arg
    rw [show (h^2/3+v^2)*5/3 = (h^2/3+v^2)/(3/5) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) ht
  have hn : 0 ≤ core (h^2) := by unfold core; positivity
  refine (upper_trig hh hv hc).trans (le_trans ?_ (mul_le_mul he (core_lower ht0 ht' hh)
    hn (exp_pos _).le))
  apply le_of_mul_le_mul_right _ (Small.posD_pos z hz)
  exact hu.trans ((mul_le_mul_of_nonneg_right (Small.pade_lower z hz) hn).trans_eq
    (mul_right_comm _ _ _))

end Stripe.Vertical
