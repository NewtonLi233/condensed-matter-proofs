import Stripe.Vertical
import Stripe.VerticalMidPoly
import Stripe.Scalar

/-!
# Complementary chamber with P ≥ 1

At the endpoint t = 3/4 the same horizontal coefficient 131/20
works for both scalar inequalities. Convexity in inverse time then
extends the endpoint estimate downwards.
-/
noncomputable section
namespace Stripe.VerticalMid
open Real Small Set
variable {t u h v : ℝ}

theorem factor_le (hh : 0 ≤ h) :
    factor (h^2) ≤ 99/100 * cosh (2*π*h/(3*(3/4))) + 1/100 := by
  let r := 11/4*h
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : r ≤ 2*π*h/(3*(3/4)) := by
    rw [le_div_iff₀ (by norm_num)]
    unfold r
    linarith only [hh,mul_le_mul_of_nonneg_right (le_of_lt pi_gt_d2) hh]
  have he : factor (h^2) = 99/100 *
      (∑ n ∈ Finset.range 6, r^(2*n)/(Nat.factorial (2*n) : ℝ)) + 1/100 := by
    unfold factor r
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  have hh' : cosh r ≤ cosh (2*π*h/(3*(3/4))) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg hr,abs_of_nonneg (hr.trans ha)]
    exact ha
  rw [he]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ hh'
  rw [Real.cosh_eq_tsum]
  exact Summable.sum_le_tsum _ (fun _ _ => by positivity) (Real.hasSum_cosh r).summable

theorem horizontal_le (hh : 0 ≤ h) (hh' : h ≤ π) :
    1 + 131/20*(1-cos h) ≤ exp (-(4*h^2/9)) *
      (99/100 * cosh (2*π*h/(3*(3/4))) + 1/100) := by
  let z := 2*h^2/9
  have hz : 0 ≤ z := by unfold z; positivity
  have hh2 := h_sq_le hh hh'
  have hn := cert_N z hz (by unfold z; linarith)
  have hf : 0 ≤ factor (h^2) := by unfold factor; positivity
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (pade_lower _ hz) 2) hf
  rw [mul_pow, sq (exp _),←exp_add,show -z + -z = -(4*h^2/9) by unfold z;ring] at he
  have hp := horizontal_poly (h^2) (sq_nonneg _) hh2
  have hl := mul_le_mul_of_nonneg_left (one_minus_cos_upper h hh)
    (by norm_num : (0:ℝ)≤131/20)
  refine (add_le_add le_rfl hl).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (factor_le hh) (exp_pos _).le))
  refine le_of_mul_le_mul_left ?_ (pow_pos (posD_pos z hz) 2)
  unfold z at he ⊢
  linarith only [hp,he]

theorem vertical_le (hv : 0 ≤ v) (hv' : v ≤ π/4) :
    1+4*cos v*(cos v-1)+v^2/100 ≤ exp (-(4*v^2/3)) ∧
    4*cos v+1/60 ≤ exp (-(4*v^2/3)) * (131/20) := by
  have hu : v^2 ≤ 5/8 := by
    have h := pow_le_pow_left₀ hv hv' 2
    linarith only [h,h_sq_le pi_pos.le (le_refl π)]
  have hc : 1/2 ≤ cos v := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hv (by linarith [pi_pos]) (by linarith [pi_pos])
  have hq := cos_small_upper v hv
  have hm := mul_nonneg (sub_nonneg.mpr hq)
    (by linarith only [hc,hq] : 0 ≤ cUp (v^2) + cos v - 1)
  have ht : 0 ≤ 4*v^2/3 := by positivity
  have he := pade_lower _ ht
  constructor
  · refine le_trans (b := 1+4*cUp (v^2)*(cUp (v^2)-1)+v^2/100) (by linarith only [hm]) ?_
    refine le_of_mul_le_mul_left ?_ (posD_pos _ ht)
    linarith only [he,constant_poly _ (sq_nonneg _) hu]
  · refine le_trans (b := 4*cUp (v^2)+1/60) (by linarith only [hq]) ?_
    refine le_of_mul_le_mul_left ?_ (posD_pos _ ht)
    linarith only [he,linear_poly _ (sq_nonneg _) hu]

theorem endpoint (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (hhv : v ≤ h) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ Vertical.S (3/4) h v := by
  have hh' : h ≤ π := by linarith
  have h1 := mul_le_mul_of_nonneg_left (horizontal_le hh hh')
    (exp_pos (-(4*v^2/3))).le
  have h2 := vertical_le hv (by linarith only [hhv,hc])
  have h3 := mul_le_mul_of_nonneg_right h2.2 (sub_nonneg.mpr (cos_le_one h))
  rw [Vertical.S,show -(h^2/3+v^2)/(3/4) = -(4*v^2/3) + -(4*h^2/9) by ring,exp_add]
  linarith only [h1,h2.1,h3,q_lower hh hh']

private theorem exp_le (x : ℝ) (ht : 0 < t) (htu : t ≤ u) :
    u*(exp (x/u)-1) ≤ t*(exp (x/t)-1) := by
  have hu := ht.trans_le htu
  have ha : 0 ≤ t/u := by positivity
  have hb : 0 ≤ 1-t/u := sub_nonneg.mpr ((div_le_one hu).mpr htu)
  have he := convexOn_exp.2 (Set.mem_univ (x/t)) (Set.mem_univ (0:ℝ)) ha hb (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at he
  rw [show t/u*(x/t)=x/u by field_simp; ring] at he
  have h := mul_le_mul_of_nonneg_left he hu.le
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hu.ne',mul_sub,mul_div_cancel₀ _ hu.ne'] at h
  linarith only [h]

theorem secant (h v : ℝ) (ht : 0 < t) (htu : t ≤ u) :
    u*(Vertical.S u h v-1) ≤ t*(Vertical.S t h v-1) := by
  have h1 := exp_le (-(h^2/3+v^2)+2*π*h/3) ht htu
  have h2 := exp_le (-(h^2/3+v^2)-2*π*h/3) ht htu
  have h3 := exp_le (-(h^2/3+v^2)) ht htu
  have he (r : ℝ) : Vertical.S r h v =
      99/100 * (exp (-(h^2/3+v^2)/r) * cosh (2*π*h/(3*r))) +
        1/100 * exp (-(h^2/3+v^2)/r) := by unfold Vertical.S;ring
  rw [he,he,pair_as_exp,pair_as_exp]
  linarith only [h1,h2,h3]

theorem lower_of_pos (ht : 0 < t) (ht' : t ≤ 3/4)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (hhv : v ≤ h) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ Vertical.S t h v := by
  have hv' : 1/2 ≤ cos v := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hv (by linarith [pi_pos]) (by linarith [pi_pos])
  have h0 : 0 ≤ cos v - cos h :=
    sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hv (by linarith) hhv)
  have he := endpoint hh hv hc hhv
  have hh' : 0 ≤ Vertical.S (3/4) h v-1 := by
    linarith only [he,mul_nonneg (by linarith only [hv'] : 0 ≤ cos v) h0,sq_nonneg h,sq_nonneg v]
  have hm := (mul_le_mul_of_nonneg_right ht' hh').trans (secant h v ht ht')
  exact he.trans ((sub_le_sub_iff_right 1).mp (le_of_mul_le_mul_left hm ht))

theorem lower (ht : 3/5 ≤ t) (ht' : t ≤ 3/4)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (hhv : v ≤ h) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ Vertical.S t h v :=
  lower_of_pos (by linarith only [ht]) ht' hh hv hc hhv

theorem chamber (ht : 3/5 ≤ t) (ht' : t ≤ 3/4)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    1+4*cos v*(cos v-cos h)+(h^2/3+v^2)/100 ≤ Vertical.S t h v := by
  rcases le_total h v with hhv|hhv
  · exact Vertical.lower ht ht' hh hv hc hhv
  · exact lower ht ht' hh hv hc hhv

end Stripe.VerticalMid
