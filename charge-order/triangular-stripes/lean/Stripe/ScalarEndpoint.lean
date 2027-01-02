import Stripe.ScalarAnalytic
import Stripe.ScalarCos

/-!
# The scalar Poisson bound at t = 11/10

The horizontal estimate is quadratic in q = 1 - cos h.  Its linear
coefficient is split as 63/20 = 31/10 + 1/20.  The latter term gives
the uniform error budget in h².  The remaining quadratic has a positive
discriminant margin in the middle range of v, and is controlled at the
two ends by one-sided bounds.
-/
noncomputable section
namespace Stripe.Small
open Real

theorem horizontal (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ π) :
    11/10 + 63/20*(1-cos h) + 7/10*(1-cos h)^2 ≤
       11/10 * (exp (-(10*h^2/33)) * cosh (2*π*h/(3*(11/10)))) := by
  let x := h^2
  let y := 10*x/33
  let q := 1 - cos h
  let p := qUp x
  let k := cosh (2*π*h/(3*(11/10)))
  have hx : 0 ≤ x := sq_nonneg h
  have hx' : x ≤ 10 := h_sq_le hh hh'
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 31/10 := by unfold y; linarith
  have hn := cert_N y hy hy'
  have hd := posD_pos y hy
  have hq : 0 ≤ q := sub_nonneg.mpr (cos_le_one _)
  have hp : q ≤ p := one_minus_cos_upper h hh
  have hqp : q^2 ≤ p^2 := pow_le_pow_left₀ hq hp 2
  have hk : core x ≤ k := core_le_cosh h hh
  have hk0 : 0 ≤ k := (Real.cosh_pos _).le
  have he : negN y * core x ≤ exp (-y) * posD y * k :=
    (mul_le_mul_of_nonneg_left hk hn).trans
      (mul_le_mul_of_nonneg_right (pade_lower y hy) hk0)
  calc
    _ ≤ 11/10 + 63/20*p + 7/10*p^2 := by
      change 11/10 + 63/20*q + 7/10*q^2 ≤ _
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by norm_num)))
         (mul_le_mul_of_nonneg_left hqp (by norm_num))
    _ ≤ 11/10 * (exp (-y) * k) := by
      refine le_of_mul_le_mul_right ?_ hd
      have H : 0 ≤ 11/10 * (negN y * core x - posD y) -
          (63/20*p + 7/10*p^2)*posD y := cert_h x hx hx'
      linarith only [H,he]

private theorem positive_quadratic (a b c q : ℝ) (hc : 0 < c) (hd : 0 ≤ 4*c*a-b^2) :
    0 ≤ a - b*q + c*q^2 := by
  refine le_of_mul_le_mul_left ?_ hc
  linarith only [hd,sq_nonneg (2*c*q-b)]

theorem polynomial_vertical (x q : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 11/10) (hq : 0 ≤ q)
    (ht : 81/100 ≤ x → q ≤ 1/10) :
    0 ≤ auxA x - auxB x*q + 7/10*negN (10*x/11)*q^2 := by
  have he := cert_E x hx hx'
  have hd := posD_pos (10*x/11) (by positivity)
  have hn : 0 < negN (10*x/11) := by linarith only [he,hd]
  have ha := cert_A x hx hx'
  have hp : 0 ≤ 7/10 * negN (10*x/11) * q^2 := by positivity
  rcases le_total x (1/20) with h|h
  · have hb := cert_B x hx h
    linarith only [ha,hp,mul_nonneg hb hq]
  rcases le_total x (81/100) with h'|h'
  · exact positive_quadratic _ _ _ _ (by positivity) (by
      linarith only [cert_disc x h h'])
  · have hb := cert_large x h' hx'
    have hq' := ht h'
    linarith only [hp,mul_nonneg hb hq,mul_nonneg ha (sub_nonneg.mpr hq')]

theorem vertical (v q : ℝ) (hv : 0 ≤ v) (hv' : v ≤ π/3) (hq : 0 ≤ q)
    (ht : 81/100 ≤ v^2 → q ≤ 1/10) :
    11/10 + 3*cos v*(cos v-1+q) + v^2/100 ≤
    exp (-(10*v^2/11)) * (11/10 + 31/10*q + 7/10*q^2) := by
  let x := v^2
  let y := 10*x/11
  let w := 11/10 + 31/10*q + 7/10*q^2
  have hx : 0 ≤ x := sq_nonneg v
  have hx' : x ≤ 11/10 := v_sq_le hv hv'
  have hy : 0 ≤ y := by unfold y; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hc : 1/2 ≤ cos v := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hv (by linarith [Real.pi_pos]) hv'
  have hc' : cos v ≤ cUp x := cos_small_upper _ hv
  have hcm : 0 ≤ cUp x + cos v - 1 + q := by linarith only [hc,hc',hq]
  calc
    _ ≤ 11/10 + 3*cUp x*(cUp x-1+q) + x/100 := by
      change 11/10 + 3*cos v*(cos v-1+q) + x/100 ≤ _
      linarith only [mul_nonneg (sub_nonneg.mpr hc') hcm]
    _ ≤ exp (-y) * w := by
      refine le_of_mul_le_mul_right ?_ (posD_pos y hy)
      have hp := polynomial_vertical x q hx hx' hq ht
      unfold auxA auxB at hp
      have he := mul_le_mul_of_nonneg_right (pade_lower y hy) hw
      unfold w at he ⊢
      unfold y at he ⊢
      linarith only [hp,he]

theorem vertical_exp (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ π/3) :
    1/3 ≤ exp (-(10*v^2/11)) := by
  have hx := sq_nonneg v
  have hy : 0 ≤ 10*v^2/11 := by positivity
  refine le_of_mul_le_mul_right ?_ (posD_pos _ hy)
  linarith only [pade_lower _ hy,cert_E _ hx (v_sq_le hv hv')]

theorem endpoint (h v : ℝ)
    (hh : 0 ≤ h) (hh' : h ≤ π) (hv : 0 ≤ v) (hv' : v ≤ π/3)
    (htri : h+3*v ≤ π) :
    11/10 + 3*cos v*(cos v-cos h) + (h^2/3+v^2)/100 ≤
      11/10 * (exp (-(h^2/3+v^2)/(11/10)) * cosh (2*π*h/(3*(11/10)))) := by
  let q := 1 - cos h
  let e := exp (-(10*v^2/11))
  have hq : 0 ≤ q := sub_nonneg.mpr (cos_le_one _)
  have ht : 81/100 ≤ v^2 → q ≤ 1/10 := by
    intro hhi
    have hv₀ : 9/10 ≤ v := by nlinarith
    have hh₀ : h ≤ 89/200 := by linarith [Real.pi_lt_d4]
    unfold q
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := h)]
  have he : 1/3 ≤ e := vertical_exp _ hv hv'
  have hlarge : h^2/300 ≤ e*q/20 := by
    have h1 : h^2/5 ≤ q := q_lower hh hh'
    linarith only [h1, mul_nonneg (sub_nonneg.mpr he) hq]
  have hor := mul_le_mul_of_nonneg_left (horizontal _ hh hh') (show 0 ≤ e by linarith)
  have ver := vertical v q hv hv' hq ht
  rw [show -(h^2/3+v^2)/(11/10) = -(10*v^2/11) + -(10*h^2/33) by ring,Real.exp_add]
  simp only [q,e] at hor ver hlarge
  linarith only [hor,ver,hlarge]

end Stripe.Small

