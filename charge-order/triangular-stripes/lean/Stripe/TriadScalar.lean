import Stripe.TriadMoment

/-! Quantitative lower bounds for the three-image envelope. -/

noncomputable section
namespace Stripe.Triad
open Real

theorem exp_neg_cubic {u : ℝ} (hu : 0 ≤ u) :
    1-u+u^2/2-u^3/6 ≤ exp (-u) := by
  refine le_of_mul_le_mul_right (le_trans ?_ (Small.pade_lower u hu)) (Small.posD_pos u hu)
  unfold Small.posD Small.negN
  linarith only [pow_nonneg hu 4,pow_nonneg hu 5,pow_nonneg hu 6]

theorem exp_pos_cubic {u : ℝ} (hu : 0 ≤ u) :
    1+u+u^2/2+u^3/6 ≤ exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem small_upper {x d z : ℝ} (hx' : x ≤ 6/5) (hx : 0 ≤ x)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hdz : d ≤ 11/10*z) (hsmall : z ≤ 13/50*x^2) :
    (1+d/100)*exp z ≤ 1+3/5*x^2 := by
  have h2 : z ≤ 2/5 := by nlinarith only [hx',hx,hsmall]
  have hp : 0 < 1-z := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_bound_div_one_sub_of_interval hz (by linarith : z < 1))
      (show (0:ℝ) ≤ 1+d/100 by positivity)) ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
  linarith only [hdz,hsmall,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg x),sq_nonneg x]

private theorem small_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 6/5) :
    3*(1+3/5*x^2) ≤ exp (-2*x) + 2*exp x := by
  have h₁ := exp_neg_cubic (show 0 ≤ 2*x by positivity)
  rw [← neg_mul] at h₁
  have h₂ := exp_pos_cubic hx
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]

theorem scalar {x d z : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hd' : d ≤ 5)
    (hz : 0 ≤ z) (hdz : d ≤ 11/10*z)
    (hsmall : z ≤ 13/50*x^2) (hlinear : z ≤ 3/5*x) :
    3*(1+d/100)*exp z ≤ exp (-2*x)+2*exp x := by
  rcases le_total x (6/5) with h|h
  · rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (small_upper h hx hd hz hdz hsmall)
      (by norm_num)) (small_lower hx h)
  · have hxz : 12/25 ≤ x-z := by linarith
    have he := (Real.quadratic_le_exp_of_nonneg
      (show (0:ℝ) ≤ 12/25 by norm_num)).trans (exp_le_exp.mpr hxz)
    have h1 : 3*(1+d/100) ≤ 2*exp (x-z) := by linarith only [he,hd']
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos z).le
    rw [mul_assoc (2:ℝ),←exp_add,sub_add_cancel] at h2
    exact h2.trans (le_add_of_nonneg_left (exp_pos _).le)

end Stripe.Triad

