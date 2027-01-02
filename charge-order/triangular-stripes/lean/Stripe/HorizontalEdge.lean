import Stripe.HorizontalCore

/-!
# Comparing a general wave vector to its axial projection

Set p = 5 - 4 cos h, z = v². The loss of the triangle symbol on
moving away from the axis pays for the extra Gaussian factor. Any
unpaid part is bounded by the explicit axial reserve h².
-/
noncomputable section
namespace Stripe.Horizontal
open Real Small

theorem symbol_loss {h v : ℝ} (hv : 0 ≤ v) (hz : v^2 ≤ 2/3) :
    v^2*(1/2-v^2/24)*(base h+3-2*v^2) ≤ base h - normP h v := by
  have h1 : v^2*(1/2-v^2/24) ≤ 1-cos v := by
    have he := cos_small_upper v hv
    unfold cUp at he
    linarith only [he]
  have h2 : base h+3-2*v^2 ≤ base h-1+4*cos v := by
    linarith only [one_sub_sq_div_two_le_cos (x := v)]
  have h3 : 0 ≤ base h+3-2*v^2 := by linarith only [hz,(base_bounds h).1]
  have h4 := mul_le_mul h1 h2 h3 (sub_nonneg.mpr (cos_le_one v))
  refine h4.trans_eq ?_
  unfold normP base
  ring

theorem norm_bounds {h v : ℝ} (hv : 0 ≤ v) (hp : h ≤ π) (hhv : v ≤ h)
    (hz : v^2 ≤ 2/3) : 1 ≤ normP h v ∧ normP h v ≤ base h := by
  constructor
  · have h1 := cos_le_cos_of_nonneg_of_le_pi hv hp hhv
    have h2 : 0 ≤ cos v := by linarith only [one_sub_sq_div_two_le_cos (x := v),hz]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h1))
  · exact sub_nonneg.mp (le_trans (mul_nonneg
      (mul_nonneg (sq_nonneg _) (by linarith only [hz]))
      (by linarith only [hz,(base_bounds h).1])) (symbol_loss hv hz))

theorem norm_excess {h v : ℝ} (hv : 0 ≤ v) (hz : v^2 ≤ 2/3) :
    normP h v - factor (v^2) * base h ≤ v^2 * excess (base h) (v^2) := by
  have he := symbol_loss (h := h) hv hz
  unfold excess factor
  linarith only [he,mul_nonneg (show 0 ≤ v^4 by positivity)
    (le_trans zero_le_one (base_bounds h).1),show 0 ≤ v^6 by positivity]

theorem compare_excess {h z : ℝ} (hh : 0 ≤ h) (hp : h ≤ π) (hz : z ≤ Z h) :
    excess (base h) z ≤ excess (upper h) (Z h) := by
  have hm : Z h ≤ 6/5 := by
    unfold Z
    nlinarith [pi_lt_d2]
  have h1 := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (base_bounds h).2)
  have h2 := mul_le_mul_of_nonneg_left (base_upper hh hp)
    (show 0 ≤ 1/3-Z h/8 by linarith only [hm])
  unfold excess
  linarith only [h1,h2]

theorem compare_room {h z : ℝ} (hh : 0 ≤ h) (hp : h ≤ π) (hz : z ≤ Z h) :
    room (Z h) ≤ factor z ^ 2 - 1/75 := by
  have hm : Z h ≤ 6/5 := by
    unfold Z
    nlinarith [pi_lt_d2]
  unfold room
  refine sub_le_sub ?_ le_rfl
  exact pow_le_pow_left₀ (by linarith only [hm])
    (by unfold factor; nlinarith only [hz,sq_nonneg z]) 2

theorem square_bound {h v : ℝ} (hh : 0 ≤ h) (hp : h ≤ π)
    (hv : 0 ≤ v) (hhv : v ≤ h) (hz : v^2 ≤ 2/3) (hu : v^2 ≤ Z h) :
    normP h v ^ 2 + (h^2/3+v^2)/100 ≤ factor (v^2)^2 * (base h ^ 2 + h^2) := by
  obtain ⟨hn,hb⟩ := norm_bounds hv hp hhv hz
  have hp0 : 0 ≤ base h := zero_le_one.trans (base_bounds h).1
  have hb0 : 0 ≤ normP h v := zero_le_one.trans hn
  have hf0 : 0 ≤ factor (v^2) := sq_nonneg _
  have hf : factor (v^2) ≤ 1 := by
    unfold factor
    nlinarith only [sq_nonneg v,hz,mul_le_mul_of_nonneg_left hz (sq_nonneg v)]
  have hu0 : 0 ≤ upper h := hp0.trans (base_upper hh hp)
  have hy : (h^2/3+v^2)/100 ≤ h^2/75 := by
    linarith only [pow_le_pow_left₀ hv hhv 2]
  by_cases e : normP h v ≤ factor (v^2) * base h
  · have hl : 1/75 ≤ factor (v^2)^2 := by
      have hq : 1/4 ≤ factor (v^2) := by
        unfold factor
        nlinarith only [hz,sq_nonneg (1-5*v^2/12-1/2)]
      linarith only [pow_le_pow_left₀ (by norm_num) hq 2]
    have hm := pow_le_pow_left₀ hb0 e 2
    rw [mul_pow] at hm
    linarith only [hm,hy,mul_le_mul_of_nonneg_right hl (sq_nonneg h)]
  · have h1 := norm_excess (h := h) hv hz
    have h2 := compare_excess hh hp hu
    have hl : 0 ≤ excess (base h) (v^2) := by
      by_contra! he
      exact (not_lt_of_ge h1) (lt_of_le_of_lt
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he.le) (sub_pos.mpr (lt_of_not_ge e)))
    have h3 := h1.trans (mul_le_mul hu h2 hl ((sq_nonneg _).trans hu))
    have h4 : normP h v + factor (v^2) * base h ≤ 2 * upper h := by
      linarith only [hb,mul_le_mul_of_nonneg_right hf hp0,base_upper hh hp]
    have h5 := mul_le_mul h3 h4 (add_nonneg hb0 (mul_nonneg hf0 hp0))
      ((sub_nonneg.mpr (le_of_not_ge e)).trans h3)
    have h6 := (edge_bound hh hp).trans
      (mul_le_mul_of_nonneg_right (compare_room hh hp hu) (sq_nonneg _))
    linarith only [h5,h6,hy]

end Stripe.Horizontal
