import Stripe.HorizontalEdge
import Stripe.Vertical
import Stripe.KTrig
import Stripe.PoissonBound
import Stripe.PowerLift

/-! A quadratic triangle-symbol minorant at one Gaussian width. -/
noncomputable section
namespace Stripe.Horizontal
open Real

theorem lower {h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (hhv : v ≤ h) :
    normP h v ^ 2 + (h^2/3+v^2)/100 ≤ Vertical.S (3/5) h v := by
  have hp : h ≤ π := by linarith
  have hz : v^2 ≤ 2/3 := by
    have h1 : v ≤ π/4 := by linarith
    nlinarith only [pow_le_pow_left₀ hv h1 2,Small.h_sq_le pi_pos.le (le_refl π)]
  have hu : v^2 ≤ Z h := by
    have h1 : v ≤ (63/20-h)/3 := by linarith [pi_lt_d2]
    unfold Z
    linarith only [pow_le_pow_left₀ hv h1 2]
  have hf := pow_le_pow_left₀ (by unfold factor; positivity) (factor_lower hz) 2
  have ha := mul_le_mul hf (axial hh hp) (by positivity) (sq_nonneg _)
  refine (square_bound hh hp hv hhv hz hu).trans (ha.trans_eq ?_)
  rw [← exp_nat_mul,← mul_assoc,← exp_add,Vertical.S,weight]
  congr 2
  norm_num
  ring

theorem normP_nonneg (h v : ℝ) : 0 ≤ normP h v := by
  unfold normP
  have h0 := K.X_nonneg (π-h+v) (π-h-v)
  unfold K.X at h0
  linarith only [h0,Poisson.nn_chart h v]

theorem comparison {h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    max (normP h v) (normP h v ^ 2) + (h^2/3+v^2)/100 ≤ Vertical.S (3/5) h v := by
  rcases le_total h v with hle|hle
  · have hs : normP h v ≤ 1 := by
      unfold normP
      have he := cos_le_cos_of_nonneg_of_le_pi hh (by linarith) hle
      have hn := cos_nonneg_of_mem_Icc
        (show v ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr he))
    have hp := normP_nonneg h v
    rw [max_eq_left (by nlinarith only [hp,hs])]
    exact Vertical.lower le_rfl (by norm_num) hh hv hc hle
  · have hq : 1 ≤ normP h v := by
      unfold normP
      have he := cos_le_cos_of_nonneg_of_le_pi hv (by linarith) hle
      have hn := cos_nonneg_of_mem_Icc
        (show v ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr he))
    rw [max_eq_right (by nlinarith only [hq])]
    exact lower hh hv hc hle

theorem lifted {t h v : ℝ} (ht : 0 < t) (ht' : t ≤ 3/5) (hh : 0 ≤ h)
    (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    normP h v ^ (PowerLift.n t) + exp (-4/t)*(h^2/3+v^2)/100 ≤ Vertical.S t h v := by
  have hd : h^2/3+v^2 ≤ 4 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hc 2,Small.h_sq_le pi_pos.le (le_refl π),
      mul_nonneg hh hv,sq_nonneg v]
  have he (s : ℝ) : Vertical.S s h v = PowerLift.S s (h^2/3+v^2) (2*π*h/3) := by
    rw [Vertical.S,PowerLift.S,div_div]
  have hb := comparison hh hv hc
  rw [he] at hb ⊢
  exact PowerLift.lift ht ht' (by positivity) hd (normP_nonneg h v) hb

end Stripe.Horizontal
