import Stripe.ScalarPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Analytic envelopes for the nearest Gaussian images

The rational lower estimate for exp(-x) follows by differentiation.
The hyperbolic cosine is truncated after x^12 with a nonnegative tail.
-/

noncomputable section
namespace Stripe.Small
open Real Set

theorem posD_pos (x : ℝ) (hx : 0 ≤ x) : 0 < posD x := by
  unfold posD
  positivity

private theorem pade_deriv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun y => exp y * negN y / posD y)
      (-(exp x * x^6) / (posD x)^2) x := by
  have h := hasDerivAt_id' x
  have h0 := hasDerivAt_const x (120 : ℝ)
  have hd := (((h0.add (h.const_mul 60)).add ((h.pow 2).const_mul 12)).add (h.pow 3))
  have hn := (((h0.sub (h.const_mul 60)).add ((h.pow 2).const_mul 12)).sub (h.pow 3))
  exact (((Real.hasDerivAt_exp x).mul hn).div hd (posD_pos x hx).ne').congr_deriv
    (by unfold posD; ring)

/-- The cubic diagonal Padé approximant is a lower bound for exp(-x). -/
theorem pade_lower (x : ℝ) (hx : 0 ≤ x) :
    negN x ≤ exp (-x) * posD x := by
  have hc : ContinuousOn (fun y => exp y * negN y / posD y) (Ici 0) :=
    fun y hy => (pade_deriv y hy).continuousAt.continuousWithinAt
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) hc
    (fun y hy => (pade_deriv y (interior_subset hy)).hasDerivWithinAt)
    (fun y _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have h := hm (left_mem_Ici (a := (0:ℝ))) hx hx
  have h1 : exp x * negN x / posD x ≤ 1 := by simpa [negN, posD] using h
  have h2 := (div_le_iff₀ (posD_pos x hx)).mp h1
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  simpa only [one_mul] using h2

theorem core_le_cosh (h : ℝ) (hh : 0 ≤ h) :
    core (h^2) ≤ cosh (2*π*h/(3*(11/10))) := by
  have hc : core (h^2) ≤ cosh (19/10*h) := by
    let r := (19/10:ℝ)*h
    have hr : 0 ≤ r := by unfold r; positivity
    have he : (∑ n ∈ Finset.range 7, r ^ (2*n)/(Nat.factorial (2*n) : ℝ)) = core (h^2) := by
      unfold core r
      norm_num [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [← he, Real.cosh_eq_tsum]
    exact Summable.sum_le_tsum _ (fun _ _ => by positivity) (Real.hasSum_cosh r).summable
  apply hc.trans
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ (19/10:ℝ)*h), abs_of_nonneg (by positivity)]
  have hp : (3135 : ℝ)/1000 ≤ π := by linarith [Real.pi_gt_d2]
  have hi := mul_le_mul_of_nonneg_right hp hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3*(11/10))]
  linarith

theorem h_sq_le {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ π) : h^2 ≤ 10 := by
  nlinarith [Real.pi_lt_d4]

theorem v_sq_le {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ π/3) : v^2 ≤ 11/10 := by
  nlinarith [Real.pi_lt_d4]

theorem q_lower {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ π) : h^2/5 ≤ 1 - cos h := by
  have hπ : 1/5 ≤ 2 / π^2 := by
    rw [le_div_iff₀ (by positivity : 0 < π^2)]
    linarith [h_sq_le Real.pi_pos.le (le_refl π)]
  have hc := Real.cos_le_one_sub_mul_cos_sq (show |h| ≤ π by rwa [abs_of_nonneg hh])
  linarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg h)]

end Stripe.Small

