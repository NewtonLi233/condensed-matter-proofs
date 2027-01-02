import Stripe.KBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three-colour Fourier inequalities at the corner

For a step w and its sixth-turn Rw, multiplication by I+R sends the two
phases s,t to s+t,2t−s. The following two estimates have different uses:
the first is sharp at an M point, the second transports a defect bound.
-/
noncomputable section
namespace Stripe.K
open Real

def X (s t : ℝ) := nn s t + 3
def D (s t : ℝ) := 6 - nn s t

theorem nn_mid (u v : ℝ) :
    nn (u+v) (u-v) = 4*cos v*(cos v+cos u)-2 := by
  rw [nn,show u+v-(u-v) = 2*v by ring,cos_add,cos_sub,cos_two_mul]
  ring

theorem D_mid (u v : ℝ) :
    D ((u+v)+(u-v)) (2*(u-v)-(u+v)) =
      8-4*(cos u)^2-4*cos u*(4*(cos v)^3-3*cos v) := by
  rw [D,nn,show u+v+(u-v) = 2*u by ring,
    show 2*(u-v)-(u+v) = u-3*v by ring,show 2*u-(u-3*v)=u+3*v by ring,
    cos_two_mul,cos_sub,cos_add,cos_three_mul]
  ring

theorem X_nonneg (s t : ℝ) : 0 ≤ X s t := by
  unfold X
  have h := nn_mid ((s+t)/2) ((s-t)/2)
  rw [show (s+t)/2+(s-t)/2=s by ring,show (s+t)/2-(s-t)/2=t by ring] at h
  rw [h]
  nlinarith [sq_nonneg (2*cos ((s-t)/2)+cos ((s+t)/2)),cos_sq_le_one ((s+t)/2)]

theorem D_nonneg (s t : ℝ) : 0 ≤ D s t := by
  unfold D nn
  linarith [cos_le_one s,cos_le_one t,cos_le_one (s-t)]

theorem orbit_poly {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    0 ≤ d^2 + c*d*(5+4*c^2) + 8*c^2 := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
      0 ≤ v^2 - u*v*(5+4*u^2) + 8*u^2 := by
    rcases le_total u (2/5) with h|h
    · have hh : (5+4*u^2)^2 ≤ 32 := by
        have ub : 5+4*u^2 ≤ 141/25 := by nlinarith
        nlinarith [sq_nonneg u]
      nlinarith only [sq_nonneg (2*v-u*(5+4*u^2)),
        mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
    · have he : 0 ≤ u*(5+4*u^2) - v - 1 := by
        nlinarith [pow_nonneg hu 3]
      have hf := mul_nonneg (sub_nonneg.mpr hv1) he
      have hg := mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg (2*u-1))
      linarith only [hf,hg]
  have h := aux |c| |d| (abs_nonneg c) hc hd
  rw [sq_abs, sq_abs, ← abs_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right (neg_abs_le (c*d))
    (show 0 ≤ 5+4*c^2 by positivity)]

theorem orbit_eight (s t : ℝ) : D (s+t) (2*t-s) ≤ 8 * X s t := by
  suffices h : ∀ u v : ℝ, D ((u+v)+(u-v)) (2*(u-v)-(u+v)) ≤ 8 * X (u+v) (u-v) by
    have he := h ((s+t)/2) ((s-t)/2)
    rwa [show (s+t)/2+(s-t)/2=s by ring,show (s+t)/2-(s-t)/2=t by ring] at he
  intro u v
  rw [D_mid,X,nn_mid]
  linarith only [orbit_poly (abs_cos_le_one v) (abs_cos_le_one u)]

theorem cos_path (a b : ℝ) :
    1-cos (a+b) ≤ 2*((1-cos a)+(1-cos b)) := by
  rw [cos_add]
  have h := mul_nonneg (sub_nonneg.mpr (cos_le_one a)) (sub_nonneg.mpr (cos_le_one b))
  nlinarith only [h,sq_nonneg (1-cos a),sq_nonneg (1-cos b),
    sq_nonneg (sin a-sin b),sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

theorem orbit_four (s t : ℝ) : D (s+t) (2*t-s) ≤ 4 * D s t := by
  have h1 := cos_path s t
  have h2 := cos_path t (-(s-t))
  have h3 := cos_path s (s-t)
  rw [cos_neg, show t+ -(s-t) = 2*t-s by ring] at h2
  unfold D nn
  rw [show s+t-(2*t-s)=s+(s-t) by ring]
  linarith only [h1,h2,h3]

theorem cos_third : cos Ky = -(1/2) := by
  rw [Ky,show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]

theorem corner_nn : nn Kx Ky = -3 := by
  have h : cos Kx = -(1/2) := by
    rw [show Kx = 2 * π - Ky by unfold Kx Ky;ring,cos_two_pi_sub,cos_third]
  rw [nn,show Kx-Ky=Ky by unfold Kx Ky; ring,h,cos_third]
  norm_num

end Stripe.K
