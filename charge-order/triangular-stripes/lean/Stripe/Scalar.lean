import Stripe.ScalarEndpoint

/-!
# Small-t bound in the triangular chamber

At inverse heat time 10/11 we have a strict positive quadratic margin.
The paired image ratio is a mean of two exponentials in inverse time.
Each exponential is convex and equals one at zero, so the margin scales
to all smaller positive times by a secant inequality.
-/

noncomputable section
namespace Stripe
open Real Set

namespace Small

theorem exp_secant (x t : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10) :
    11/10 * (exp (x/(11/10)) - 1) ≤ t * (exp (x/t) - 1) := by
  have ha : 0 ≤ t * (10/11) := by positivity
  have hb : 0 ≤ 1 - t * (10/11) := by linarith
  have hc := convexOn_exp.2 (Set.mem_univ (x/t)) (Set.mem_univ (0:ℝ)) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero,add_zero, exp_zero,mul_one] at hc
  rw [show t * (10/11) * (x/t) = x/(11/10) by field_simp; ring] at hc
  linarith only [hc]

theorem pair_as_exp (x y t : ℝ) :
    exp (-x/t) * cosh (y/(3*t)) =
      (exp ((-x+y/3)/t) + exp ((-x-y/3)/t))/2 := by
  rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add]
  congr 3 <;> ring

end Small

/-- Nearest-pair contribution normalized by its value at the stripe point. -/
theorem poisson_scalar (t h v : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (hh : 0 ≤ h) (hh' : h ≤ π) (hv : 0 ≤ v) (hv' : v ≤ π/3)
    (htri : h+3*v ≤ π) :
    1 + (3*Real.cos v*(Real.cos v-Real.cos h) + (h^2/3 + v^2)/100) / t ≤
      Real.exp (-(h^2/3+v^2)/t) * Real.cosh (2*Real.pi*h/(3*t)) := by
  have h0 := Small.endpoint h v hh hh' hv hv' htri
  have h1 := Small.exp_secant (-(h^2/3+v^2)+2*π*h/3) t ht ht'
  have h2 := Small.exp_secant (-(h^2/3+v^2)-2*π*h/3) t ht ht'
  rw [Small.pair_as_exp] at h0 ⊢
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  linarith only [h0,h1,h2]

end Stripe

