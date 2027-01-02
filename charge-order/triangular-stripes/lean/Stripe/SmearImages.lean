import Stripe.SmearPhysical
import Stripe.OffsetImages

/-!
# The planar Coulomb image series under the displacement integral

Use homogeneity to pass from the unit lattice vector to arbitrary
nonzero Cartesian separations. The paired image series converges
absolutely at every such separation. The exceptional coincidence point
has zero planar Lebesgue measure.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter
namespace Smear

def imagePair (d ξ : ℝ) (x : ℝ × ℝ) (n : ℤ) : ℝ :=
  1 / √(normSq x + 4*d^2*(n:ℝ)^2) -
  1 / √(normSq x + 4*d^2*((n:ℝ)-ξ)^2)

private theorem scale_weight {r : ℝ} (hr : 0 < r) (d ξ t : ℝ) :
    offsetWeight d ξ t = r * offsetWeight (d/r) ξ (r^2*t) := by
  have he : offsetMode (d/r) ξ (r^2*t) = offsetMode d ξ t := by
    funext n
    rw [offsetMode,offsetMode,show 4*(d/r)^2*(r^2*t) = 4*d^2*t by field_simp; ring]
  rw [offsetWeight,offsetWeight,he,←mul_assoc]
  congr 1
  rw [show d/r*(r^2*t) = r*(d*t) by field_simp; ring]
  rw [one_div,one_div,mul_inv r (d*t),←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

private theorem scale_bare {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (hx : normSq x = r^2)
    (d ξ : ℝ) : bare d ξ x = 1/r * offsetGate (d/r) ξ (1,0) := by
  let f := fun t => offsetWeight (d/r) ξ t * gauss t (1,0)
  have he (t : ℝ) : offsetWeight d ξ t * exp (-t*normSq x) = r * f (r^2*t) := by
    rw [scale_weight hr,hx]
    simp only [f,gauss,show Q (1,0) = 1 by decide,Int.cast_one,mul_one,neg_mul]
    rw [mul_comm t, mul_assoc]
  rw [bare,offsetGate,if_neg (by decide : ((1,0):Site) ≠ 0)]
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 (pow_pos hr 2),mul_zero,smul_eq_mul,
    ←mul_assoc,show r*(r^2)⁻¹ = 1/r by field_simp; ring]

private theorem scale_image {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (hx : normSq x = r^2)
    (d ξ : ℝ) (n : ℤ) :
    imagePair d ξ x n = 1/r * offsetImage (d/r) ξ (1,0) n := by
  have he (u : ℝ) :
      1 / √(r^2 + 4*d^2*u^2) = 1/r * (1 / √(1 + 4*(d/r)^2*u^2)) := by
    rw [show r^2 + 4*d^2*u^2 = r^2*(1 + 4*(d/r)^2*u^2) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,one_div,mul_inv,one_div,one_div]
  rw [imagePair,offsetImage,hx,show Q (1,0) = 1 by decide,Int.cast_one,he,he,mul_sub]

theorem bare_images {d ξ : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    {x : ℝ × ℝ} (hx : x ≠ 0) :
    Summable (imagePair d ξ x) ∧ bare d ξ x = ∑' n, imagePair d ξ x n := by
  have hn : 0 < normSq x := by
    by_cases h : x.1 = 0
    · have hy : x.2 ≠ 0 := fun hy => hx (Prod.ext h hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  let r := √(normSq x)
  have hr : 0 < r := Real.sqrt_pos_of_pos hn
  have he := (Real.sq_sqrt hn.le).symm
  have hm : imagePair d ξ x = fun n => 1/r * offsetImage (d/r) ξ (1,0) n :=
    funext (scale_image hr he d ξ)
  rw [hm,scale_bare hr he, offsetGate_images (div_pos hd hr) h0 h1 _ (by decide),tsum_mul_left]
  exact ⟨(offsetImage_summable (d/r) h0 h1 _ (by decide)).mul_left _,rfl⟩

end Smear
open Smear

theorem smearedGate_images {d ξ h : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hh : 0 < h) (w : Site) :
    smearedGate d ξ h w =
      ∫ z : ℝ × ℝ, relativeDensity h z * ∑' n, imagePair d ξ (cartesian w - z) n := by
  rw [smearedGate_projection hd h0 h1 hh w]
  have he : ∀ᵐ z : ℝ × ℝ, z ≠ cartesian w := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      (measure_singleton (μ := MeasureTheory.volume) (cartesian w))
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [(bare_images hd h0 h1 (sub_ne_zero.mpr (Ne.symm hz))).2]

end Stripe
