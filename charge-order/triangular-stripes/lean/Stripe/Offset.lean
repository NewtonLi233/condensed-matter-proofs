import Stripe.OffsetImages

/-!
# Exchange of the two gates

Only the distance of the charge sheet from the two bounding planes
matters. Reflection ξ ↦ 1−ξ leaves the full interaction unchanged.
-/

noncomputable section
namespace Stripe
open Real

theorem offsetWeight_flip (d ξ t : ℝ) : offsetWeight d (1-ξ) t = offsetWeight d ξ t := by
  unfold offsetWeight
  congr 1
  apply tsum_congr
  intro n
  have he : sin (π*(n:ℝ)*(1-ξ))^2 = sin (π*(n:ℝ)*ξ)^2 := by
    rw [show π*(n:ℝ)*(1-ξ) = n*π - π*(n:ℝ)*ξ by ring,Real.sin_sub,Real.sin_int_mul_pi,
      zero_mul,zero_sub,neg_sq,mul_pow,←sq_abs (cos ((n:ℝ)*π)), Real.abs_cos_int_mul_pi,
      one_pow,one_mul]
  rw [offsetMode,offsetMode,he]

theorem offsetGate_flip (d ξ : ℝ) : offsetGate d (1-ξ) = offsetGate d ξ := by
  funext w
  simp only [offsetGate,offsetWeight_flip]

end Stripe

