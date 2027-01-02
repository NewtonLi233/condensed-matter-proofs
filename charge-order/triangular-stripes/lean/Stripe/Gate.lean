import Stripe.GateSingle
import Stripe.GateImages

/-!
# Gate and inverse-power interfaces

The double-gate expression is the limit of symmetric finite image sums.
Theorem doubleGate_images proves this identity with no absolute-summation
assumption on the Coulomb image series.
-/
noncomputable section
namespace Stripe

theorem inverse_power_blend {α : ℝ} (hα : 2 < α) :
    GaussianBlend (powerLaw (α/2)) :=
  power_blend (by linarith)

theorem singleGate_zero (d : ℝ) : singleGate d 0 = 0 := by
  simp [singleGate,imagePower]

theorem doubleGate_zero (d : ℝ) : doubleGate d 0 = 0 := by
  simp [doubleGate]

theorem image_dipole_blend {d : ℝ} (hd : 0 < d) :
    GaussianBlend (fun w => 2 * singleGate d w) := by
  obtain ⟨hs,hp,W,hW,hrep⟩ := singleGate_blend hd
  refine ⟨hs.mul_left 2,mul_pos (by norm_num) hp,fun t => 2*W t,
    fun t ht => mul_nonneg (by norm_num) (hW t ht),?_⟩
  intro w hw
  obtain ⟨hi,he⟩ := hrep w hw
  simp only [mul_assoc]
  exact ⟨MeasureTheory.Integrable.const_mul hi 2, by rw [MeasureTheory.integral_const_mul,he]⟩

end Stripe

