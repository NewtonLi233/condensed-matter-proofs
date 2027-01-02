import Stripe.KGas
import Stripe.Law

/-!
# Stationary three-site penalties

The orientation of the triangle does not enter the integer estimate.
Both orientations are retained together to force the global three coloring.
-/
noncomputable section
namespace Stripe
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {a : ℝ}

def kLawLoss (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) : ℝ :=
  ∫ ω, triLoss (F ω) (1,0) (0,1) m 0 ∂μ

def KLawCrystals (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ A ∈ kMotifs m, F ω = kOcc A

theorem kLawLoss_nonneg (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) :
    0 ≤ kLawLoss μ F m := integral_nonneg fun _ => triLoss_nonneg _ _ _ _ _

def threeField (η : Site → ℝ) (x y z : Site) (m : ℕ) (p : Site) : ℝ :=
  η (p+x) + η (p+y) + η (p+z) - m

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem three_mean (x y z : Site) (m : ℕ) :
    SameAverage μ (fun p ω => threeField (F ω) x y z m p) := by
  have hc : SameAverage μ (fun _ _ => (m:ℝ)) := ⟨fun _ => integrable_const _,fun _ => rfl⟩
  exact (((h.shifted_mean x).add (h.shifted_mean y)).add (h.shifted_mean z)).sub hc

theorem three_product (x y z u : Site) (m : ℕ) :
    SameProduct μ (fun p ω => threeField (F ω) x y z m p) (fun p ω => F ω (p+u)) := by
  have hc : SameProduct μ (fun _ _ => (m:ℝ)) (fun p ω => F ω (p+u)) :=
    (h.shifted_mean u).scale _
  exact (((h.shifted_product x u).addLeft (h.shifted_product y u)).addLeft
    (h.shifted_product z u)).subLeft hc

theorem three_square (x y z : Site) (m : ℕ) :
    SameAverage μ (fun p ω => (threeField (F ω) x y z m p)^2) := by
  have hc : SameProduct μ (fun p ω => threeField (F ω) x y z m p) (fun _ _ => (m:ℝ)) :=
    SameProduct.swap ((h.three_mean x y z m).scale _)
  exact ((((h.three_product x y z x m).addRight (h.three_product x y z y m)).addRight
    (h.three_product x y z z m)).subRight hc).sq

theorem three_expectation (x y z : Site) (m : ℕ) :
    (∫ ω, threeField (F ω) x y z m 0 ∂μ) = 3*lawDensity μ F - (m:ℝ) := by
  have h1 := h.coord_integrable x
  have h2 := h.coord_integrable y
  have h3 := h.coord_integrable z
  have ha : Integrable (fun ω => F ω x + F ω y) μ := h1.add h2
  have hb : Integrable (fun ω => F ω x + F ω y + F ω z) μ := ha.add h3
  simp only [threeField,zero_add]
  rw [integral_sub hb (integrable_const _),unit_integral,
    integral_add ha h3,integral_add h1 h2,h.mean,h.mean,h.mean]
  ring

theorem three_loss_lower (x y z : Site) (m : ℕ) :
    3 * |lawDensity μ F-kDensity m| ≤ ∫ ω, (threeField (F ω) x y z m 0)^2 ∂μ := by
  have hr (ω : Ω) : |threeField (F ω) x y z m 0| ≤ (threeField (F ω) x y z m 0)^2 :=
    three_binary_loss (h.binary ω _) (h.binary ω _) (h.binary ω _) _
  have hmean : Integrable (fun ω => threeField (F ω) x y z m 0) μ :=
    (h.three_mean x y z m).integrable 0
  have hsq : Integrable (fun ω => (threeField (F ω) x y z m 0)^2) μ :=
    (h.three_square x y z m).integrable 0
  have hu := integral_mono hmean.abs hsq hr
  have hd := norm_integral_le_integral_norm (μ := μ) (fun ω => threeField (F ω) x y z m 0)
  simp only [Real.norm_eq_abs,h.three_expectation] at hd
  rw [show 3*lawDensity μ F - (m:ℝ) = 3*(lawDensity μ F-kDensity m) by
    unfold kDensity;ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hd
  exact hd.trans hu

theorem triLoss_average (m : ℕ) :
    SameAverage μ (fun p ω => triLoss (F ω) (1,0) (0,1) m p) := by
  have he := (h.three_square 0 (1,0) (0,1) m).add
    (h.three_square (((1,0):Site)+(0,1)) (1,0) (0,1) m)
  simpa only [triLoss,triUp,triDown,threeField,add_zero,
    add_assoc _ ((1,0):Site) (0,1)] using he

theorem kLawLoss_lower (m : ℕ) :
    6 * |lawDensity μ F-kDensity m| ≤ kLawLoss μ F m := by
  have he := add_le_add (h.three_loss_lower 0 (1,0) (0,1) m)
    (h.three_loss_lower (((1,0):Site)+(0,1)) (1,0) (0,1) m)
  rw [← integral_add ((h.three_square 0 (1,0) (0,1) m).integrable 0)
    ((h.three_square (((1,0):Site)+(0,1)) (1,0) (0,1) m).integrable 0)] at he
  simp only [kLawLoss,triLoss,triUp,triDown,threeField,zero_add] at he ⊢
  linarith only [he]

end StationaryBinary
end Stripe
