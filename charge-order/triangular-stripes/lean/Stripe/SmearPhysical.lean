import Stripe.SmearSum

/-!
# Projection of the continuum sheet interaction

The two-dimensional convolution is with the actual relative displacement
density. The point interaction is used only away from zero displacement,
a full-measure set. The product is absolutely integrable before changing
the order of the sheet and Gaussian-mixture integrals.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter
namespace Smear

/-- Continuum kernel away from zero separation. Its value at zero is immaterial. -/
def bare (d ξ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), offsetWeight d ξ t * exp (-t * normSq x)

theorem bare_lattice (d ξ : ℝ) {w : Site} (hw : w ≠ 0) :
    bare d ξ (cartesian w) = offsetGate d ξ w := by
  simp only [bare,cartesian_sq,offsetGate,if_neg hw,gauss]

variable {d ξ h t : ℝ}

theorem bare_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) {x : ℝ × ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => offsetWeight d ξ t * exp (-t * normSq x)) (Ioi 0) := by
  have hn : 0 < normSq x := by
    by_cases h : x.1 = 0
    · have hy : x.2 ≠ 0 := fun hy => hx (Prod.ext h hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hi := Integrable.const_mul (power_integrable (by norm_num : (0:ℝ)<2) hn)
    (offsetConstant d)
  have hm : Measurable (fun t : ℝ => offsetWeight d ξ t * exp (-t * normSq x)) :=
    (offsetWeight_measurable_all d ξ).mul (measurable_id.neg.mul measurable_const).exp
  refine hi.mono' hm.aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_of_nonneg (mul_pos (offsetWeight_pos hd h0 h1 ht) (exp_pos _)).le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (offsetWeight_le hd ht ξ) (exp_pos _).le

def joint (d ξ h : ℝ) (w : Site) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  offsetWeight d ξ p.1 * (relativeDensity h p.2 * exp (-p.1 * normSq (cartesian w - p.2)))

theorem joint_measurable (d ξ h : ℝ) (w : Site) : Measurable (joint d ξ h w) := by
  unfold joint relativeDensity normSq
  apply ((offsetWeight_measurable_all d ξ).comp measurable_fst).mul
  simp only [Prod.fst_sub,Prod.snd_sub]
  fun_prop

theorem joint_nonneg (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t)
    (w : Site) (z : ℝ × ℝ) : 0 ≤ joint d ξ h w (t,z) :=
  mul_nonneg (offsetWeight_pos hd h0 h1 ht).le
    (mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (exp_pos _).le)

theorem joint_plane (hh : 0 < h) (ht : 0 < t) (d ξ : ℝ) (w : Site) :
    (∫ z : ℝ × ℝ, joint d ξ h w (t,z)) = integrand d ξ h w t := by
  simp only [joint]
  rw [integral_const_mul,plane_projection hh ht.le,cartesian_sq,integrand,weight,gauss]
  ring

theorem joint_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (w : Site) :
    Integrable (joint d ξ h w)
      ((MeasureTheory.volume.restrict (Ioi 0)).prod MeasureTheory.volume) := by
  refine (integrable_prod_iff (joint_measurable d ξ h w).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    exact (projection_integrable hh (le_of_lt ht) (cartesian w)).const_mul (offsetWeight d ξ t)
  · apply (integrand_integrable hd h0 h1 hh w).integrable.congr
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change integrand d ξ h w t = ∫ z, ‖joint d ξ h w (t,z)‖
    rw [←joint_plane hh ht d ξ w]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (joint_nonneg hd h0 h1 hh ht w z)).symm)

theorem joint_width (d ξ h : ℝ) (w : Site) (z : ℝ × ℝ) :
    (∫ t in Ioi (0:ℝ), joint d ξ h w (t,z)) =
      relativeDensity h z * bare d ξ (cartesian w - z) := by
  rw [bare,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by unfold joint; ring)

end Smear
open Smear
variable {d ξ h : ℝ}

theorem smearedGate_projection (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (w : Site) : smearedGate d ξ h w =
      ∫ z : ℝ × ℝ, relativeDensity h z * bare d ξ (cartesian w - z) := by
  have hi := joint_integrable hd h0 h1 hh w
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp_rw [joint_width] at he
  refine Eq.trans (integral_congr_ae ?_) he
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => (joint_plane hh ht d ξ w).symm

theorem smearedGate_projection_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hh : 0 < h) (w : Site) :
    Integrable (fun z : ℝ × ℝ => relativeDensity h z * bare d ξ (cartesian w - z)) := by
  by_contra hn
  have hz := integral_undef hn
  rw [←smearedGate_projection hd h0 h1 hh w] at hz
  exact (smearedGate_pos hd h0 h1 hh w).ne' hz

end Stripe
