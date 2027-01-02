import Stripe.MixMeasure
import Stripe.Gas

/-!
# Positive superposition, without an integrable diagonal

The evaluation (π/2,0) bounds both coefficients by a convergent Fourier
difference. The coefficients may therefore be integrated even when the
unsubtracted Gaussian mixture diverges at the origin.
-/
noncomputable section
namespace Stripe
open MeasureTheory Real Filter
open scoped Classical

namespace Widths
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}

theorem same_M (r : Widths V μ W) : equalM V := by
  constructor
  · rw [← sub_eq_zero,← r.diff_integral 0 π]
    have he (t : ℝ) : theta t 0 π = theta t π 0 := (gauss_equalM t).1
    simp only [he,sub_self,mul_zero,integral_zero]
  · rw [← sub_eq_zero,← r.diff_integral π π]
    have he (t : ℝ) : theta t π π = theta t π 0 := (gauss_equalM t).2
    simp only [he,sub_self,mul_zero,integral_zero]

theorem test_mode {t : ℝ} (ht : 0 < t) :
    4 * (gaussianSlope t + gaussianMargin t) ≤ theta t (π/2) 0 - theta t π 0 := by
  have hx := gaussian_supports ht (π/2) 0
  have hn : nn (π/2) 0 = 2 := by norm_num [nn,cos_pi_div_two]
  have hd : defect (π/2) 0 = 4 := by
    norm_num [defect,show 2*(π/2) = π by ring]
  rw [hn,hd] at hx
  unfold theta
  linarith

theorem integrate_coeff (r : Widths V μ W) {A : ℝ → ℝ} (hm : Measurable A)
    (hp : ∀ ⦃t⦄, 0 < t → 0 < A t)
    (hl : ∀ ⦃t⦄, 0 < t → A t ≤ gaussianSlope t + gaussianMargin t) :
    Integrable (fun t => W t * A t) μ ∧ 0 < ∫ t, W t * A t ∂μ := by
  have hi : Integrable (fun t => W t * A t) μ := by
    refine (r.diff_integrable (π/2) 0).mono'
      (r.measurable_weight.mul hm.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [r.dom] with t h
    rw [Real.norm_of_nonneg (mul_nonneg h.2 (hp h.1).le)]
    apply mul_le_mul_of_nonneg_left _ h.2
    linarith only [hp h.1,hl h.1,test_mode h.1]
  have hnn : 0 ≤ᶠ[ae μ] (fun t => W t * A t) := by
    filter_upwards [r.dom] with _ h using mul_nonneg h.2 (hp h.1).le
  refine ⟨hi,lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_⟩
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
  have hw : ∀ᵐ t ∂μ, W t = 0 := by
    filter_upwards [he,r.dom] with t he h using
      (mul_eq_zero.mp he).resolve_right (hp h.1).ne'
  have hv := r.near
  rw [(r.rep (1,0) (by decide)).2] at hv
  apply hv.ne'
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [hw] with t ht
  simp [ht]

theorem slope_integrable (r : Widths V μ W) :
    Integrable (fun t => W t * gaussianSlope t) μ ∧
      0 < ∫ t, W t * gaussianSlope t ∂μ :=
  r.integrate_coeff gaussianSlope_measurable (@gaussianSlope_pos)
    (fun _ ht => le_add_of_nonneg_right (gaussianMargin_pos ht).le)

theorem margin_integrable (r : Widths V μ W) :
    Integrable (fun t => W t * gaussianMargin t) μ ∧
      0 < ∫ t, W t * gaussianMargin t ∂μ :=
  r.integrate_coeff gaussianMargin_measurable (@gaussianMargin_pos)
    (fun _ ht => le_add_of_nonneg_left (gaussianSlope_pos ht).le)

theorem integrated_support (r : Widths V μ W) : Supports V
    (∫ t, W t * gaussianSlope t ∂μ) (∫ t, W t * gaussianMargin t ∂μ) := by
  intro x y
  have hi := r.slope_integrable.1.mul_const (nn x y + 2)
  have hj := r.margin_integrable.1.mul_const (defect x y)
  have he : (∫ t, W t * gaussianSlope t * (nn x y + 2) +
      W t * gaussianMargin t * defect x y ∂μ) ≤
      ∫ t, W t * (theta t x y - theta t π 0) ∂μ := by
    refine integral_mono_ae (hi.add hj) (r.diff_integrable x y) ?_
    filter_upwards [r.dom] with t h
    simp only [Pi.add_apply,mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ h.2
    unfold theta
    linarith only [gaussian_supports h.1 x y]
  rw [integral_add hi hj,integral_mul_const,integral_mul_const,r.diff_integral] at he
  linarith

theorem certificate (r : Widths V μ W) : Certificate V :=
  ⟨_,_,r.slope_integrable.2,r.margin_integrable.2,r.integrated_support⟩

end Widths

theorem GaussianBlend.widths {V : Site → ℝ} (h : GaussianBlend V) :
    ∃ W : ℝ → ℝ, Widths V (MeasureTheory.volume.restrict (Set.Ioi 0)) W := by
  obtain ⟨hs,hp,W,hn,hi⟩ := h
  exact ⟨W,hs,hp,ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ⟨ht,hn t ht⟩),hi⟩

theorem GaussianBlend.certificate {V : Site → ℝ} (h : GaussianBlend V) : Certificate V := by
  obtain ⟨_,hr⟩ := h.widths
  exact hr.certificate

theorem GaussianBlend.same_M {V : Site → ℝ} (h : GaussianBlend V) : equalM V := by
  obtain ⟨_,hr⟩ := h.widths
  exact hr.same_M

/-- Includes continuous densities and arbitrary positive Borel measures of widths. -/
def ClassAdmissible (V : Site → ℝ) : Prop :=
  Summable V ∧ equalM V ∧ Certificate V

theorem GaussianBlend.admissible {V : Site → ℝ} (h : GaussianBlend V) : ClassAdmissible V :=
  ⟨h.1,h.same_M,h.certificate⟩

theorem measure_admissible {V : Site → ℝ} (μ : Measure ℝ)
    (hpos : ∀ᵐ t ∂μ, 0 < t) (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, w ≠ 0 → Integrable (fun t => gauss t w) μ ∧
        V w = ∫ t, gauss t w ∂μ) :
    ClassAdmissible V := by
  have h : Widths V μ (fun _ => 1) := by
    refine ⟨hs,hne,?_,?_⟩
    · filter_upwards [hpos] with _ ht using ⟨ht,zero_le_one⟩
    · intro w hw
      simpa only [one_mul] using hv w hw
  exact ⟨hs,h.same_M,h.certificate⟩

theorem gaussian_admissible {t : ℝ} (ht : 0 < t) : ClassAdmissible (gauss t) :=
  ⟨gauss_summable ht,gauss_equalM t,gaussian_certificate ht⟩

end Stripe
