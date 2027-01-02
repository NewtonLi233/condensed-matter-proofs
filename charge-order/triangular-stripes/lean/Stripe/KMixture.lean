import Stripe.KUnified
import Stripe.Mixture

/-! Integrating the quantitative K bound with arbitrary positive mixing measures. -/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter

namespace Widths
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}

theorem kdiff_integrable (r : Widths V μ W) (x y : ℝ) :
    Integrable (fun t => W t * (theta t x y - theta t Kx Ky)) μ := by
  have h := (r.diff_integrable x y).sub (r.diff_integrable Kx Ky)
  simp only [Pi.sub_def,← mul_sub,sub_sub_sub_cancel_right] at h
  exact h

theorem kdiff_integral (r : Widths V μ W) (x y : ℝ) :
    (∫ t, W t * (theta t x y - theta t Kx Ky) ∂μ) = symbol V x y - symbol V Kx Ky := by
  have he := integral_sub (r.diff_integrable x y) (r.diff_integrable Kx Ky)
  rw [r.diff_integral,r.diff_integral] at he
  simp only [← mul_sub,sub_sub_sub_cancel_right] at he
  exact he

theorem corner_integrable (r : Widths V μ W) :
    Integrable (fun t => W t * cornerMargin t) μ ∧
      0 < ∫ t, W t * cornerMargin t ∂μ := by
  have hi : Integrable (fun t => W t * cornerMargin t) μ := by
    refine (r.kdiff_integrable 0 0).mono'
      (r.measurable_weight.mul cornerMargin_measurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [r.dom] with t h
    have hp := cornerMargin_pos h.1
    rw [Real.norm_of_nonneg (mul_nonneg h.2 hp.le)]
    apply mul_le_mul_of_nonneg_left _ h.2
    have he := corner_supports h.1 0 0
    rw [show nn 0 0 = 6 by norm_num [nn]] at he
    unfold theta
    linarith
  have hnn : 0 ≤ᶠ[ae μ] (fun t => W t * cornerMargin t) := by
    filter_upwards [r.dom] with _ h using mul_nonneg h.2 (cornerMargin_pos h.1).le
  refine ⟨hi,lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_⟩
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
  have hw : ∀ᵐ t ∂μ, W t = 0 := by
    filter_upwards [he,r.dom] with t he h using
      (mul_eq_zero.mp he).resolve_right (cornerMargin_pos h.1).ne'
  have hv := r.near
  rw [(r.rep (1,0) (by decide)).2] at hv
  apply hv.ne'
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [hw] with t ht
  simp [ht]

theorem integrated_corner (r : Widths V μ W) :
    KSupports V (∫ t, W t * cornerMargin t ∂μ) := by
  intro x y
  have he : (∫ t, W t * cornerMargin t * (nn x y+3) ∂μ) ≤
      ∫ t, W t * (theta t x y - theta t Kx Ky) ∂μ := by
    refine integral_mono_ae (r.corner_integrable.1.mul_const _) (r.kdiff_integrable x y) ?_
    filter_upwards [r.dom] with t h
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h.2
    unfold theta
    linarith only [corner_supports h.1 x y]
  rw [integral_mul_const,r.kdiff_integral] at he
  linarith

theorem k_admissible (r : Widths V μ W) : KAdmissible V :=
  ⟨r.sum,_,r.corner_integrable.2,r.integrated_corner⟩

end Widths

def BothBounds (V : Site → ℝ) : Prop := ClassAdmissible V ∧ KAdmissible V

theorem Widths.both {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}
    (r : Widths V μ W) : BothBounds V :=
  ⟨⟨r.sum,r.same_M,r.certificate⟩,r.k_admissible⟩

theorem GaussianBlend.both {V : Site → ℝ} (h : GaussianBlend V) : BothBounds V :=
  let ⟨_,hr⟩ := h.widths
  hr.both

theorem measure_both {V : Site → ℝ} (μ : Measure ℝ)
    (hpos : ∀ᵐ t ∂μ, 0 < t) (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, w ≠ 0 → Integrable (fun t => gauss t w) μ ∧
        V w = ∫ t, gauss t w ∂μ) :
    BothBounds V := by
  have h : Widths V μ (fun _ => 1) := by
    refine ⟨hs,hne,?_,?_⟩
    · filter_upwards [hpos] with _ ht using ⟨ht,zero_le_one⟩
    · intro w hw
      simpa only [one_mul] using hv w hw
  exact h.both

theorem gaussian_both {t : ℝ} (ht : 0 < t) : BothBounds (gauss t) :=
  ⟨gaussian_admissible ht,corner_admissible ht⟩

end Stripe
