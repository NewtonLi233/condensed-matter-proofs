import Stripe.SmearMeasure
import Stripe.KNeutralAverage

/-!
# Strict Fourier positivity and the on-site threshold

The natural finite-width on-site integral is part of the Fourier symbol.
Its K value is the integral of strictly positive heat-kernel values.
Removing the diagonal makes the K value negative by the mean constraint.
An arbitrary replacement U crosses zero precisely at the threshold below.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter Smear

variable {d ξ h : ℝ}

/-- All displacements, including zero, enter this interchange. -/
theorem smearedGate_symbol (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (x y : ℝ) : symbol (smearedGate d ξ h) x y =
      ∫ t in Ioi (0:ℝ), weight d ξ h t * theta (width h t) x y := by
  let f := fun w t => integrand d ξ h w t * cos (phase w x y)
  have hi (w : Site) : IntegrableOn (f w) (Ioi 0) :=
    (integrand_integrable hd h0 h1 hh w).integrable.mul_const _
  have he (w : Site) :
      (∫ t in Ioi (0:ℝ), ‖integrand d ξ h w t‖) = smearedGate d ξ h w := by
    apply integral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      Real.norm_of_nonneg (integrand_pos hd h0 h1 hh ht w).le
  have hs : Summable (fun w => ∫ t in Ioi (0:ℝ), ‖f w t‖) := by
    simp only [f,norm_mul,integral_mul_const,he]
    have hs' := (weighted_summable (smearedGate_summable hd h0 h1 hh)
      (fun w => phase w x y)).norm
    refine hs'.congr fun w => ?_
    rw [norm_mul,Real.norm_of_nonneg (smearedGate_pos hd h0 h1 hh w).le]
  have hsum (t : ℝ) :
      weight d ξ h t * theta (width h t) x y = ∑' w, f w t := by
    simp only [f,integrand,theta,symbol,mul_assoc,tsum_mul_left]
  simp_rw [hsum]
  rw [←integral_tsum_of_summable_integral_norm hi hs]
  simp only [symbol,smearedGate,f,integral_mul_const]

theorem smearedGate_K_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    0 < symbol (smearedGate d ξ h) Kx Ky := by
  let f := fun t => weight d ξ h t * theta (width h t) Kx Ky
  have hf (t : ℝ) (ht : 0 < t) : 0 < f t :=
    mul_pos (weight_pos hd h0 h1 hh ht) (K.thetaK_pos (width_pos hh ht))
  have hm : Measurable f := (weight_measurable d ξ h).mul
    ((Widths.theta_measurable Kx Ky).comp (width_measurable h))
  have hi : IntegrableOn f (Ioi 0) := by
    refine (integrand_integrable hd h0 h1 hh 0).integrable.mono'
      hm.aestronglyMeasurable ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    rw [Real.norm_of_nonneg (hf t ht).le]
    have he := KNeutral.heat_mean (width_pos hh ht)
    have ha := cornerMargin_pos (width_pos hh ht)
    unfold f integrand
    rw [show gauss (width h t) 0 = 1 by simp [gauss,Q]]
    exact mul_le_mul_of_nonneg_left (by linarith only [he,ha]) (weight_pos hd h0 h1 hh ht).le
  have hs : Function.support f ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hf t ht).ne'
  rw [smearedGate_symbol hd h0 h1 hh]
  change 0 < ∫ t in Ioi (0:ℝ), f t
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi,hs,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hf t ht).le

theorem smearedGate_symbol_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (x y : ℝ) : 0 < symbol (smearedGate d ξ h) x y := by
  obtain ⟨_,k,hk,hc⟩ := (smearedGate_both hd h0 h1 hh).2
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg (smearedGate_K_pos hd h0 h1 hh)
    (mul_nonneg hk.le (K.X_nonneg x y))) (hc x y)

theorem KAdmissible.symbol_lt_onsite {V : Site → ℝ} (h : KAdmissible V) :
    symbol V Kx Ky < V 0 := by
  obtain ⟨hs,a,ha,hc⟩ := h
  linarith only [ha,KNeutral.support_mean hs ha.le hc]

theorem smearedGate_off_K_neg (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    symbol (off (smearedGate d ξ h)) Kx Ky < 0 := by
  simpa only [off,if_true] using (smearedGate_off_both hd h0 h1 hh).2.symbol_lt_onsite

namespace Smear

def threshold (d ξ h : ℝ) := -symbol (off (smearedGate d ξ h)) Kx Ky

theorem split_symbol {V : Site → ℝ} (hs : Summable V) (x y : ℝ) :
    symbol V x y = V 0 + symbol (off V) x y := by
  rw [symbol,(weighted_summable hs (fun w => phase w x y)).tsum_eq_add_tsum_ite 0]
  simp only [phase,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero,
    cos_zero,mul_one,symbol,off,ite_mul,zero_mul]

theorem threshold_shift (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    {V : Site → ℝ} (hv : ∀ w, w ≠ 0 → V w = smearedGate d ξ h w) :
    symbol V Kx Ky = V 0 - threshold d ξ h := by
  have hs := (smearedGate_onsite_both hd h0 h1 hh hv).2.1
  have he : off V = off (smearedGate d ξ h) := by
    funext w
    by_cases hw : w = 0
    · simp [hw,off]
    · simp only [off,if_neg hw,hv w hw]
  rw [split_symbol hs,he,threshold,sub_neg_eq_add,add_comm (V 0)]

theorem threshold_bounds (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    0 < threshold d ξ h ∧ threshold d ξ h < smearedGate d ξ h 0 := by
  have he := smearedGate_K_pos hd h0 h1 hh
  rw [threshold_shift hd h0 h1 hh (V := smearedGate d ξ h) (fun _ _ => rfl)] at he
  exact ⟨neg_pos.mpr (smearedGate_off_K_neg hd h0 h1 hh),sub_pos.mp he⟩

theorem threshold_iff (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    {V : Site → ℝ} (hv : ∀ w, w ≠ 0 → V w = smearedGate d ξ h w) :
    0 < symbol V Kx Ky ↔ threshold d ξ h < V 0 := by
  rw [threshold_shift hd h0 h1 hh hv,sub_pos]

end Smear
end Stripe
