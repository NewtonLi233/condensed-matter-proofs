import Stripe.SmearChange

/-!
# Equality of the two projected mixing measures

This gives the density of the original pushforward on all Borel sets.
In particular there is no atom at the upper endpoint of the interval.
-/
noncomputable section
namespace Stripe.SmearChange
open MeasureTheory Set

variable {d ξ h : ℝ}

theorem change_measure (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    Smear.mix d ξ h = (MeasureTheory.volume.restrict (Ioo (0:ℝ) (1/h))).withDensity
      (fun s => ENNReal.ofReal (weight d ξ h s)) := by
  apply Measure.ext
  intro A hA
  let B := Smear.width h ⁻¹' A ∩ Ioi 0
  have hp := (Smear.width_measurable h) hA
  have hB : MeasurableSet B := hp.inter measurableSet_Ioi
  have hb : B ⊆ Ioi 0 := fun _ ht => ht.2
  have he : Smear.width h '' B = A ∩ Ioo 0 (1/h) := by
    rw [← width_image hh]
    exact image_preimage_inter _ _ _
  have hto : IntegrableOn (Smear.weight d ξ h) (Ioi 0) := by
    have hi := Smear.integrand_integrable hd h0 h1 hh 0
    unfold Smear.integrand at hi
    simpa [gauss,Q] using hi
  have htb := ofReal_integral_eq_lintegral_ofReal (hto.mono_set hb).integrable
    (ae_restrict_of_forall_mem hB (fun _ ht => (Smear.weight_pos hd h0 h1 hh (hb ht)).le))
  have hsa := ofReal_integral_eq_lintegral_ofReal
    ((onsite hd h0 h1 hh).1.mono_set (show A ∩ Ioo 0 (1/h) ⊆ Ioo 0 (1/h) from
      inter_subset_right)).integrable
    (ae_restrict_of_forall_mem (hA.inter measurableSet_Ioo)
      (fun _ hs => (weight_pos hd h0 h1 hh hs.2).le))
  rw [Smear.mix,Measure.map_apply (Smear.width_measurable h) hA,
    withDensity_apply _ hp,withDensity_apply _ hA,
    Measure.restrict_restrict hp,Measure.restrict_restrict hA]
  refine htb.symm.trans (Eq.trans ?_ hsa)
  apply congrArg ENNReal.ofReal
  have hD : ∀ t ∈ B, HasDerivWithinAt (Smear.width h) (1/(1+h*t)^2) B t :=
    fun t ht => (width_deriv hh t (hb ht)).mono hb
  rw [←he,integral_image_eq_integral_abs_deriv_smul hB hD ((width_inj hh).mono hb)]
  apply setIntegral_congr_fun hB
  intro t ht
  simpa [Smear.integrand,gauss,Q] using (jacobian hh (hb ht) d ξ 0).symm

end Stripe.SmearChange
