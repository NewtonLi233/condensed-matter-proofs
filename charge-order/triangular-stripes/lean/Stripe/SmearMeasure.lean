import Stripe.SmearSum
import Stripe.KMixture

/-!
# A positive measure on the contracted Gaussian widths

Push the density offsetWeight(d,ξ,t)/(1+h t) on the positive half line
forward by t ↦ t/(1+h t). The full kernel and the version with an
omitted self term have the same two Fourier certificates.
-/
noncomputable section
namespace Stripe
open MeasureTheory Set Filter
namespace Smear

def mixDensity (d ξ h t : ℝ) := ENNReal.ofReal (weight d ξ h t)

def mix (d ξ h : ℝ) : Measure ℝ :=
  ((MeasureTheory.volume.restrict (Ioi 0)).withDensity (mixDensity d ξ h)).map (width h)

theorem mixDensity_measurable (d ξ h : ℝ) : Measurable (mixDensity d ξ h) :=
  (weight_measurable d ξ h).ennreal_ofReal

variable {d ξ h : ℝ}

theorem mix_positive (hh : 0 < h) (d ξ : ℝ) :
    ∀ᵐ s ∂mix d ξ h, 0 < s ∧ s < 1/h := by
  rw [mix,ae_map_iff (width_measurable h).aemeasurable
    (show MeasurableSet {s : ℝ | 0 < s ∧ s < 1/h} from measurableSet_Ioo),
    ae_withDensity_iff (mixDensity_measurable d ξ h)]
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht _
  refine ⟨width_pos hh ht,?_⟩
  have ht' : 0 < t := ht
  rw [width,div_lt_div_iff₀ (by positivity) hh]
  linarith

theorem mix_rep (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (w : Site) :
    Integrable (fun s => gauss s w) (mix d ξ h) ∧
      smearedGate d ξ h w = ∫ s, gauss s w ∂mix d ξ h := by
  have hf : Measurable (fun s => gauss s w) := (measurable_id.neg.mul measurable_const).exp
  have ht : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)), mixDensity d ξ h t < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun t => (mixDensity d ξ h t).toReal • gauss (width h t) w)
      =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] integrand d ξ h w := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht'
    change (mixDensity d ξ h t).toReal • gauss (width h t) w = integrand d ξ h w t
    rw [mixDensity,ENNReal.toReal_ofReal (weight_pos hd h0 h1 hh ht').le,smul_eq_mul]
    rfl
  rw [mix,integrable_map_measure hf.aestronglyMeasurable (width_measurable h).aemeasurable,
      integrable_withDensity_iff_integrable_smul' (mixDensity_measurable d ξ h) ht,
      integral_map (width_measurable h).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (mixDensity_measurable d ξ h) ht]
  exact ⟨(integrand_integrable hd h0 h1 hh w).integrable.congr he.symm,integral_congr_ae he.symm⟩

end Smear
open Smear

variable {d ξ h : ℝ}

/-- The on-site entry is arbitrary in both Fourier comparisons. -/
theorem smearedGate_onsite_both (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    {V : Site → ℝ} (hv : ∀ w, w ≠ 0 → V w = smearedGate d ξ h w) : BothBounds V := by
  have hs : Summable V := by
    apply (smearedGate_summable hd h0 h1 hh).congr_cofinite
    filter_upwards [Set.finite_singleton (0:Site) |>.compl_mem_cofinite] with w hw
    exact (hv w hw).symm
  have hn : 0 < V (1,0) := by
    rw [hv _ (by decide)]
    exact smearedGate_pos hd h0 h1 hh _
  refine measure_both (mix d ξ h) ((mix_positive hh d ξ).mono fun _ ht => ht.1) hs hn ?_
  intro w hw
  rw [hv w hw]
  exact mix_rep hd h0 h1 hh w

theorem smearedGate_both (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    BothBounds (smearedGate d ξ h) :=
  smearedGate_onsite_both hd h0 h1 hh fun _ _ => rfl

theorem smearedGate_off_both (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    BothBounds (off (smearedGate d ξ h)) :=
  smearedGate_onsite_both hd h0 h1 hh fun _ hw => if_neg hw

end Stripe
