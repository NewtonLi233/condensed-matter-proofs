import Stripe.TripleIntegral
import Stripe.SmearMeasure

/-!
# Integer crystallization for positive mixtures with a finite full kernel

Only the Gaussian quarter-filling property is needed as input. Different
Gaussian widths can be certified by different envelopes. A competitor
outside the common crystal family has strictly positive excess wherever
the mixture has positive weight.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}
variable {d ξ h : ℝ}

theorem Widths.full_quarters (r : Widths V μ W)
    (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (hg : ∀ t : ℝ, 0 < t → FullQuarters (gauss t)) : FullQuarters V := by
  intro L _ m f h1 h3 hf hd
  by_cases hp : IsBinary f ∧ periodTwo f
  · have he : energy V f = volume L * refEnergy V m := by
      rw [energy_periodTwo r.sum r.same_M hp.1 hp.2,hd]
      rfl
    exact ⟨he.ge,iff_of_true he hp⟩
  · obtain ⟨hi,hE⟩ := r.full_excess h₀ f m
    have ht (t : ℝ) (ht : 0 < t) :
        0 < energy (gauss t) f - volume L * refEnergy (gauss t) m := by
      obtain ⟨hl,he⟩ := hg t ht h1 h3 hf hd
      exact sub_pos.mpr (lt_of_le_of_ne hl (fun h => hp (he.mp h.symm)))
    have hs := r.weighted_strict
      (F := fun t => energy (gauss t) f - volume L * refEnergy (gauss t) m) hi ht
    rw [hE] at hs
    have hh := sub_pos.mp hs
    exact ⟨hh.le,iff_of_false hh.ne' hp⟩

theorem Widths.hubbard_five (r : Widths V μ W)
    (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (hg : ∀ t : ℝ, 0 < t → FullQuarters (gauss t)) : HubbardFive V :=
  FullQuarters.five (r.full_quarters h₀ hg) r.k_admissible (r.full_corner_pos h₀)

theorem full_measure_hubbard_five (μ : Measure ℝ) (hpos : ∀ᵐ t ∂μ, 0 < t)
    (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) μ ∧ V w = ∫ t, gauss t w ∂μ)
    (hg : ∀ t : ℝ, 0 < t → FullQuarters (gauss t)) : HubbardFive V := by
  have r : Widths V μ (fun _ => 1) := by
    refine ⟨hs,hne,?_,?_⟩
    · filter_upwards [hpos] with t ht using ⟨ht,zero_le_one⟩
    · intro w _
      simpa only [one_mul] using hv w
  refine r.hubbard_five ?_ hg
  simpa [gauss,Q] using hv 0

theorem smeared_hubbard_five (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hg : ∀ t : ℝ, 0 < t → FullQuarters (gauss t)) :
    HubbardFive (smearedGate d ξ h) :=
  full_measure_hubbard_five (Smear.mix d ξ h) ((Smear.mix_positive hh d ξ).mono fun _ ht => ht.1)
    (smearedGate_summable hd h0 h1 hh) (smearedGate_pos hd h0 h1 hh _)
    (Smear.mix_rep hd h0 h1 hh) hg

end Stripe
