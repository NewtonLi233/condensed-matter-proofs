import Stripe.TripleMix
import Stripe.FullLow
import Stripe.Horizontal
import Stripe.VerticalMid

/-!
# Five commensurate crystals without a hard-core assumption

When the Gaussian mixture also supplies the on-site interaction, the same
five minimizers hold even among all nonnegative integer occupations at
fixed filling. Small widths require an unbounded family of integral triangle
powers. The degree chosen for an individual width does not enter the
statement for a mixed potential.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory

theorem gaussian_triple_low {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3/5) :
    TripleSupport (gauss t) (PowerLift.n t) (theta t π 0 * exp (-4/t) / 1200) :=
  FullLow.nonlinear ht (by linarith) _ (exp_pos _)
    (fun _ _ hh hv hc => Horizontal.lifted ht ht' hh hv hc)

theorem gaussian_triple_mid {t : ℝ} (ht : 3/5 ≤ t) (ht' : t ≤ 3/4) :
    TripleSupport (gauss t) 1 (theta t π 0 / 1200) := by
  have he := FullLow.nonlinear (by linarith : 0 < t) (by linarith) 1 (by norm_num : (0:ℝ) < 1)
    (fun _ _ hh hv hc => by
      simpa only [pow_one,one_mul] using (VerticalMid.chamber ht ht' hh hv hc))
  simpa only [mul_one] using he

theorem gaussian_full_quarters (t : ℝ) (ht : 0 < t) : FullQuarters (gauss t) := by
  intro L _ m f h1 h3 hf hd
  have hp := thetaM_pos ht
  rcases le_total t (3/5) with h|h
  · exact triple_quarters (gauss_summable ht) (gauss_equalM t) (by positivity)
      (gaussian_triple_low ht h) hp h1 h3 hf hd
  rcases le_total t (3/4) with h'|h'
  · exact triple_quarters (gauss_summable ht) (gauss_equalM t) (by positivity)
      (gaussian_triple_mid h h') hp h1 h3 hf hd
  exact hubbard_quarters (gauss_summable ht) (gauss_equalM t) (gaussianSlope_pos ht).le
    (gaussianMargin_pos ht) (gaussian_supports ht) (hubbardFourCost_gauss_pos h') h1 h3 hf hd

theorem gaussian_integer_five {t : ℝ} (ht : 0 < t) : HubbardFive (gauss t) :=
  FullQuarters.five (gaussian_full_quarters t ht) (corner_admissible ht) (K.thetaK_pos ht)

theorem measure_integer_five {V : Site → ℝ} (μ : Measure ℝ)
    (hpos : ∀ᵐ t ∂μ, 0 < t) (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) μ ∧ V w = ∫ t, gauss t w ∂μ) :
    HubbardFive V :=
  full_measure_hubbard_five μ hpos hs hne hv gaussian_full_quarters

theorem projected_integer_five {d ξ h : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hh : 0 < h) : HubbardFive (smearedGate d ξ h) :=
  smeared_hubbard_five hd h0 h1 hh gaussian_full_quarters

end Stripe
