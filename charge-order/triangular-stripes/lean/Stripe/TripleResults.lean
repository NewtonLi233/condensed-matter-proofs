import Stripe.Full
import Stripe.TriplePhysical

/-!
# Uniform atomic plateaux for Gaussian and projected interactions

For every positive width and for positive mixtures including the natural
on-site term, all five fillings have a positive uniform physical charge
bound. The same constants control defects across all periodic cells.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory

theorem gaussian_quarter_gaps (t : ℝ) (ht : 0 < t) : QuarterGaps (gauss t) := by
  have hp := thetaM_pos ht
  rcases le_total t (3/5) with h|h
  · exact triple_gaps (by positivity) (gaussian_triple_low ht h) hp (gauss_summable ht)
      (PowerLift.n_pos ht)
  rcases le_total t (3/4) with h'|h'
  · exact triple_gaps (by positivity) (gaussian_triple_mid h h') hp (gauss_summable ht)
      (by decide)
  exact hubbard_gaps (gauss_summable ht) (gaussianSlope_pos ht)
    (gaussianMargin_pos ht) (gaussian_supports ht) (hubbardFourCost_gauss_pos h')

theorem gaussian_integer_gaps {t : ℝ} (ht : 0 < t) : AtomicFiveGaps (gauss t) :=
  ⟨gaussian_quarter_gaps t ht,third_gaps (corner_admissible ht) (K.thetaK_pos ht)⟩

theorem Widths.integer_gaps {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}
    (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ) :
    AtomicFiveGaps V :=
  r.atomic_five_gaps h₀ gaussian_quarter_gaps

theorem measure_integer_gaps {V : Site → ℝ} (μ : Measure ℝ)
    (hpos : ∀ᵐ t ∂μ, 0 < t) (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) μ ∧ V w = ∫ t, gauss t w ∂μ) :
    AtomicFiveGaps V :=
  full_measure_hubbard_gaps μ hpos hs hne hv gaussian_quarter_gaps

theorem projected_integer_gaps {d ξ h : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hh : 0 < h) : AtomicFiveGaps (smearedGate d ξ h) :=
  smeared_hubbard_gaps hd h0 h1 hh gaussian_quarter_gaps

end Stripe
