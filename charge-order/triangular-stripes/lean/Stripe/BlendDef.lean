import Stripe.Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Absolutely summable Gaussian mixtures
Only interactions at distinct lattice sites are prescribed. This avoids
a divergent self term even for an integrable long-range interaction.
-/
noncomputable section
namespace Stripe
open MeasureTheory

def GaussianBlend (V : Site → ℝ) : Prop :=
  Summable V ∧ 0 < V (1,0) ∧ ∃ W : ℝ → ℝ, (∀ t, 0 < t → 0 ≤ W t) ∧
    ∀ w : Site, w ≠ 0 →
    IntegrableOn (fun t => W t * gauss t w) (Set.Ioi 0) ∧
    V w = ∫ t in Set.Ioi (0 : ℝ), W t * gauss t w

end Stripe
