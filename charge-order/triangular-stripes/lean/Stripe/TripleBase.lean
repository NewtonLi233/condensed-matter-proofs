import Stripe.KBase

/-! Supports by integral powers of the squared elementary triangle multiplier. -/
noncomputable section
namespace Stripe
open Real

def TripleSupport (V : Site → ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ x y : ℝ, symbol V π 0 * (nn x y + 3)^n + b * defect x y ≤ symbol V x y

end Stripe
