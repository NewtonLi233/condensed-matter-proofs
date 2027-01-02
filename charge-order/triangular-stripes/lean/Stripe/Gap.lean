import Stripe.GapBlock

/-!
# Positive chemical-potential intervals from the same support bound

The Γ curvature is kept explicitly. A nonzero share of the nearest-neighbour
coefficient is used to control the integer block loss, which yields a cusp
at each commensurate filling. All formulas use ordered full interactions.
-/
noncomputable section
namespace Stripe
open Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {a b : ℝ}

def nnSupport (m : ℕ) (ν : ℝ) : ℝ := 3*((m:ℝ)-1)*ν - (m:ℝ)*((m:ℝ)-1)/2

theorem nnSupport_le {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) (ν : ℝ) :
    nnSupport m ν ≤ nnFloor ν := by
  have h : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  unfold nnFloor
  rcases h with rfl|rfl|rfl
  · rw [show nnSupport 1 ν = 0 by unfold nnSupport; push_cast; ring]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · rw [show nnSupport 2 ν = 3*ν-1 by unfold nnSupport; push_cast; ring]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [show nnSupport 3 ν = 6*ν-3 by unfold nnSupport; push_cast; ring]
    exact le_max_right _ _

theorem NN_ge_support (hf : IsBinary f) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    volume L * nnSupport m (density f) ≤ NN f :=
  (mul_le_mul_of_nonneg_left (nnSupport_le h1 h3 _) (volume_pos L).le).trans (NN_bound hf)

theorem gas_bound_simple (hs : Summable V) (hc : Supports V a b) (hf : IsBinary f) :
    volume L * (symbol V π 0 * density f + gamma V a * density f ^ 2) +
    2*a*(volume L * density f + NN f) + b/2 * defects f ≤ energy V f := by
  apply le_trans _ (gas_bound_slack hs hc hf)
  unfold gasFloor gamma
  exact le_of_eq (by ring)

theorem gap_identity (V : Site → ℝ) (a b : ℝ) (m : ℕ) (ν : ℝ) :
    refEnergy V m + gapSlope V a b m * (ν-refDensity m) +
      gamma V a * (ν-refDensity m)^2 =
      symbol V π 0 * ν + gamma V a * ν^2 +
      2*(a-gapDelta a b)*(ν + nnSupport m ν) + gapDelta a b/2*(8*m*ν - (m:ℝ)^2) := by
  unfold refEnergy gapSlope gamma refDensity nnSupport
  ring

theorem finite_gap (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (hf : IsBinary f) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    volume L * (refEnergy V m + gapSlope V a b m * (density f - refDensity m) +
      gamma V a * (density f - refDensity m)^2) +
      gapDelta a b/2 * blockLoss f m + b/4 * defects f ≤ energy V f := by
  have hd : 0 ≤ gapDelta a b := le_min ha hb
  have hx : 0 ≤ a-gapDelta a b := sub_nonneg.mpr (min_le_left _ _)
  have hy : 0 ≤ b-gapDelta a b := sub_nonneg.mpr (min_le_right _ _)
  have hn := mul_le_mul_of_nonneg_left (NN_ge_support hf h1 h3) hx
  have hl := mul_le_mul_of_nonneg_left (blockLoss_upper hf m) hd
  have hg := mul_nonneg hy (defects_nonneg f)
  rw [gap_identity]
  refine le_trans ?_ (gas_bound_simple hs hc hf)
  linarith only [hn,hl,hg]

theorem finite_plateau (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (hf : IsBinary f) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    volume L * (refEnergy V m + gapSlope V a b m * (density f - refDensity m) +
      gamma V a * (density f - refDensity m)^2) +
      2 * gapDelta a b * volume L * |density f - refDensity m| + b/4 * defects f ≤
      energy V f := by
  refine le_trans ?_ (finite_gap hs ha hb hc hf h1 h3)
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have hd : 0 ≤ gapDelta a b := le_min ha hb
  unfold refDensity
  have h := mul_le_mul_of_nonneg_left (blockLoss_lower hf m) hd
  linarith only [h]

end Stripe
