import Stripe.HubbardBlock
import Stripe.GapBox

/-!
# M-point lower bounds at finite U

The coefficient of the ordered on-site pair count combines the change in
Parseval mass, the triangle bound, and the integer block estimate. At one
quarter a stronger coefficient follows from nonnegative bond products.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {a b : ℝ} {m : ℕ}

def hubbardFourCost (V : Site → ℝ) (a b : ℝ) : ℝ := symbol V π 0 - a + gapDelta a b

def singleQuarterCost (V : Site → ℝ) (a b : ℝ) : ℝ :=
  symbol V π 0 + 2 * (a - gapDelta a b)

theorem occupation_mBound (hs : Summable V) (hc : Supports V a b) (f : Cell L → ℝ) :
    volume L * (symbol V π 0 * density f + gamma V a * density f ^ 2) +
      2*a*(volume L * density f + NN f) + b/2 * defects f +
      (symbol V π 0 + 2*a) * doublons f ≤ energy V f := by
  have he (q : Cell L) :
      mass f q * supportedValue V a b q =
      mass f q * (symbol V π 0 + 2*a) + a * (mass f q * nn (mode q.1) (mode q.2)) +
      b * (mass f q * defect (mode q.1) (mode q.2)) +
      (if q = 0 then mass f q * gamma V a else 0) := by
    simp only [supportedValue,gamma,← mul_ite_zero]
    ring
  rw [energy_fourier hs]
  refine le_trans (b := ∑ q : Cell L, mass f q * supportedValue V a b q) ?_
    (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (supportedValue_le hc q) (mass_nonneg f q))
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    total_mass,corr_zero_occupation,mass_nn,mass_defect,Finset.sum_ite_eq',mem_univ,ite_true,
    mass_zero_mode]
  exact le_of_eq (by ring)

theorem occupation_four_support (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) {t : ℝ}
    (ht : volume L * nnSupport m (density f) ≤ NN f + t * doublons f) :
    volume L * (refEnergy V m + gapSlope V a b m * (density f - refDensity m) +
      gamma V a * (density f - refDensity m)^2) +
      gapDelta a b/2 * blockLoss f m + b/4 * defects f +
      (symbol V π 0 + 2 * (a - gapDelta a b) * (1-t)) * doublons f ≤ energy V f := by
  have hd : 0 ≤ gapDelta a b := le_min ha hb
  have hx : 0 ≤ a-gapDelta a b := sub_nonneg.mpr (min_le_left _ _)
  have hy : 0 ≤ b-gapDelta a b := sub_nonneg.mpr (min_le_right _ _)
  have hn := mul_le_mul_of_nonneg_left ht hx
  have hl := mul_le_mul_of_nonneg_left (occupation_blockLoss_upper f m) hd
  have hg := mul_nonneg hy (defects_nonneg f)
  rw [gap_identity]
  linarith only [hn,hl,hg,occupation_mBound hs hc f]

theorem hubbard_four_gap (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hf : IsOccupation f) (m : ℕ) :
    volume L * (refEnergy V m + gapSlope V a b m * (density f - refDensity m) +
      gamma V a * (density f - refDensity m)^2) +
      gapDelta a b/2 * blockLoss f m + b/4 * defects f +
      hubbardFourCost V a b * doublons f ≤ energy V f := by
  have he := occupation_four_support hs ha hb hc (hf.NN_support m)
  unfold hubbardFourCost
  linarith only [he]

theorem singleQuarter_gap (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hf : IsOccupation f) :
    volume L * (refEnergy V 1 + gapSlope V a b 1 * (density f - refDensity 1) +
      gamma V a * (density f - refDensity 1)^2) +
      gapDelta a b/2 * blockLoss f 1 + b/4 * defects f +
      singleQuarterCost V a b * doublons f ≤ energy V f := by
  have ht : volume L * nnSupport 1 (density f) ≤ NN f + 0 * doublons f := by
    simpa [nnSupport] using hf.NN_nonneg
  have he := occupation_four_support hs ha hb hc ht
  simpa only [sub_zero,mul_one,singleQuarterCost] using he

theorem occupation_four_round (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : IsOccupation f) {c : ℝ}
    (he : volume L * (refEnergy V m + gapSlope V a b m * (density f - refDensity m) +
      gamma V a * (density f - refDensity m)^2) +
      gapDelta a b/2 * blockLoss f m + b/4 * defects f + c * doublons f ≤ energy V f) :
    volume L * plateauFloor V a b m (density f) + b/4 * defects f +
      c * doublons f ≤ energy V f := by
  have hh := mul_le_mul_of_nonneg_left (hf.blockLoss_lower m)
    (show 0 ≤ gapDelta a b from le_min ha hb)
  unfold plateauFloor
  linarith only [hh,he]

theorem hubbard_four_plateau (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hf : IsOccupation f) (m : ℕ) :
    volume L * plateauFloor V a b m (density f) + b/4 * defects f +
      hubbardFourCost V a b * doublons f ≤ energy V f :=
  occupation_four_round ha hb hf (hubbard_four_gap hs ha hb hc hf m)

theorem singleQuarter_plateau (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hf : IsOccupation f) :
    volume L * plateauFloor V a b 1 (density f) + b/4 * defects f +
      singleQuarterCost V a b * doublons f ≤ energy V f :=
  occupation_four_round ha hb hf (singleQuarter_gap hs ha hb hc hf)

end Stripe
