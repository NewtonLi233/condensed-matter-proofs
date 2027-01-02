import Stripe.Triple

/-!
# Uniform integer-occupation estimates

The positive coefficient controls changes in density, the appropriate
local ordering defect, and the number of ordered on-site pairs. It uses
the same ordered-interaction convention as the energy.
-/
noncomputable section
namespace Stripe

def AtomicPlateau (V : Site → ℝ) (ν e c w : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
    volume L * (e + c * (density f - ν)) +
      w * (volume L * |density f - ν| + defects f + doublons f) ≤ energy V f

def AtomicGap (V : Site → ℝ) (ν e : ℝ) : Prop :=
  ∃ c w : ℝ, 0 < w ∧ AtomicPlateau V ν e c w

def QuarterGaps (V : Site → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 3 → AtomicGap V (refDensity m) (refEnergy V m)

def KAtomicPlateau (V : Site → ℝ) (m : ℕ) (c w : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
    volume L * (kEnergy V m + c * (density f - kDensity m)) +
      w * (volume L * |density f - kDensity m| + kLoss f m + doublons f) ≤ energy V f

def KAtomicGap (V : Site → ℝ) (m : ℕ) : Prop :=
  ∃ c w : ℝ, 0 < w ∧ KAtomicPlateau V m c w

def ThirdGaps (V : Site → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 2 → KAtomicGap V m

def AtomicFiveGaps (V : Site → ℝ) : Prop := QuarterGaps V ∧ ThirdGaps V

end Stripe
