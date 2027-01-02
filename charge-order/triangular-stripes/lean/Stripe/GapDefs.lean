import Stripe.Gas

noncomputable section
namespace Stripe
open Finset Real

def gapDelta (a b : ℝ) : ℝ := min a b
def gamma (V : Site → ℝ) (a : ℝ) : ℝ := symbol V 0 0 - symbol V π 0 - 8*a
def refDensity (m : ℕ) : ℝ := (m:ℝ)/4

def refEnergy (V : Site → ℝ) (m : ℕ) : ℝ :=
  symbol V 0 0 * refDensity m ^2 + symbol V π 0 * refDensity m * (1-refDensity m)

def gapSlope (V : Site → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  2 * gamma V a * refDensity m + symbol V π 0 +
    2*(a-gapDelta a b)*(1+3*((m:ℝ)-1)) + 4*gapDelta a b*m

def blockCount {L : ℕ} (f : Cell L → ℝ) (x : Cell L) : ℝ :=
  f x + f (x+(1,0)) + f (x+(0,1)) + f (x+(1,1))

def blockLoss {L : ℕ} [NeZero L] (f : Cell L → ℝ) (m : ℕ) : ℝ :=
  ∑ x, (blockCount f x - (m:ℝ))^2

theorem gamma_nonneg {V : Site → ℝ} {a b : ℝ} (hc : Supports V a b) : 0 ≤ gamma V a := by
  have h := hc 0 0
  simp [nn,defect] at h
  unfold gamma
  linarith

theorem gapDelta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gapDelta a b :=
  lt_min ha hb

end Stripe
