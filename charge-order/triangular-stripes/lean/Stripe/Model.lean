import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Triangular lattice in a basis meeting at 60 degrees.
Frequencies x,y are the phases picked up on the two primitive translations.
The origin term is included in the Fourier transform of the Gaussian.
-/
noncomputable section
namespace Stripe
open Real
abbrev Site := ℤ × ℤ

def Q (w : Site) : ℤ := w.1^2 + w.1*w.2 + w.2^2

def phase (w : Site) (x y : ℝ) : ℝ := w.1*x + w.2*y

def symbol (V : Site → ℝ) (x y : ℝ) : ℝ :=
  ∑' w : Site, V w * cos (phase w x y)

def gauss (t : ℝ) (w : Site) : ℝ := exp (-t * (Q w : ℝ))

def theta (t x y : ℝ) : ℝ := symbol (gauss t) x y

def nn (x y : ℝ) : ℝ := 2 * (cos x + cos y + cos (x-y))

def defect (x y : ℝ) : ℝ := 3 - cos (2*x) - cos (2*y) - cos (2*(x-y))

def Supports (V : Site → ℝ) (a b : ℝ) : Prop :=
  ∀ x y : ℝ, symbol V π 0 + a * (nn x y + 2) + b * defect x y ≤ symbol V x y

def Certificate (V : Site → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Supports V a b

end Stripe
