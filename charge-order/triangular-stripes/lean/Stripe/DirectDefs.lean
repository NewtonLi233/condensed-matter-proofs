import Stripe.Model

/-!
# Direct-space organization of Gaussian lattice shells

The ordered exponents of a monomial can be normalized to (i,0,-j)
by subtracting the median. Their squared triangular distance is the
integer shellQ. P is the power sum of three phases with product one.
-/
noncomputable section
namespace Stripe.Direct
open scoped ComplexConjugate

def unitArg (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def freq (x y : ℝ) : ℂ := unitArg x + unitArg (-y) + unitArg (y-x)

def P (z : ℂ) : ℕ → ℂ
  | 0 => 3
  | 1 => z
  | 2 => z^2 - 2 * conj z
  | n+3 => z * P z (n+2) - conj z * P z (n+1) + P z n

def shellQ (i j : ℕ) : ℕ := i^2+i*j+j^2

def H (z : ℂ) (i j : ℕ) : ℂ :=
  if i = 0 then
    if j = 0 then 0 else conj (P z j)
  else if j = 0 then P z i
  else P z i * conj (P z j) -
    (if j ≤ i then P z (i-j) else conj (P z (j-i)))

def shell (q : ℝ) (z : ℂ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (d+1), q ^ (shellQ i (d-i)) * (H z i (d-i)).re

def theta (q : ℝ) (z : ℂ) : ℝ := 1 + ∑' d : ℕ, shell q z d

end Stripe.Direct
