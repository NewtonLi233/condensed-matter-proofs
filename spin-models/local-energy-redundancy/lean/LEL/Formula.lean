import Mathlib.Algebra.Ring.Int.Defs

/-!
# Numerators for the two point-group conventions

All subtraction in these expressions is integer subtraction. The exponents
are natural numbers. The normalization factors are 6 and 12 respectively.
-/

namespace LEL

/-- Numerator for rotations alone, distinguishing mirror images. -/
def closedC (r : ℕ) : ℤ :=
  let m := 3*r*r + r
  let n := 3*r*r
  3 * (2^m - 2^(m/2)) - 2 * (2^n + 2*2^(r*r) - 3)

/-- Numerator for rotations and reflections, identifying mirror images. -/
def closedD (r : ℕ) : ℤ :=
  let m := 3*r*r + r
  let n := 3*r*r
  3 * (2^m - 2^(m/2) + 2^((m+2*r)/2) - 2^((m+2*((r+1)/2))/2)) -
    2 * (2^n + 2*2^(r*r) - 3*2^(m/2))

end LEL
