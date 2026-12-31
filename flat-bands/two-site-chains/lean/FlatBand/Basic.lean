import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace FlatBand

/-- The Fourier symbol of a finite set of unit-weight displacements. -/
noncomputable def symb (s : Finset ℤ) (z : ℂ) : ℂ := ∑ k ∈ s, z ^ k

end FlatBand
