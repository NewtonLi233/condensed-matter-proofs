import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace SingleCell

abbrev Adj (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

structure Simple (A : Adj n) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0

def Eigen (A : Adj n) (x : ℝ) (v : Fin n → ℝ) : Prop :=
  (∃ i, v i ≠ 0) ∧ ∀ i, (∑ j, A i j * v j) = x * v i

end SingleCell
