import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

namespace FullRange

variable {G : Type} [AddCommGroup G]


def Binary {T : Type} (f : T → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

abbrev Torus (q : ℕ) := ZMod (3*q) × ZMod (3*q)

def color {q : ℕ} (z : Torus q) : ZMod 3 :=
  ZMod.castHom (show 3 ∣ 3*q from dvd_mul_right _ _) (ZMod 3) (z.1-z.2)

noncomputable def crystal {q : ℕ} (r : ZMod 3) (z : Torus q) : ℝ :=
  if color z = r then 1 else 0

def Perfect (f : G → ℝ) (u v : G) : Prop := ∀ x,
  f x + f (x+u) + f (x+v) = 1 ∧ f x + f (x-u) + f (x-v) = 1

variable [Fintype G]

noncomputable def count (f : G → ℝ) : ℝ := ∑ x, f x

noncomputable def pair (f : G → ℝ) (d : G) : ℝ := ∑ x, f x * f (x+d)

noncomputable def nn (f : G → ℝ) (u v : G) : ℝ :=
  pair f u + pair f v + pair f (v-u)

theorem sum_shift (f : G → ℝ) (d : G) : (∑ x, f (x+d)) = count f :=
  Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)

theorem pair_shift (f : G → ℝ) (a b : G) :
    (∑ x, f (x+a) * f (x+b)) = pair f (b-a) := by
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro x
  change f (x+a) * f (x+b) = f (x+a) * f (x+a+(b-a))
  rw [show x+a+(b-a)=x+b by abel]

theorem pair_neg (f : G → ℝ) (a : G) : pair f (-a) = pair f a := by
  have h := pair_shift f a 0
  simp only [add_zero, zero_sub] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end FullRange
