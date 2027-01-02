import Stripe.ScalarPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# Alternating cosine polynomial bounds by integrating derivative inequalities

Each auxiliary function vanishes at zero and has the preceding function
as derivative. Nonnegativity propagates by monotonicity on the half-line.
-/
noncomputable section
namespace Stripe.Small
open Real Set

private theorem integrate_nonneg (f d : ℝ → ℝ) (hf : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (d x) x) (h : ∀ x, 0 ≤ x → 0 ≤ d x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hc : ContinuousOn f (Ici 0) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) hc
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))
  intro x hx
  exact hf.symm.le.trans (hm (left_mem_Ici (a := (0:ℝ))) hx hx)

private def rem2 (x : ℝ) := cos x - 1 + x^2/2

private theorem rem2_nn (x : ℝ) (_hx : 0 ≤ x) : 0 ≤ rem2 x := by
  unfold rem2
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private def rem3 (x : ℝ) := sin x - x + x^3/6

private theorem rem3_nn : ∀ x, 0 ≤ x → 0 ≤ rem3 x := by
  apply integrate_nonneg rem3 rem2 (by norm_num [rem3]) _ rem2_nn
  intro x
  have hh := ((Real.hasDerivAt_sin x).sub
    (hasDerivAt_id' x)).add
    (((hasDerivAt_id' x).pow 3).div_const 6)
  exact hh.congr_deriv (by unfold rem2; ring)

private def rem4 (x : ℝ) := -cos x + 1 - x^2/2 + x^4/24

private theorem rem4_nn : ∀ x, 0 ≤ x → 0 ≤ rem4 x := by
  apply integrate_nonneg rem4 rem3 (by norm_num [rem4]) _ rem3_nn
  intro x
  have hh := ((((Real.hasDerivAt_cos x).neg).add
    (hasDerivAt_const x (1 : ℝ))).sub
    (((hasDerivAt_id' x).pow 2).div_const 2)).add
    (((hasDerivAt_id' x).pow 4).div_const 24)
  exact hh.congr_deriv (by unfold rem3; ring)

private def rem5 (x : ℝ) := -sin x + x - x^3/6 + x^5/120

private theorem rem5_nn : ∀ x, 0 ≤ x → 0 ≤ rem5 x := by
  apply integrate_nonneg rem5 rem4 (by norm_num [rem5]) _ rem4_nn
  intro x
  have hh := ((((Real.hasDerivAt_sin x).neg).add
    (hasDerivAt_id' x)).sub
    (((hasDerivAt_id' x).pow 3).div_const 6)).add
    (((hasDerivAt_id' x).pow 5).div_const 120)
  exact hh.congr_deriv (by unfold rem4; ring)

private def rem6 (x : ℝ) := cos x - 1 + x^2/2 - x^4/24 + x^6/720

private theorem rem6_nn : ∀ x, 0 ≤ x → 0 ≤ rem6 x := by
  apply integrate_nonneg rem6 rem5 (by norm_num [rem6]) _ rem5_nn
  intro x
  have hh := ((((Real.hasDerivAt_cos x).sub
    (hasDerivAt_const x (1 : ℝ))).add
    (((hasDerivAt_id' x).pow 2).div_const 2)).sub
    (((hasDerivAt_id' x).pow 4).div_const 24)).add
    (((hasDerivAt_id' x).pow 6).div_const 720)
  exact hh.congr_deriv (by unfold rem5; ring)

private def rem7 (x : ℝ) := sin x - x + x^3/6 - x^5/120 + x^7/5040

private theorem rem7_nn : ∀ x, 0 ≤ x → 0 ≤ rem7 x := by
  apply integrate_nonneg rem7 rem6 (by norm_num [rem7]) _ rem6_nn
  intro x
  have hh := ((((Real.hasDerivAt_sin x).sub
    (hasDerivAt_id' x)).add
    (((hasDerivAt_id' x).pow 3).div_const 6)).sub
    (((hasDerivAt_id' x).pow 5).div_const 120)).add
    (((hasDerivAt_id' x).pow 7).div_const 5040)
  exact hh.congr_deriv (by unfold rem6; ring)

private def rem8 (x : ℝ) := -cos x + 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320

private theorem rem8_nn : ∀ x, 0 ≤ x → 0 ≤ rem8 x := by
  apply integrate_nonneg rem8 rem7 (by norm_num [rem8]) _ rem7_nn
  intro x
  have hh := ((((((Real.hasDerivAt_cos x).neg).add
    (hasDerivAt_const x (1 : ℝ))).sub
    (((hasDerivAt_id' x).pow 2).div_const 2)).add
    (((hasDerivAt_id' x).pow 4).div_const 24)).sub
    (((hasDerivAt_id' x).pow 6).div_const 720)).add
    (((hasDerivAt_id' x).pow 8).div_const 40320)
  exact hh.congr_deriv (by unfold rem7; ring)

private def rem9 (x : ℝ) := -sin x + x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880

private theorem rem9_nn : ∀ x, 0 ≤ x → 0 ≤ rem9 x := by
  apply integrate_nonneg rem9 rem8 (by norm_num [rem9]) _ rem8_nn
  intro x
  have hh := ((((((Real.hasDerivAt_sin x).neg).add
    (hasDerivAt_id' x)).sub
    (((hasDerivAt_id' x).pow 3).div_const 6)).add
    (((hasDerivAt_id' x).pow 5).div_const 120)).sub
    (((hasDerivAt_id' x).pow 7).div_const 5040)).add
    (((hasDerivAt_id' x).pow 9).div_const 362880)
  exact hh.congr_deriv (by unfold rem8; ring)

private def rem10 (x : ℝ) := cos x - 1 + x^2/2 - x^4/24 + x^6/720 - x^8/40320 + x^10/3628800

private theorem rem10_nn : ∀ x, 0 ≤ x → 0 ≤ rem10 x := by
  apply integrate_nonneg rem10 rem9 (by norm_num [rem10]) _ rem9_nn
  intro x
  have hh := ((((((Real.hasDerivAt_cos x).sub
    (hasDerivAt_const x (1 : ℝ))).add
    (((hasDerivAt_id' x).pow 2).div_const 2)).sub
    (((hasDerivAt_id' x).pow 4).div_const 24)).add
    (((hasDerivAt_id' x).pow 6).div_const 720)).sub
    (((hasDerivAt_id' x).pow 8).div_const 40320)).add
    (((hasDerivAt_id' x).pow 10).div_const 3628800)
  exact hh.congr_deriv (by unfold rem9; ring)

theorem cos_small_upper (x : ℝ) (hx : 0 ≤ x) : cos x ≤ cUp (x^2) := by
  have h := rem4_nn x hx
  unfold rem4 at h
  unfold cUp
  linarith

theorem one_minus_cos_upper (x : ℝ) (hx : 0 ≤ x) : 1 - cos x ≤ qUp (x^2) := by
  have h := rem10_nn x hx
  unfold rem10 at h
  unfold qUp
  linarith

end Stripe.Small
