import FullRange.Basic

namespace FullRange

noncomputable def dpoly (x : ℝ) : ℝ :=
  1 - 6*x^2 + 3*x^3 + 12*x^6 - 12*x^8 - 12*x^11 - 48*x^20

theorem dpoly_zero : dpoly 0 = 1 := by norm_num [dpoly]

/-- Factor the two rising powers against the quadratic loss.
The exact remainders are squares times nonnegative factors. -/
theorem dpoly_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hb : y ≤ 55/100) :
    dpoly y ≤ dpoly x := by
  have hy := le_trans hx hxy
  have h : dpoly x - dpoly y =
      (y^2-x^2)*(6 - 9/2*y - 36*y^4) + 3/2*(y-x)^2*(y+2*x) +
      12*(y^2-x^2)^2*(2*y^2+x^2) + 12*(y^8-x^8) +
      12*(y^11-x^11) + 48*(y^20-x^20) := by
    unfold dpoly
    ring
  have ha : 0 ≤ 6 - 9/2*y - 36*y^4 := by
    linarith only [hb, pow_le_pow_left₀ hy hb 4]
  have hdiff (k : ℕ) : 0 ≤ y^k - x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
  have h2 := hdiff 2
  have h8 := hdiff 8
  have h11 := hdiff 11
  have h20 := hdiff 20
  rw [← sub_nonneg, h]
  positivity

/-- On [54/100,1] the cubic factor is bounded above by its strictly
negative value at 54/100. -/
theorem cluster_quartic_nonpos {x : ℝ} (ha : 54/100 ≤ x) (hb : x ≤ 1) :
    2 - 5*x + 6*x^3 - 3*x^4 ≤ 0 := by
  let a : ℝ := 54/100
  have hx : 0 ≤ x := by linarith
  have h0 : 3*a^3 - 3*a^2 - 3*a + 2 ≤ 0 := by norm_num [a]
  have h1 : 3*x^3 - 3*x^2 - 3*x + 2 =
      3*a^3 - 3*a^2 - 3*a + 2 -
      3*(x-a)*((1-x)*(x+a) + (1-a^2)) := by ring
  have h2 : 0 ≤ 3*(x-a)*((1-x)*(x+a) + (1-a^2)) := by
    have hxa : 0 ≤ x-a := sub_nonneg.mpr ha
    have ha0 : 0 ≤ a := by norm_num [a]
    have hxb : 0 ≤ 1-x := sub_nonneg.mpr hb
    have ha2 : 0 ≤ 1-a^2 := by norm_num [a]
    positivity
  rw [show 2 - 5*x + 6*x^3 - 3*x^4 =
      (1-x)*(3*x^3 - 3*x^2 - 3*x + 2) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (by linarith only [h0,h1,h2])

/-- Twice the first excess U equals the second excess V plus A−4B+3C. -/
theorem cluster_U_pos {M A B C : ℝ} (hv : 0 < 2*M - 5*A + 6*B - 3*C)
    (hgap : 0 < A - 4*B + 3*C) : 0 < M - 2*A + B := by
  linarith

/-- All five excess costs, in the order V, U, U+B−C, U+C−D, U+B−D.
The strict order A>B is unnecessary once the two gaps are known. -/
theorem cluster_costs_pos {M A B C D : ℝ} (hv : 0 < 2*M - 5*A + 6*B - 3*C)
    (hgap : 0 < A - 4*B + 3*C) (hbc : C < B) (hcd : D < C) :
    0 < 2*M - 5*A + 6*B - 3*C ∧ 0 < M - 2*A + B ∧
    0 < (M - 2*A + B) + B - C ∧ 0 < (M - 2*A + B) + C - D ∧
    0 < (M - 2*A + B) + B - D := by
  have hu := cluster_U_pos hv hgap
  exact ⟨hv, hu, by linarith, by linarith, by linarith⟩

end FullRange

