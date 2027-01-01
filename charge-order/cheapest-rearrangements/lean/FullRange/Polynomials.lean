import FullRange.Basic

namespace FullRange

noncomputable def hpoly (x : ℝ) : ℝ :=
  2 - 14*x^2 + 13*x^3 - 6*x^6 - 34*x^8 - 49*x^11 - 200*x^20

noncomputable def gpoly (x : ℝ) : ℝ :=
  1 - 5*x^2 + 4*x^3 - 10*x^8 - 10*x^11 - 50*x^20

/-- The cubic term is absorbed by the quadratic loss. All higher powers
have the correct sign by monotonicity on the nonnegative real line. -/
theorem hpoly_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hb : y ≤ 56/100) :
    hpoly y ≤ hpoly x := by
  have hy := le_trans hx hxy
  have h : hpoly x - hpoly y =
      (y^2-x^2)*(14-39/2*y) + 13/2*(y-x)^2*(y+2*x) +
      6*(y^6-x^6) + 34*(y^8-x^8) + 49*(y^11-x^11) + 200*(y^20-x^20) := by
    unfold hpoly
    ring
  have hdiff (k : ℕ) : 0 ≤ y^k - x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
  rw [← sub_nonneg, h]
  have h2 := hdiff 2
  have h6 := hdiff 6
  have h8 := hdiff 8
  have h11 := hdiff 11
  have h20 := hdiff 20
  have ha : 0 ≤ 14-39/2*y := by linarith
  positivity

theorem gpoly_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hb : y ≤ 56/100) :
    gpoly y ≤ gpoly x := by
  have hy := le_trans hx hxy
  have h : gpoly x - gpoly y =
      (y^2-x^2)*(5-6*y) + 2*(y-x)^2*(y+2*x) +
      10*(y^8-x^8) + 10*(y^11-x^11) + 50*(y^20-x^20) := by
    unfold gpoly
    ring
  have hdiff (k : ℕ) : 0 ≤ y^k - x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
  rw [← sub_nonneg, h]
  have h2 := hdiff 2
  have h8 := hdiff 8
  have h11 := hdiff 11
  have h20 := hdiff 20
  have ha : 0 ≤ 5-6*y := by linarith
  positivity

theorem hpoly_at_48 : 0 < hpoly (48/100) := by norm_num [hpoly]

theorem gpoly_at_56 : 0 < gpoly (56/100) := by norm_num [gpoly]

theorem hpoly_pos {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 48/100) : 0 < hpoly x :=
  lt_of_lt_of_le hpoly_at_48 (hpoly_antitone hx hb (by norm_num))

theorem gpoly_pos {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 56/100) : 0 < gpoly x :=
  lt_of_lt_of_le gpoly_at_56 (gpoly_antitone hx hb le_rfl)

/-- The sign at 1/2 excludes any positivity claim for h on the full interval. -/
theorem hpoly_at_half : hpoly (1/2) < 0 := by norm_num [hpoly]

end FullRange

