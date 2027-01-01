import FullRange

namespace FullRange

noncomputable def h2poly (x : ℝ) : ℝ :=
  1 - 8*x^2 + 10*x^3 - 18*x^6 - 22*x^8 - 67*x^11 - 200*x^20

/-- The sixth-order term absorbs the part of the cubic increase
not controlled by the quadratic term near the right endpoint. -/
theorem h2poly_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hb : y ≤ 55/100) :
    h2poly y ≤ h2poly x := by
  have hy := le_trans hx hxy
  have hf : 0 ≤ 8 - 15*y + 18*y^4 := by
    by_cases h : y ≤ 1/2
    · linarith only [h, pow_nonneg hy 4]
    · have h' : (1:ℝ)/2 ≤ y := le_of_not_ge h
      linarith only [hb, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h' 4]
  have h : h2poly x - h2poly y =
      (y^2-x^2)*(8-15*y+18*y^4) + 5*(y-x)^2*(y+2*x) +
      18*x^2*(y^4-x^4) + 22*(y^8-x^8) + 67*(y^11-x^11) + 200*(y^20-x^20) := by
    unfold h2poly
    ring
  have hdiff (k : ℕ) : 0 ≤ y^k - x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
  have h2 := hdiff 2
  have h4 := hdiff 4
  have h8 := hdiff 8
  have h11 := hdiff 11
  have h20 := hdiff 20
  rw [← sub_nonneg, h]
  positivity

theorem h2poly_at_54 : h2poly (54/100) < 0 := by norm_num [h2poly]

theorem second_quartic_factor (x : ℝ) :
    -1 + 3*x - 5*x^3 + 3*x^4 = (1-x)^2*(3*x^2+x-1) := by ring

theorem second_quartic_nonneg {x : ℝ} (ha : 54/100 ≤ x) (_hb : x ≤ 1) :
    0 ≤ -1 + 3*x - 5*x^3 + 3*x^4 := by
  rw [second_quartic_factor]
  apply mul_nonneg (sq_nonneg _)
  linarith only [ha, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 54/100) ha 2]

theorem second_remainder_pos {x : ℝ} (hx : 0 < x) (hb : x ≤ 55/100) :
    0 < x^3 - 6*x^7 + 6*x^9 - 9*x^12 := by
  have hp : 0 < 1 - 6*x^4 - 9*x^9 := by
    linarith only [pow_le_pow_left₀ hx.le hb 4, pow_le_pow_left₀ hx.le hb 9]
  rw [show x^3 - 6*x^7 + 6*x^9 - 9*x^12 = x^3*(1 - 6*x^4 - 9*x^9) + 6*x^9 by ring]
  positivity

/-- The two shell comparisons required to separate the second energy level. -/
theorem second_polynomial_comparison {x S T X : ℝ}
    (ht : T ≤ x^3+2*x^9+2*x^12+10*x^21)
    (hs : x^3+x^9+x^12 ≤ S)
    (hr : X ≤ 2*x^7+5*x^12) :
    let K := x-5*T+4*x^4
    let J := 3*(x+x^4+X)-6*S
    x*h2poly x ≤ 4*K-(3*J-6*x+6*x^3-3*x^4) ∧
    x^3-6*x^7+6*x^9-9*x^12 ≤ -J+3*x-5*x^3+3*x^4 := by
  dsimp only [h2poly]
  constructor <;> linarith only [ht,hs,hr]

/-- Ordering of the two candidate excitations and the three competitors. -/
theorem second_level_order {J A B C K : ℝ}
    (hv : 0 < 2*J-5*A+6*B-3*C)
    (hvu : 2*J-5*A+6*B-3*C < J-2*A+B)
    (hbc : C < B)
    (hk : (J-A)+(2*J-5*A+6*B-3*C) < 4*K) :
    let D := J-A
    let U := J-2*A+B
    let V := 2*J-5*A+6*B-3*C
    D < D+V ∧ D+V < 4*K ∧ D+V < D+U ∧ D+V < J-C ∧ D+V < 3/2*D := by
  dsimp only
  exact ⟨by linarith, hk, by linarith, by linarith, by linarith⟩

end FullRange

