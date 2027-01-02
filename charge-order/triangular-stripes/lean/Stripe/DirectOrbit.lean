import Stripe.DirectDefs

/-!
# Explicit Fourier orbits for the direct-space proof

The phases e^{ix}, e^{-iy}, e^{i(y-x)} have product one. Their power
sums satisfy the cubic Newton recurrence. Multiplying a power sum by
a conjugate power sum and subtracting its diagonal gives the six
ordered monomials of a generic orbit.
-/
noncomputable section
namespace Stripe.Direct
open scoped ComplexConjugate

theorem u_mul (a b : ℝ) : unitArg a * unitArg b = unitArg (a+b) := by
  simp only [unitArg, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem u_conj (a : ℝ) : conj (unitArg a) = unitArg (-a) := by
  simp [unitArg, ← Complex.exp_conj]

theorem u_pow (a : ℝ) (i : ℕ) : unitArg a ^ i = unitArg ((i : ℝ) * a) := by
  simp only [unitArg, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [mul_assoc]

theorem u_re (a : ℝ) : (unitArg a).re = Real.cos a := Complex.exp_ofReal_mul_I_re a

theorem u_im (a : ℝ) : (unitArg a).im = Real.sin a := Complex.exp_ofReal_mul_I_im a

theorem u_norm (a : ℝ) : ‖unitArg a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem freq_norm (x y : ℝ) : ‖freq x y‖ ≤ 3 := by
  unfold freq
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le (unitArg x) (unitArg (-y))) le_rfl).trans ?_
  rw [u_norm, u_norm, u_norm]
  norm_num

theorem freq_re (x y : ℝ) : nn x y = 2 * (freq x y).re := by
  simp only [nn, freq, Complex.add_re, u_re, Real.cos_neg]
  rw [show y-x = -(x-y) by ring, Real.cos_neg]

theorem freq_M : freq Real.pi 0 = -1 := by
  simp only [freq, neg_zero, zero_sub, ← u_conj]
  simp [unitArg, Complex.exp_pi_mul_I]

private theorem cubic_recur (a b c z : ℂ) (hz : z = a+b+c) (hconj : conj z = a*b+b*c+c*a)
    (hone : a*b*c = 1) (n : ℕ) :
    P z n = a^n + b^n + c^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [P]; norm_num
    | 1 => simp only [P, pow_one, hz]
    | 2 => rw [P, hconj, hz]; ring
    | n+3 =>
      rw [P, ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega), hconj, hz]
      calc
        _ = (a+b+c) * (a^(n+2)+b^(n+2)+c^(n+2)) -
                (a*b+b*c+c*a) * (a^(n+1)+b^(n+1)+c^(n+1)) +
                (a*b*c) * (a^n+b^n+c^n) := by rw [hone, one_mul]
        _ = _ := by simp only [pow_add]; ring

theorem P_freq (x y : ℝ) (i : ℕ) : P (freq x y) i =
    unitArg ((i:ℝ)*x) + unitArg ((i:ℝ)*(-y)) + unitArg ((i:ℝ)*(y-x)) := by
  simp only [← u_pow]
  refine cubic_recur _ _ _ _ rfl ?_ ?_ i
  · simp only [freq, map_add, u_conj, u_mul]
    rw [show x + -y = -(y-x) by ring, show -y+(y-x) = -x by ring,
      show y-x+x = -(-y) by ring]
    ac_rfl
  · rw [u_mul,u_mul,show x + -y + (y-x) = 0 by ring]
    simp [unitArg]

theorem defect_freq (x y : ℝ) : defect x y =
    4 * ((freq x y).re + 1) - ((freq x y).re+1)^2 + (freq x y).im^2 := by
  have h := congrArg Complex.re (P_freq x y 2)
  simp only [P, pow_two, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    show (2:ℂ).re=2 by norm_num, show (2:ℂ).im=0 by norm_num, Complex.add_re, u_re, Nat.cast_ofNat] at h
  rw [show (2:ℝ)*(-y) = -(2*y) by ring, Real.cos_neg, show (2:ℝ)*(y-x) = -(2*(x-y)) by ring,
    Real.cos_neg] at h
  unfold defect
  linarith

private theorem phase_diagonal (a : ℝ) (i j : ℕ) :
    unitArg ((i:ℝ)*a) * conj (unitArg ((j:ℝ)*a)) =
      if j ≤ i then unitArg (((i-j:ℕ):ℝ)*a)
      else conj (unitArg (((j-i:ℕ):ℝ)*a)) := by
  rw [u_conj,u_mul]
  split
  next h => rw [Nat.cast_sub h]; congr 1; ring
  next h => rw [Nat.cast_sub (le_of_not_ge h),u_conj]; congr 1; ring

private theorem mixed_formula (x y : ℝ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    H (freq x y) i j =
      unitArg ((i:ℝ)*x) * conj (unitArg ((j:ℝ)*(-y))) +
      unitArg ((i:ℝ)*x) * conj (unitArg ((j:ℝ)*(y-x))) +
      unitArg ((i:ℝ)*(-y)) * conj (unitArg ((j:ℝ)*x)) +
      unitArg ((i:ℝ)*(-y)) * conj (unitArg ((j:ℝ)*(y-x))) +
      unitArg ((i:ℝ)*(y-x)) * conj (unitArg ((j:ℝ)*x)) +
      unitArg ((i:ℝ)*(y-x)) * conj (unitArg ((j:ℝ)*(-y))) := by
  have hd : (if j ≤ i then P (freq x y) (i-j) else conj (P (freq x y) (j-i))) =
      unitArg ((i:ℝ)*x) * conj (unitArg ((j:ℝ)*x)) +
      unitArg ((i:ℝ)*(-y)) * conj (unitArg ((j:ℝ)*(-y))) +
      unitArg ((i:ℝ)*(y-x)) * conj (unitArg ((j:ℝ)*(y-x))) := by
    rw [phase_diagonal, phase_diagonal, phase_diagonal]
    split <;> simp only [P_freq, map_add]
  rw [H, if_neg hi.ne', if_neg hj.ne', hd, P_freq, P_freq]
  simp only [map_add]
  ring

theorem H00 (z : ℂ) : H z 0 0 = 0 := by simp [H]

theorem H_left (x y : ℝ) (i : ℕ) (hi : 0 < i) : (H (freq x y) i 0).re =
    Real.cos (phase (i,0) x y) + Real.cos (phase (0,-(i:ℤ)) x y) +
      Real.cos (phase (-(i:ℤ),i) x y) := by
  simp only [H, if_neg hi.ne', if_pos rfl, if_true, P_freq, Complex.add_re, u_re, phase]
  push_cast
  ring_nf

theorem H_right (x y : ℝ) (j : ℕ) (hj : 0 < j) : (H (freq x y) 0 j).re =
    Real.cos (phase (-(j:ℤ),0) x y) + Real.cos (phase (0,j) x y) +
      Real.cos (phase (j,-(j:ℤ)) x y) := by
  simp only [H, if_neg hj.ne', if_pos rfl, if_true, P_freq, map_add, u_conj,
    Complex.add_re, u_re, phase]
  push_cast
  ring_nf

theorem H_both (x y : ℝ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (H (freq x y) i j).re =
      Real.cos (phase (i,j) x y) + Real.cos (phase ((i:ℤ)+j,-(j:ℤ)) x y) +
      Real.cos (phase (-(j:ℤ),-(i:ℤ)) x y) + Real.cos (phase (j,-(i:ℤ)-j) x y) +
      Real.cos (phase (-(i:ℤ)-j,i) x y) + Real.cos (phase (-(i:ℤ),(i:ℤ)+j) x y) := by
  rw [mixed_formula x y i j hi hj]
  simp only [Complex.add_re, u_conj, u_mul, u_re, phase]
  push_cast
  ring_nf

end Stripe.Direct
