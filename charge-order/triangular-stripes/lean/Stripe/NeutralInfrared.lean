import Stripe.PoissonSum

/-!
# Reciprocal-space control of a neutral periodic cell

A nonzero frequency in [0,2π)² misses at least one row of each
reciprocal sublattice by a positive distance. On 0 < t ≤ 1 this
loss gives a factor t, cancelling the 1/t in Poisson summation.
No estimate uniform as the frequency approaches zero is required.
-/
noncomputable section
namespace Stripe.Neutral
open Real Poisson

def away (x y : ℝ) : Prop := 0 ≤ x ∧ x < 2*π ∧ 0 ≤ y ∧ y < 2*π ∧ 0 < x+y

private def gap (x : ℝ) : ℝ := min x (2*π-x)

private theorem gap_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 2*π) :
    0 < gap x := lt_min h0 (sub_pos.mpr h1)

private theorem gap_le (x : ℝ) (n : ℤ) : gap x ≤ |x - 2*π*n| := by
  unfold gap
  rcases le_or_gt n 0 with hn|hn
  · have h : (n:ℝ) ≤ 0 := by exact_mod_cast hn
    exact (min_le_left _ _).trans (le_trans
      (sub_le_sub_left (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2*π) h) x
        |>.trans' (sub_zero x).symm.le) (le_abs_self _))
  · have h : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    exact (min_le_right _ _).trans (le_trans
      (by linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*π)])
      (neg_le_abs _))

private theorem peak_compare {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1)
    (x : ℝ) (n : ℤ) :
    peak (a*t) x n ≤ peak (2*a) x n * exp (-((x-2*π*n)^2/(2*a*t))) := by
  unfold peak
  rw [← exp_add, Real.exp_le_exp]
  let z := (x-2*π*n)^2
  have h : t*z ≤ z := mul_le_of_le_one_left (sq_nonneg _) ht'
  change -z/(a*t) ≤ -z/(2*a) + -(z/(2*a*t))
  rw [show -z/(a*t) = (-2*z)/(2*a*t) by ring,
    show -z/(2*a) + -(z/(2*a*t)) = (-(t*z)-z)/(2*a*t) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem peaks_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1)
    (x : ℝ) : peaks (a*t) x ≤ peaks (2*a) x := by
  refine (peak_sum (mul_pos ha ht) x).tsum_le_tsum (fun n => ?_)
    (peak_sum (by positivity : 0 < 2*a) x)
  exact (peak_compare ha ht ht' x n).trans (mul_le_of_le_one_right (peak_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

private theorem peaks_bound_gap {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1)
    (hx : 0 < gap x) :
    peaks (a*t) x ≤ peaks (2*a) x * (2*a*t / (gap x)^2) := by
  have hs := peak_sum (by positivity : 0 < 2*a) x
  unfold peaks
  rw [← tsum_mul_right]
  refine (peak_sum (mul_pos ha ht) x).tsum_le_tsum (fun n => ?_) (hs.mul_right _)
  refine (peak_compare ha ht ht' x n).trans
    (mul_le_mul_of_nonneg_left ?_ (peak_pos _).le)
  rw [Real.exp_neg,← one_div,
    div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx),one_mul]
  have hsq := pow_le_pow_left₀ hx.le (gap_le x n) 2
  rw [sq_abs] at hsq
  have hl := add_one_le_exp ((x-2*π*n)^2/(2*a*t))
  have ht0 : 0 < 2*a*t := by positivity
  apply hsq.trans
  exact (div_le_iff₀ ht0).mp (by linarith only [hl]) |>.trans_eq (mul_comm _ _)

private theorem scale_t {t : ℝ} (ht : 0 < t) :
    scale (3*t) * scale t * t = scale 3 * scale 1 := by
  have ha : ((3*t)/(4*π)) ^ (1/2:ℝ) = (3/(4*π))^(1/2:ℝ)*√t := by
    rw [show 3*t/(4*π) = 3/(4*π)*t by ring,Real.mul_rpow (by positivity) ht.le,
      Real.sqrt_eq_rpow]
  have hb : (t/(4*π)) ^ (1/2:ℝ) = (1/(4*π))^(1/2:ℝ)*√t := by
    rw [show t/(4*π) = 1/(4*π)*t by ring,Real.mul_rpow (by positivity) ht.le,
      Real.sqrt_eq_rpow]
  unfold scale
  rw [ha,hb]
  have hs := Real.sqrt_pos_of_pos ht
  field_simp
  rw [mul_mul_mul_comm,Real.mul_self_sqrt ht.le,mul_comm t]

theorem split_at (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * theta t x y = scale (3*t) * scale t *
      (peaks (3*t) ((x+y)/2) * peaks t ((x-y)/2) +
       peaks (3*t) ((x+y)/2-π) * peaks t ((x-y)/2+π)) := by
  have h := split_theta ht ((x+y)/2) ((x-y)/2)
  rw [show (x+y)/2 + (x-y)/2 = x by ring,show (x+y)/2-(x-y)/2 = y by ring,
    waves_eq (by positivity), waves_eq ht,waves_eq (by positivity),waves_eq ht] at h
  rw [h]
  ring

theorem theta_pos (x y : ℝ) {t : ℝ} (ht : 0 < t) : 0 < theta t x y := by
  have hp (u v : ℝ) : 0 < peaks (3*t) u * peaks t v :=
    mul_pos (peaks_pos (by positivity) _) (peaks_pos ht _)
  have hi : 0 < 2 * theta t x y := by
    rw [split_at _ _ ht]
    exact mul_pos (mul_pos (scale_pos (by positivity)) (scale_pos ht)) (add_pos (hp _ _) (hp _ _))
  linarith

theorem theta_low {x y : ℝ} (h : away x y) :
    ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → theta t x y ≤ C := by
  let u := (x+y)/2
  let v := (x-y)/2
  obtain ⟨hx, hx', hy, hy', hxy⟩ := h
  have hu : 0 < gap u := gap_pos (by unfold u; linarith) (by unfold u; linarith)
  have hv : 0 < gap (v+π) := gap_pos (by unfold v; linarith) (by unfold v; linarith)
  let c₁ := peaks (2*3) u * (2*3 / (gap u)^2) * peaks (2*1) v
  let c₂ := peaks (2*3) (u-π) * (peaks (2*1) (v+π) * (2*1 / (gap (v+π))^2))
  refine ⟨(scale 3 * scale 1 * (c₁+c₂))/2,?_⟩
  intro t ht ht'
  have ht3 : 0 < 3*t := by positivity
  have h1 := peaks_bound_gap (by norm_num : (0:ℝ) < 3) ht ht' hu
  have h2 := peaks_bound (by norm_num : (0:ℝ) < 1) ht ht' v
  have h3 := peaks_bound (by norm_num : (0:ℝ) < 3) ht ht' (u-π)
  have h4 := peaks_bound_gap (by norm_num : (0:ℝ) < 1) ht ht' hv
  rw [one_mul t] at h2 h4
  have first : peaks (3*t) u * peaks t v ≤ t*c₁ := by
    refine (mul_le_mul h1 h2 (peaks_pos ht _).le ((peaks_pos ht3 _).le.trans h1)).trans_eq ?_
    unfold c₁
    ring
  have second : peaks (3*t) (u-π) * peaks t (v+π) ≤ t*c₂ := by
    refine (mul_le_mul h3 h4 (peaks_pos ht _).le ((peaks_pos ht3 _).le.trans h3)).trans_eq ?_
    unfold c₂
    ring
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,split_at x y ht,←scale_t ht,mul_assoc _ t]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (scale_pos ht3) (scale_pos ht)).le
  rw [mul_add]
  exact add_le_add first second

end Stripe.Neutral

