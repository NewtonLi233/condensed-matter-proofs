import Stripe.TripleOffset

/-!
# A uniform cusp from integral four-site blocks

After n triangle additions a block count is multiplied by 3ⁿ, up to a
drift controlled by two-step differences. If its original integer count
is wrong by even one particle, the error must be paid for either by this
drift or by the ordered-pair polynomial in the recentered field.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m n : ℕ} {q : ℤ} {s : ℝ}

omit [NeZero L] in
theorem IsOccupation.block_integral_gap (hf : IsOccupation f) (x : Cell L)
    (hn : blockCount f x - (m:ℝ) ≠ 0) : 1 ≤ |blockCount f x - (m:ℝ)| := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hn)
  rw [mul_one,← pow_two,sq_abs]
  exact occupation_rounding (hf.int_block x) m

omit [NeZero L] in
theorem TripleOffset.block_penalty (h : TripleOffset m n q s)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hf : IsOccupation f) (x : Cell L) :
    (3^n - 3 : ℝ) * |blockCount f x - (m:ℝ)| ≤
      blockCount (orderedAt (recentered f n q s)) x + |triIterError f n x| := by
  by_cases hz : blockCount f x - (m:ℝ) = 0
  · rw [hz,abs_zero,mul_zero]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (h.recentered_nonneg hf _)
      (h.recentered_nonneg hf _)) (h.recentered_nonneg hf _)) (h.recentered_nonneg hf _))
        (abs_nonneg _)
  have hb := block_ordered_range (recentered f n q s) x h1 h3
  rw [h.block f x,abs_mul,h.abs,one_mul] at hb
  have ht := abs_sub ((3:ℝ)^n * (blockCount f x - (m:ℝ)) + triIterError f n x)
    (triIterError f n x)
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 3^n by positivity)] at ht
  linarith only [ht,hb,hf.block_integral_gap x hz]

theorem block_density_abs (f : Cell L → ℝ) (m : ℕ) :
    4 * volume L * |density f - refDensity m| ≤ ∑ x, |blockCount f x - (m:ℝ)| := by
  have h := Finset.abs_sum_le_sum_abs (fun x => blockCount f x - (m:ℝ)) univ
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  rw [sum_sub_distrib,block_sum,sum_const,card_univ,nsmul_eq_mul,hv] at h
  rw [show 4 * (volume L * density f) - volume L * (m:ℝ) =
      4 * volume L * (density f - refDensity m) by unfold refDensity; ring,
    abs_mul,abs_of_pos (mul_pos (by norm_num) (volume_pos L))] at h
  exact h

theorem triIter_nine (hn : 2 ≤ n) : (9:ℝ) ≤ 3^n := by
  have h : (3:ℝ)^2 ≤ 3^n := pow_le_pow_right₀ (by norm_num) hn
  norm_num at h
  exact h

theorem TripleOffset.density_penalty (h : TripleOffset m n q s)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hn : 2 ≤ n) (hf : IsOccupation f) :
    (3^n - 3 : ℝ) * (volume L * |Stripe.density f - refDensity m|) ≤
      doublons (recentered f n q s) + (n:ℝ) * 3^n / 6 * defects f := by
  have hh := Finset.sum_le_sum (s := univ) (fun x _ => h.block_penalty h1 h3 hf x)
  rw [← Finset.mul_sum,sum_add_distrib,ordered_sum] at hh
  have hx := mul_le_mul_of_nonneg_left (block_density_abs f m)
    (show (0:ℝ) ≤ 3^n - 3 by linarith only [triIter_nine hn])
  linarith only [hh,hx,hf.triIterError_sum n]

end Stripe
