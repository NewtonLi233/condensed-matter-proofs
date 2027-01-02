import Stripe.TripleFourier
import Stripe.GapDefs

/-!
# An integer variance estimate at every depth

Multiplication by three takes a multiple of a quarter to an integer
minus that same multiple. After n steps the mean therefore differs
from an integer by the original mean, with an alternating sign.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m : ℕ}

theorem triple_quarter_shift (m n : ℕ) :
    ∃ q : ℤ, (3:ℝ)^n * refDensity m = (q:ℝ) + refDensity m ∨
      (3:ℝ)^n * refDensity m = (q:ℝ) - refDensity m := by
  induction n with
  | zero => exact ⟨0,Or.inl (by simp)⟩
  | succ n ih =>
    obtain ⟨q,hq|hq⟩ := ih
    · refine ⟨3*q+(m:ℤ),Or.inr ?_⟩
      push_cast
      rw [pow_succ]
      unfold refDensity at hq ⊢
      linarith only [hq]
    · refine ⟨3*q-(m:ℤ),Or.inl ?_⟩
      push_cast
      rw [pow_succ]
      unfold refDensity at hq ⊢
      linarith only [hq]

theorem IsOccupation.integer_square_sum (hf : IsOccupation f) (q : ℤ) :
    volume L * |density f - (q:ℝ)| ≤
      corr f 0 - 2 * (volume L * density f) * (q:ℝ) + volume L * (q:ℝ)^2 := by
  have hx (x : Cell L) : |f x - (q:ℝ)| ≤ (f x - (q:ℝ))^2 := by
    obtain ⟨t,ht⟩ := hf.integral x
    have h : |t-q| ≤ (t-q)^2 := by
      have hneg := Int.le_self_sq (-(t-q))
      rw [neg_sq] at hneg
      exact abs_le.mpr ⟨neg_le.mp hneg,Int.le_self_sq _⟩
    rw [ht]
    exact_mod_cast h
  have hs := (Finset.abs_sum_le_sum_abs (fun x => f x - (q:ℝ)) univ).trans
    (Finset.sum_le_sum (fun x _ => hx x))
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  have hh : (∑ x, f x ^ 2) = corr f 0 := by simp only [corr,add_zero,sq]
  simp only [sub_sq,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hv,
    ← Finset.sum_mul,← Finset.mul_sum,hh,total_population] at hs
  rwa [← mul_sub,abs_mul,abs_of_pos (volume_pos L)] at hs

/-- The variance about the *new* mean is bounded by the binary variance
at the original filling. -/
theorem triIter_variance (hf : IsOccupation f) (hd : density f = refDensity m) (n : ℕ) :
    volume L * (refDensity m * (1 - refDensity m)) ≤
      corr (triIter f n) 0 - volume L * (density (triIter f n))^2 := by
  have hn : 0 ≤ refDensity m := by unfold refDensity; positivity
  obtain ⟨q,hq⟩ := triple_quarter_shift m n
  have h := (hf.triIter n).integer_square_sum q
  rw [triIter_density,hd] at h ⊢
  rcases hq with he|he
  · rw [he,add_sub_cancel_left,abs_of_nonneg hn] at h
    rw [he]
    linarith only [h]
  · rw [he,show (q:ℝ) - refDensity m - (q:ℝ) = -refDensity m by ring,
      abs_neg,abs_of_nonneg hn] at h
    rw [he]
    linarith only [h]

end Stripe
