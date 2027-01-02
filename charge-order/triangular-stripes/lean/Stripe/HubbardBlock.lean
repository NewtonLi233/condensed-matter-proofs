import Stripe.HubbardOccupation
import Stripe.Gap

/-!
# Block and nearest-neighbour inequalities with multiple occupancy

For an integer triangle count T, the product (T−m)(T−m+1) is nonnegative.
Its diagonal contribution gives 3/2 times the number of ordered on-site
pairs in the nearest-neighbour bound. Each ordered pair enters four
different four-site blocks.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

theorem IsOccupation.NN_support (hf : IsOccupation f) (m : ℕ) :
    volume L * nnSupport m (density f) ≤ NN f + 3/2 * doublons f := by
  have hh (x : Cell L) :
      (2 * (m:ℝ) - 1) * triUp f (1,0) (0,1) x - (m:ℝ) * ((m:ℝ)-1) ≤
        triUp f (1,0) (0,1) x ^ 2 := by
    have hi : ∃ z : ℤ, triUp f (1,0) (0,1) x = (z : ℝ) := hf.int_triple _ _ _
    have ht := (neg_le_abs _).trans (occupation_rounding hi m)
    linarith only [ht]
  have h := Finset.sum_le_sum (s := univ) (fun x _ => hh x)
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  rw [sum_sub_distrib,← Finset.mul_sum,kUp_sum,sum_const,card_univ,nsmul_eq_mul,hv,
    occupation_up_sq,corr_zero_occupation] at h
  unfold nnSupport
  linarith only [h]

omit [NeZero L] in
theorem IsOccupation.int_block (hf : IsOccupation f) (x : Cell L) :
    ∃ z : ℤ, blockCount f x = (z : ℝ) := by
  obtain ⟨t,ht⟩ := hf.int_triple x (x+(1,0)) (x+(0,1))
  obtain ⟨d,hd⟩ := hf.integral (x+(1,1))
  exact ⟨t+d,by rw [blockCount,ht,hd,Int.cast_add]⟩

theorem IsOccupation.blockLoss_lower (hf : IsOccupation f) (m : ℕ) :
    4 * volume L * |density f - refDensity m| ≤ blockLoss f m := by
  have h := (Finset.abs_sum_le_sum_abs (fun x => blockCount f x - (m:ℝ)) univ).trans
    (Finset.sum_le_sum (fun x _ => occupation_rounding (hf.int_block x) m))
  have hv : ((Fintype.card (Cell L) : ℕ):ℝ) = volume L := rfl
  rw [sum_sub_distrib,block_sum, sum_const,card_univ,nsmul_eq_mul,hv] at h
  rw [show 4 * (volume L * density f) - volume L * (m:ℝ) =
    4 * volume L * (density f - (m:ℝ)/4) by ring,
    abs_mul,abs_of_pos (mul_pos (by norm_num) (volume_pos L))] at h
  exact h

theorem occupation_blockSquares (f : Cell L → ℝ) :
    (∑ x, blockCount f x ^2) =
      4 * (corr f 0 + NN f) + 2 * (corr f (1,1) - corr f (1,-1)) := by
  let e : Cell L := (1,0)
  let g : Cell L := (0,1)
  let h : Cell L := (1,1)
  have he : h-e = g := by ext <;> simp [e,g,h]
  have hg : h-g = e := by ext <;> simp [e,g,h]
  have hd : e-g = ((1,-1) : Cell L) := by ext <;> simp [e,g]
  have hp (x : Cell L) : blockCount f x ^ 2 =
      blockCount (fun p => f p ^ 2) x + 2 * (f x * f (x+e) + f x * f (x+g) + f x * f (x+h) +
        f (x+g) * f (x+e) + f (x+e) * f (x+h) + f (x+g) * f (x+h)) := by
    unfold blockCount e g h
    ring
  have hc (v : Cell L) : (∑ x, f x * f (x+v)) = corr f v := rfl
  have hh : volume L * density (fun x => f x ^ 2) = corr f 0 := by
    rw [← total_population]
    simp only [corr,add_zero,sq]
  simp only [hp,sum_add_distrib, ← Finset.mul_sum,block_sum,hh,corr_shift_pair,he,hg,hd,hc]
  simp only [e,g,h,NN]
  ring

theorem occupation_blockLoss_upper (f : Cell L → ℝ) (m : ℕ) :
    blockLoss f m ≤ 4 * (volume L * density f + doublons f + NN f) + defects f / 2 -
      8 * m * (volume L * density f) + volume L * (m:ℝ)^2 := by
  have hv : ((Fintype.card (Cell L) : ℕ):ℝ) = volume L := rfl
  simp only [blockLoss, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,occupation_blockSquares,corr_zero_occupation,
    block_sum,Finset.sum_const,card_univ,nsmul_eq_mul,hv]
  linarith only [diagonal_difference f]

end Stripe
