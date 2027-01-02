import Stripe.GapDefs
import Mathlib.Tactic.LinearCombination

/-!
# Integer compression in a four-site block

With A and B the two primitive steps, the sum of squared block occupations
differs from four times the population plus nearest-neighbour count by
a product of centered differences. Its error costs at most half of the
two-step translation defect. No extra assumption on the potential is needed.
-/
noncomputable section
namespace Stripe
open Finset

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

theorem block_sum (f : Cell L → ℝ) :
    (∑ x, blockCount f x) = 4 * (volume L * density f) := by
  unfold blockCount
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    sum_shift f (1,0),sum_shift f (0,1),sum_shift f (1,1),total_population f]
  ring

omit [NeZero L] in
theorem IsBinary.int_block (hf : IsBinary f) (x : Cell L) :
    ∃ t : ℤ, blockCount f x = (t:ℝ) := by
  have hi (y : Cell L) : ∃ z : ℤ, f y = (z:ℝ) := by
    rcases hf y with h|h
    · exact ⟨0,by rw [h,Int.cast_zero]⟩
    · exact ⟨1,by rw [h,Int.cast_one]⟩
  obtain ⟨a,ha⟩ := hi x
  obtain ⟨b,hb⟩ := hi (x+(1,0))
  obtain ⟨c,hc⟩ := hi (x+(0,1))
  obtain ⟨d,hd⟩ := hi (x+(1,1))
  exact ⟨a+b+c+d, by simp only [blockCount,ha,hb,hc,hd,Int.cast_add]⟩

omit [NeZero L] in
theorem IsBinary.block_rounding (hf : IsBinary f) (x : Cell L) (m : ℕ) :
    |blockCount f x - (m:ℝ)| ≤ (blockCount f x - (m:ℝ))^2 := by
  obtain ⟨t,ht⟩ := hf.int_block x
  have h : |t-(m:ℤ)| ≤ (t-(m:ℤ))^2 := by
    have hneg := Int.le_self_sq (-(t-(m:ℤ)))
    rw [neg_sq] at hneg
    exact abs_le.mpr ⟨neg_le.mp hneg,Int.le_self_sq _⟩
  rw [ht]
  exact_mod_cast h

theorem blockLoss_nonneg (f : Cell L → ℝ) (m : ℕ) : 0 ≤ blockLoss f m :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem blockLoss_lower (hf : IsBinary f) (m : ℕ) :
    4 * volume L * |density f - (m:ℝ)/4| ≤ blockLoss f m := by
  have h := (Finset.abs_sum_le_sum_abs (fun x => blockCount f x - (m:ℝ)) univ).trans
    (Finset.sum_le_sum (fun x _ => hf.block_rounding x m))
  have hv : ((Fintype.card (Cell L) : ℕ):ℝ) = volume L := rfl
  rw [sum_sub_distrib,block_sum, sum_const,card_univ,nsmul_eq_mul,hv] at h
  rw [show 4 * (volume L * density f) - volume L * (m:ℝ) =
    4 * volume L * (density f - (m:ℝ)/4) by ring,
    abs_mul,abs_of_pos (mul_pos (by norm_num) (volume_pos L))] at h
  exact h

theorem corr_shift_pair (f : Cell L → ℝ) (u v : Cell L) :
    (∑ x, f (x+u) * f (x+v)) = corr f (v-u) := by
  unfold corr
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro x
  change _ = f (x+u) * f (x+u+(v-u))
  rw [add_assoc,add_sub_cancel]

theorem blockSquares (hf : IsBinary f) :
    (∑ x, blockCount f x ^2) =
      4 * (volume L * density f + NN f) + 2 * (corr f (1,1) - corr f (1,-1)) := by
  let e : Cell L := (1,0)
  let g : Cell L := (0,1)
  let h : Cell L := (1,1)
  have he : h-e = g := by ext <;> simp [e,g,h]
  have hg : h-g = e := by ext <;> simp [e,g,h]
  have hd : e-g = ((1,-1) : Cell L) := by ext <;> simp [e,g]
  have hp (x : Cell L) : blockCount f x ^ 2 =
      blockCount f x + 2 * (f x * f (x+e) + f x * f (x+g) + f x * f (x+h) +
        f (x+g) * f (x+e) + f (x+e) * f (x+h) + f (x+g) * f (x+h)) := by
    change (f x + f (x+e) + f (x+g) + f (x+h))^2 =
      f x + f (x+e) + f (x+g) + f (x+h) + _
    linear_combination hf.sq x + hf.sq (x+e) + hf.sq (x+g) + hf.sq (x+h)
  have hc (v : Cell L) : (∑ x, f x * f (x+v)) = corr f v := rfl
  simp only [hp,sum_add_distrib, ← Finset.mul_sum,block_sum,corr_shift_pair,he,hg,hd,hc]
  simp only [e,g,h,NN]
  ring

theorem opposite_diff (f : Cell L → ℝ) (v : Cell L) :
    (∑ x, (f (x+v) - f (x + -v))^2) = diffSq f (v+v) := by
  unfold diffSq
  apply Fintype.sum_equiv (Equiv.addRight (-v))
  intro x
  change _ = (f (x + -v + (v+v)) - f (x + -v))^2
  rw [add_assoc,neg_add_cancel_left]

theorem cross_opposite (f : Cell L → ℝ) (u v : Cell L) :
    (∑ x, (f (x+u)-f (x + -u)) * (f (x+v)-f (x + -v))) =
      2 * (corr f (u-v) - corr f (u+v)) := by
  have eq (x : Cell L) :
      (f (x+u)-f (x + -u)) * (f (x+v)-f (x + -v)) =
      f (x+v)*f (x+u) + f (x + -u)*f (x + -v) -
        f (x + -v)*f (x+u) - f (x + -u)*f (x+v) := by ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,corr_shift_pair,neg_sub_neg,
    sub_neg_eq_add,add_comm v u]
  ring

theorem diagonal_difference (f : Cell L → ℝ) :
    4 * (corr f (1,1) - corr f (1,-1)) ≤ defects f := by
  let u : Cell L := (1,0)
  let v : Cell L := (0,1)
  let A := fun x => f (x+u)-f (x + -u)
  let B := fun x => f (x+v)-f (x + -v)
  have hh : 0 ≤ ∑ x, (A x ^2 + B x ^2 + 2*(A x*B x)) := by
    apply Finset.sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (A x + B x)]
  have he : u+u = ((2,0) : Cell L) := by ext <;> simp [u,one_add_one_eq_two]
  have hv : v+v = ((0,2) : Cell L) := by ext <;> simp [v,one_add_one_eq_two]
  have hd : u-v = ((1,-1) : Cell L) := by ext <;> simp [u,v]
  have hp : u+v = ((1,1) : Cell L) := by ext <;> simp [u,v]
  simp only [A,B,sum_add_distrib,← Finset.mul_sum,opposite_diff,cross_opposite,
    he,hv,hd,hp] at hh
  unfold defects
  linarith only [hh,diffSq_nonneg f (2,-2)]

theorem blockLoss_upper (hf : IsBinary f) (m : ℕ) :
    blockLoss f m ≤ 4 * (volume L * density f + NN f) + defects f / 2 -
      8 * m * (volume L * density f) + volume L * (m:ℝ)^2 := by
  have hv : ((Fintype.card (Cell L) : ℕ):ℝ) = volume L := rfl
  simp only [blockLoss, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,blockSquares hf,block_sum,Finset.sum_const,card_univ,
    nsmul_eq_mul,hv]
  linarith only [diagonal_difference f]

end Stripe
