import Stripe.Triple

/-!
# Four-site block sums under iterated triangle addition

Translating a block by one primitive step changes it by two differences
at distance two. Integer site values allow an L¹ estimate by the original
quadratic defect. Iteration accumulates this error at most linearly in
the depth after normalizing by the triangle multiplicity.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

def blockDrift (f : Cell L → ℝ) (x : Cell L) : ℝ :=
  |blockCount f (x+(1,0)) - blockCount f x| + |blockCount f (x+(0,1)) - blockCount f x|

def triIterError (f : Cell L → ℝ) (n : ℕ) (x : Cell L) : ℝ :=
  blockCount (triIter f n) x - 3^n * blockCount f x

omit [NeZero L] in
theorem IsOccupation.diff_abs (hf : IsOccupation f) (x y : Cell L) :
    |f x - f y| ≤ (f x - f y)^2 := by
  obtain ⟨a,ha⟩ := hf.integral x
  obtain ⟨b,hb⟩ := hf.integral y
  have h : |a-b| ≤ (a-b)^2 := by
    have hneg := Int.le_self_sq (-(a-b))
    rw [neg_sq] at hneg
    exact abs_le.mpr ⟨neg_le.mp hneg,Int.le_self_sq _⟩
  rw [ha,hb]
  exact_mod_cast h

omit [NeZero L] in
theorem block_horizontal (f : Cell L → ℝ) (x : Cell L) :
    blockCount f (x+(1,0)) - blockCount f x =
      (f (x+(2,0)) - f x) + (f (x+(0,1)+(2,0)) - f (x+(0,1))) := by
  have he : ((1,0):Cell L)+(1,0) = (2,0) := by ext <;> simp [one_add_one_eq_two]
  have hg : ((1,0):Cell L)+(0,1) = (1,1) := by ext <;> simp
  have hh : ((1,0):Cell L)+(1,1) = (0,1)+(2,0) := by ext <;> simp [one_add_one_eq_two]
  simp only [blockCount,add_assoc,he,hg,hh]
  ring

omit [NeZero L] in
theorem block_vertical (f : Cell L → ℝ) (x : Cell L) :
    blockCount f (x+(0,1)) - blockCount f x =
      (f (x+(0,2)) - f x) + (f (x+(1,0)+(0,2)) - f (x+(1,0))) := by
  have he : ((0,1):Cell L)+(0,1) = (0,2) := by ext <;> simp [one_add_one_eq_two]
  have hg : ((0,1):Cell L)+(1,0) = (1,1) := by ext <;> simp
  have hh : ((0,1):Cell L)+(1,1) = (1,0)+(0,2) := by ext <;> simp [one_add_one_eq_two]
  simp only [blockCount,add_assoc,he,hg,hh]
  ring

theorem IsOccupation.blockDrift_sum (hf : IsOccupation f) :
    (∑ x, blockDrift f x) ≤ 2 * defects f := by
  let X := fun x : Cell L => (f (x+(2,0)) - f x)^2
  let Y := fun x : Cell L => (f (x+(0,2)) - f x)^2
  have hm (x : Cell L) : blockDrift f x ≤
      X x + X (x+(0,1)) + (Y x + Y (x+(1,0))) := by
    rw [blockDrift,block_horizontal,block_vertical]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add (hf.diff_abs _ _) (hf.diff_abs _ _)))
      ((abs_add_le _ _).trans (add_le_add (hf.diff_abs _ _) (hf.diff_abs _ _)))
  have hh := Finset.sum_le_sum (s := univ) (fun x _ => hm x)
  simp only [sum_add_distrib,sum_shift X (0,1),sum_shift Y (1,0)] at hh
  have hx : (∑ x, X x) = diffSq f (2,0) := rfl
  have hy : (∑ x, Y x) = diffSq f (0,2) := rfl
  rw [hx,hy] at hh
  unfold defects
  linarith only [hh,diffSq_nonneg f (2,-2)]

omit [NeZero L] in
theorem triangle_block (f : Cell L → ℝ) (x : Cell L) :
    blockCount (triUp f (1,0) (0,1)) x =
      blockCount f x + blockCount f (x+(1,0)) + blockCount f (x+(0,1)) := by
  unfold blockCount triUp
  rw [add_right_comm x (1,1) (1,0),add_right_comm x (1,1) (0,1),
    add_right_comm x (1,0) (0,1)]
  ring

omit [NeZero L] in
theorem triIterError_step (f : Cell L → ℝ) (n : ℕ) (x : Cell L) :
    |triIterError f (n+1) x| ≤ |triIterError f n x| + |triIterError f n (x+(1,0))| +
      |triIterError f n (x+(0,1))| + 3^n * blockDrift f x := by
  have he : triIterError f (n+1) x = triIterError f n x +
      triIterError f n (x+(1,0)) + triIterError f n (x+(0,1)) +
      3^n * ((blockCount f (x+(1,0)) - blockCount f x) +
        (blockCount f (x+(0,1)) - blockCount f x)) := by
    simp only [triIterError,triIter,triangle_block,pow_succ]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  · rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 3^n by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem IsOccupation.triIterError_sum (hf : IsOccupation f) (n : ℕ) :
    3 * (∑ x, |triIterError f n x|) ≤ 2 * n * 3^n * defects f := by
  induction n with
  | zero => simp [triIterError,Stripe.triIter]
  | succ n ih =>
    have h := Finset.sum_le_sum (s := univ) (fun x _ => triIterError_step f n x)
    simp only [sum_add_distrib,← Finset.mul_sum] at h
    rw [sum_shift (fun x => |triIterError f n x|) (1,0),
      sum_shift (fun x => |triIterError f n x|) (0,1)] at h
    have ht := mul_le_mul_of_nonneg_left hf.blockDrift_sum (show (0:ℝ) ≤ 3^n by positivity)
    rw [Nat.cast_succ,pow_succ]
    linarith only [h,ih,ht]

end Stripe
