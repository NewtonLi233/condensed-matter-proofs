import Stripe.TripleDrift

/-!
# Integer recentering of the iterated triangle field

After translating by q and reflecting when necessary, the transformed
field has the target mean at the reference density. Its values can be
negative integers. Their ordered-pair polynomial is still nonnegative.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m n : ℕ} {q : ℤ} {s : ℝ}

def TripleOffset (m n : ℕ) (q : ℤ) (s : ℝ) : Prop :=
  (s = 1 ∨ s = -1) ∧ (3:ℝ)^n * refDensity m = (q:ℝ) + s * refDensity m

def recentered (f : Cell L → ℝ) (n : ℕ) (q : ℤ) (s : ℝ) (x : Cell L) : ℝ :=
  s * (triIter f n x - (q:ℝ))

def orderedAt (g : Cell L → ℝ) (x : Cell L) : ℝ := g x ^ 2 - g x

theorem tripleOffset_exists (m n : ℕ) : ∃ q : ℤ, ∃ s : ℝ, TripleOffset m n q s := by
  obtain ⟨q,h|h⟩ := triple_quarter_shift m n
  · exact ⟨q,1,Or.inl rfl,by rw [h,one_mul]⟩
  · exact ⟨q,-1,Or.inr rfl,by rw [h,neg_one_mul,sub_eq_add_neg]⟩

theorem TripleOffset.sq (h : TripleOffset m n q s) : s ^ 2 = 1 := by
  rcases h.1 with rfl|rfl <;> norm_num

theorem TripleOffset.abs (h : TripleOffset m n q s) : |s| = 1 := by
  rcases h.1 with rfl|rfl <;> norm_num

omit [NeZero L] in
theorem TripleOffset.recentered_nonneg (h : TripleOffset m n q s)
    (hf : IsOccupation f) (x : Cell L) : 0 ≤ orderedAt (recentered f n q s) x := by
  obtain ⟨a,ha⟩ := (hf.triIter n).integral x
  rw [orderedAt,recentered,ha,sub_nonneg]
  rcases h.1 with rfl|rfl
  · rw [one_mul]
    exact_mod_cast Int.le_self_sq (a - q)
  · rw [neg_one_mul]
    exact_mod_cast Int.le_self_sq (-(a - q))

theorem TripleOffset.doublons_nonneg (h : TripleOffset m n q s)
    (hf : IsOccupation f) : 0 ≤ doublons (recentered f n q s) :=
  Finset.sum_nonneg (fun x _ => h.recentered_nonneg hf x)

theorem ordered_sum (g : Cell L → ℝ) :
    (∑ x, blockCount (orderedAt g) x) = 4 * doublons g := by
  rw [block_sum,← total_population]
  rfl

omit [NeZero L] in
theorem block_ordered_range (g : Cell L → ℝ) (x : Cell L) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    |blockCount g x - (m:ℝ)| ≤ 3 + blockCount (orderedAt g) x := by
  have ha : (1:ℝ) ≤ m := by exact_mod_cast h1
  have hb : (m:ℝ) ≤ 3 := by exact_mod_cast h3
  unfold blockCount orderedAt
  apply abs_le.mpr
  constructor
  · linarith only [hb,sq_nonneg (g x),sq_nonneg (g (x+(1,0))),
      sq_nonneg (g (x+(0,1))),sq_nonneg (g (x+(1,1)))]
  · linarith only [ha,sq_nonneg (g x - 1),sq_nonneg (g (x+(1,0)) - 1),
      sq_nonneg (g (x+(0,1)) - 1),sq_nonneg (g (x+(1,1)) - 1)]

theorem TripleOffset.density (h : TripleOffset m n q s) (f : Cell L → ℝ) :
    Stripe.density (recentered f n q s) =
      refDensity m + s * 3^n * (Stripe.density f - refDensity m) := by
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [← total_population]
  simp only [recentered,← mul_sum,sum_sub_distrib,total_population,triIter_density,
    sum_const,card_univ,nsmul_eq_mul,hv]
  have hh := h.2
  rcases h.1 with rfl|rfl
  · linear_combination (volume L) * hh
  · linear_combination -(volume L) * hh

theorem TripleOffset.variance (h : TripleOffset m n q s) (f : Cell L → ℝ) :
    corr (recentered f n q s) 0 - volume L * Stripe.density (recentered f n q s)^2 =
    corr (triIter f n) 0 - volume L * Stripe.density (triIter f n)^2 := by
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  have hd : Stripe.density (recentered f n q s) =
      s * (Stripe.density (triIter f n) - (q:ℝ)) := by
    apply mul_left_cancel₀ (volume_pos L).ne'
    rw [← total_population]
    simp only [recentered,← mul_sum,sum_sub_distrib,total_population,
      sum_const,card_univ,nsmul_eq_mul,hv]
    ring
  rw [hd,mul_pow,h.sq,one_mul]
  have hsq : s ^ 2 = 1 := h.sq
  simp only [corr,add_zero,recentered,← pow_two,mul_pow,hsq,one_mul,sub_sq,sum_add_distrib,
    sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,hv]
  rw [total_population (triIter f n)]
  ring

omit [NeZero L] in
theorem TripleOffset.block (h : TripleOffset m n q s) (f : Cell L → ℝ) (x : Cell L) :
    blockCount (recentered f n q s) x - (m:ℝ) =
      s * ((3:ℝ)^n * (blockCount f x - (m:ℝ)) + triIterError f n x) := by
  have hh := h.2
  unfold refDensity at hh
  unfold triIterError blockCount recentered
  rcases h.1 with rfl|rfl
  · linear_combination 4 * hh
  · linear_combination -4 * hh

end Stripe
