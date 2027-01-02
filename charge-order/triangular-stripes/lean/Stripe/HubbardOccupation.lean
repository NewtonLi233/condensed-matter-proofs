import Stripe.HubbardKGap

/-!
# Integer occupation constraints

The triangle and block sums are integral even in the presence of multiple
occupancy. A vanishing on-site pair count characterizes hard-core fields.
The two-flavor cap supplies the sharp reverse inequality with equality only
for empty or doubly occupied sites.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m : ℕ}

omit [NeZero L] in
theorem IsBinary.occupation (hf : IsBinary f) : IsOccupation f := by
  intro x
  rcases hf x with hx|hx
  · exact ⟨0,by simpa using hx⟩
  · exact ⟨1,by simpa using hx⟩

omit [NeZero L] in
theorem IsBinary.twoFlavor (hf : IsBinary f) : IsTwoFlavor f :=
  ⟨hf.occupation,fun x => (hf.le_one x).trans (by norm_num)⟩

omit [NeZero L] in
theorem IsOccupation.nonneg (hf : IsOccupation f) (x : Cell L) : 0 ≤ f x := by
  obtain ⟨n,hn⟩ := hf x
  rw [hn]
  exact Nat.cast_nonneg _

omit [NeZero L] in
theorem IsOccupation.integral (hf : IsOccupation f) (x : Cell L) : ∃ n : ℤ, f x = (n : ℝ) := by
  obtain ⟨n,hn⟩ := hf x
  exact ⟨n,by simpa using hn⟩

omit [NeZero L] in
theorem IsOccupation.pair_nonneg (hf : IsOccupation f) (x : Cell L) :
    0 ≤ f x ^ 2 - f x := by
  obtain ⟨z,hz⟩ := hf.integral x
  rw [hz,sub_nonneg]
  exact_mod_cast Int.le_self_sq z

theorem IsOccupation.doublons_nonneg (hf : IsOccupation f) : 0 ≤ doublons f :=
  Finset.sum_nonneg (fun x _ => hf.pair_nonneg x)

theorem IsOccupation.doublons_zero_iff (hf : IsOccupation f) :
    doublons f = 0 ↔ IsBinary f := by
  rw [doublons,Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hf.pair_nonneg x)]
  simp only [mem_univ,forall_const,sub_eq_zero]
  refine ⟨fun h x => ?_,fun h x => h.sq x⟩
  have he : f x * (f x - 1) = 0 := by linarith only [h x]
  exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp

theorem IsBinary.doublons_zero (hf : IsBinary f) : doublons f = 0 :=
  hf.occupation.doublons_zero_iff.mpr hf

omit [NeZero L] in
theorem IsTwoFlavor.trichotomy (hf : IsTwoFlavor f) (x : Cell L) :
    f x = 0 ∨ f x = 1 ∨ f x = 2 := by
  obtain ⟨n,hn⟩ := hf.1 x
  have hc := hf.2 x
  rw [hn] at hc ⊢
  have hn' : n ≤ 2 := by exact_mod_cast hc
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  exact_mod_cast this

theorem IsTwoFlavor.doublons_le (hf : IsTwoFlavor f) : doublons f ≤ volume L * density f := by
  rw [← total_population]
  apply Finset.sum_le_sum
  intro x _
  nlinarith only [mul_nonneg (hf.1.nonneg x) (sub_nonneg.mpr (hf.2 x))]

theorem IsTwoFlavor.doublons_full_iff (hf : IsTwoFlavor f) :
    doublons f = volume L * density f ↔ ∀ x, f x = 0 ∨ f x = 2 := by
  have hx (x : Cell L) : 0 ≤ f x - (f x ^ 2 - f x) := by
    nlinarith only [mul_nonneg (hf.1.nonneg x) (sub_nonneg.mpr (hf.2 x))]
  rw [← total_population,eq_comm,← sub_eq_zero,doublons,← sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hx x)]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun x => ?_
  rcases hf.trichotomy x with h|h|h <;> rw [h] <;> norm_num

omit [NeZero L] in
theorem IsOccupation.nn_nonneg (hf : IsOccupation f) (p : Cell L) :
    0 ≤ triangleBonds f p := by
  unfold triangleBonds
  exact add_nonneg (add_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _))
    (mul_nonneg (hf.nonneg _) (hf.nonneg _))) (mul_nonneg (hf.nonneg _) (hf.nonneg _))

theorem IsOccupation.NN_nonneg (hf : IsOccupation f) : 0 ≤ NN f := by
  rw [NN_triangle]
  exact Finset.sum_nonneg (fun x _ => hf.nn_nonneg x)

theorem occupation_rounding {u : ℝ} (hu : ∃ z : ℤ, u = (z:ℝ)) (m : ℕ) :
    |u - (m:ℝ)| ≤ (u - (m:ℝ)) ^ 2 := by
  obtain ⟨t,ht⟩ := hu
  have h : |t-(m:ℤ)| ≤ (t-(m:ℤ))^2 := by
    have hneg := Int.le_self_sq (-(t-(m:ℤ)))
    rw [neg_sq] at hneg
    exact abs_le.mpr ⟨neg_le.mp hneg,Int.le_self_sq _⟩
  rw [ht]
  exact_mod_cast h

omit [NeZero L] in
theorem IsOccupation.int_triple (hf : IsOccupation f) (x y z : Cell L) :
    ∃ n : ℤ, f x + f y + f z = (n : ℝ) := by
  obtain ⟨a,ha⟩ := hf.integral x
  obtain ⟨b,hb⟩ := hf.integral y
  obtain ⟨c,hc⟩ := hf.integral z
  exact ⟨a+b+c,by simp only [ha,hb,hc,Int.cast_add]⟩

theorem IsOccupation.kLoss_lower (hf : IsOccupation f) (m : ℕ) :
    6 * volume L * |density f-kDensity m| ≤ kLoss f m := by
  have h1 := triangle_rounding (f := f) m (triUp f (1,0) (0,1))
    (fun x => occupation_rounding (hf.int_triple _ _ _) _) (kUp_sum f)
  have h2 := triangle_rounding (f := f) m (triDown f (1,0) (0,1))
    (fun x => occupation_rounding (hf.int_triple _ _ _) _) (kDown_sum f)
  simp only [kLoss,triLoss,sum_add_distrib]
  linarith only [h1,h2]

theorem IsOccupation.le_triangle (hf : IsOccupation f) (hl : kLoss f m = 0) (x : Cell L) :
    f x ≤ (m : ℝ) := by
  have h := ((kLoss_zero f m).mp hl x).1
  unfold triUp at h
  linarith only [h,hf.nonneg (x+(1,0)),hf.nonneg (x+(0,1))]

theorem IsOccupation.single_triangle (hf : IsOccupation f) (hl : kLoss f 1 = 0) :
    IsBinary f := by
  intro x
  obtain ⟨n,hn⟩ := hf x
  have hx := hf.le_triangle hl x
  rw [hn] at hx ⊢
  have hn' : n ≤ 1 := by exact_mod_cast hx
  have : n = 0 ∨ n = 1 := by omega
  exact_mod_cast this

end Stripe
