import Stripe.KGasDefs

/-!
# Two checks on triangle loss

The energy expression uses an exact incidence identity. The cusp uses
integrality of occupations before taking any spatial average.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

theorem kUp_sum (f : Cell L → ℝ) :
    (∑ x, triUp f (1,0) (0,1) x) = 3*(volume L*density f) := triangleN_sum f

theorem kDown_sum (f : Cell L → ℝ) :
    (∑ x, triDown f (1,0) (0,1) x) = 3*(volume L*density f) := by
  simp only [triDown,add_assoc _ ((1,0) : Cell L) (0,1),sum_add_distrib]
  rw [sum_shift f ((1,0)+(0,1)),sum_shift f (1,0),sum_shift f (0,1),total_population]
  ring

theorem kUp_sq (hf : IsBinary f) :
    (∑ x, (triUp f (1,0) (0,1) x)^2) = 3*(volume L*density f) + 2 * NN f := by
  have hp (x : Cell L) : (triUp f (1,0) (0,1) x)^2 =
      triUp f (1,0) (0,1) x + 2 * triangleBonds f x := by
    unfold triUp triangleBonds
    linear_combination hf.sq x + hf.sq (x+(1,0)) + hf.sq (x+(0,1))
  simp only [hp,sum_add_distrib,kUp_sum,← Finset.mul_sum,NN_triangle]

theorem kDown_sq (hf : IsBinary f) :
    (∑ x, (triDown f (1,0) (0,1) x)^2) = 3*(volume L*density f) + 2 * NN f := by
  let e : Cell L := (1,0)
  let g : Cell L := (0,1)
  have hd : e-g = ((1,-1) : Cell L) := by ext <;> simp [e,g]
  have hp (x : Cell L) : triDown f e g x ^2 =
      triDown f e g x + 2 * (f (x+e)*f (x+(e+g)) +
        f (x+g)*f (x+(e+g)) + f (x+g)*f (x+e)) := by
    unfold triDown
    rw [add_assoc x e g]
    linear_combination hf.sq (x+e) + hf.sq (x+g) + hf.sq (x+(e+g))
  change (∑ x, (triDown f e g x)^2) = _
  simp only [hp,sum_add_distrib,← Finset.mul_sum,corr_shift_pair,
    add_sub_cancel_left,add_sub_cancel_right,hd]
  simp only [e,g,kDown_sum,NN]
  ring

theorem kLoss_sum (hf : IsBinary f) (m : ℕ) :
    kLoss f m = 4*NN f + (6-12*(m:ℝ))*(volume L*density f) +
      2*(m:ℝ)^2*volume L := by
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  simp only [kLoss,triLoss,sub_sq,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,kUp_sq hf,kDown_sq hf,kUp_sum,kDown_sum,
    sum_const,card_univ,nsmul_eq_mul,hv]
  ring

theorem three_binary_loss {a b c : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (m : ℕ) : |(a+b+c) - (m:ℝ)| ≤ ((a+b+c) - (m:ℝ))^2 := by
  have hint : ∃ t : ℤ, a+b+c = (t:ℝ) := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨3,by norm_num⟩
  obtain ⟨t,he⟩ := hint
  have h : |t-(m:ℤ)| ≤ (t-(m:ℤ))^2 := by
    have hneg := Int.le_self_sq (-(t-(m:ℤ)))
    rw [neg_sq] at hneg
    exact abs_le.mpr ⟨neg_le.mp hneg,Int.le_self_sq _⟩
  rw [he]
  exact_mod_cast h

theorem triangle_rounding (m : ℕ) (g : Cell L → ℝ)
    (h : ∀ x, |g x - (m:ℝ)| ≤ (g x - (m:ℝ))^2)
    (he : (∑ x, g x) = 3*(volume L*density f)) :
    3 * volume L * |density f - kDensity m| ≤ ∑ x, (g x - (m:ℝ))^2 := by
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  have hh := (Finset.abs_sum_le_sum_abs (fun x => g x - (m:ℝ)) univ).trans
    (Finset.sum_le_sum (fun x _ => h x))
  rw [sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul,hv] at hh
  rw [show 3*(volume L*density f)-volume L*(m:ℝ) =
      3 * volume L * (density f-kDensity m) by unfold kDensity; ring,
    abs_mul,abs_of_pos (mul_pos (by norm_num) (volume_pos L))] at hh
  exact hh

theorem kLoss_lower (hf : IsBinary f) (m : ℕ) :
    6 * volume L * |density f-kDensity m| ≤ kLoss f m := by
  have h1 := triangle_rounding (f := f) m (triUp f (1,0) (0,1))
    (fun x => three_binary_loss (hf _) (hf _) (hf _) _) (kUp_sum f)
  have h2 := triangle_rounding (f := f) m (triDown f (1,0) (0,1))
    (fun x => three_binary_loss (hf _) (hf _) (hf _) _) (kDown_sum f)
  simp only [kLoss,triLoss,sum_add_distrib]
  linarith only [h1,h2]

end Stripe
