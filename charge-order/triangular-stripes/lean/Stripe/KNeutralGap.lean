import Stripe.KNeutralBound
import Stripe.KGasModes

/-!
# A global chemical-potential plateau for the neutral corner states

For each reference density m/3, the nonnegative curvature established
by the mean constraint permits a bound uniform over all other densities.
The one-particle addition/removal bound does not require a large cell.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

variable {L : ℕ} [NeZero L] {s : ℝ} {f : Cell L → ℝ} {m : ℕ}

theorem kNeutral_exact (hf : IsBinary f) (hl : kLoss f m = 0) :
    neutralEnergy s f = kNeutralFloor s m := by
  let A := volume L * kDensity m * (1-kDensity m)
  have he : (∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f) =
      ∫ t : ℝ in Ioi 0, powerWeight s t * (theta t Kx Ky - 1) * A := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    change powerWeight s t * neutralGaussian t f =
      powerWeight s t * (theta t Kx Ky - 1) * A
    rw [neutralGaussian,kEnergy_exact (gauss_summable ht) hf hl,kLoss_density _ _ hl]
    unfold theta kEnergy A
    ring
  rw [neutralEnergy,he,integral_mul_const]
  change kNeutralM s * A / (2*volume L) = _
  unfold kNeutralFloor A
  have hv := volume_pos L
  field_simp
  ring

theorem kNeutral_rigidity (hs : 0 < s) (hf : IsBinary f) (hd : density f = kDensity m)
    (he : neutralEnergy s f ≤ kNeutralFloor s m) : kLoss f m = 0 := by
  have hl := kNeutral_at_density hs hf hd
  by_contra hn
  have hp := div_pos (mul_pos (kNeutralMargin_pos hs)
    (lt_of_le_of_ne (kLoss_nonneg f m) (Ne.symm hn))) (mul_pos (by norm_num : (0:ℝ)<4) (volume_pos L))
  linarith only [hl,he,hp]

theorem kNeutral_cusp (hs : 0 < s) (hf : IsBinary f) (m : ℕ) :
    kNeutralFloor s m + kNeutralMu s m * (density f-kDensity m) +
      kNeutralCurvature s * (density f-kDensity m)^2 +
      kNeutralMargin s/2 * |density f-kDensity m| ≤ neutralEnergy s f := by
  refine le_trans ?_ (kNeutral_bound hs hf m)
  refine add_le_add le_rfl ?_
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<12) (volume_pos L))]
  linarith only [mul_le_mul_of_nonneg_left (kLoss_lower hf m) (kNeutralMargin_pos hs).le]

theorem kNeutral_plateau (hs : 0 < s) (hf : IsBinary f) (m : ℕ) :
    kNeutralFloor s m + kNeutralMu s m * (density f-kDensity m) +
      kNeutralMargin s/2 * |density f-kDensity m| ≤ neutralEnergy s f := by
  have hq := mul_nonneg (kNeutralCurvature_nonneg hs) (sq_nonneg (density f-kDensity m))
  linarith only [hq,kNeutral_cusp hs hf m]

theorem kNeutral_strict (hs : 0 < s) (hf : IsBinary f) {μ : ℝ}
    (hμ : |μ-kNeutralMu s m| < kNeutralMargin s/2)
    (hd : density f ≠ kDensity m) :
    kNeutralFloor s m - μ*kDensity m < neutralEnergy s f - μ*density f := by
  have h := mul_lt_mul_of_pos_right hμ (abs_pos.mpr (sub_ne_zero.mpr hd))
  rw [← abs_mul] at h
  have he := (le_abs_self _).trans_lt h
  linarith only [he,kNeutral_plateau hs hf m]

theorem kNeutral_charge_gap (hs : 0 < s) (m : ℕ) {p n : Cell L → ℝ}
    (hp : IsBinary p) (hn : IsBinary n)
    (hpd : density p = kDensity m + 1/volume L)
    (hnd : density n = kDensity m - 1/volume L) :
    kNeutralMargin s + 2*kNeutralCurvature s / volume L ≤
      volume L * (neutralEnergy s p + neutralEnergy s n - 2*kNeutralFloor s m) := by
  have hv := volume_pos L
  have he : 0 < 1 / volume L := by positivity
  have hplus := kNeutral_cusp hs hp m
  have hminus := kNeutral_cusp hs hn m
  rw [hpd,add_sub_cancel_left,abs_of_pos he] at hplus
  rw [hnd,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos he,neg_sq] at hminus
  have hgap : kNeutralMargin s * (1/volume L) + 2*kNeutralCurvature s * (1/volume L)^2 ≤
      neutralEnergy s p + neutralEnergy s n - 2*kNeutralFloor s m := by
    linarith only [hplus,hminus]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap hv.le)
  apply le_of_eq
  field_simp
  ring

theorem kNeutral_charge_uniform (hs : 0 < s) (m : ℕ) {p n : Cell L → ℝ}
    (hp : IsBinary p) (hn : IsBinary n)
    (hpd : density p = kDensity m + 1/volume L)
    (hnd : density n = kDensity m - 1/volume L) :
    0 < kNeutralMargin s ∧ kNeutralMargin s ≤
      volume L * (neutralEnergy s p + neutralEnergy s n - 2*kNeutralFloor s m) := by
  have h0 := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
    (kNeutralCurvature_nonneg hs)) (volume_pos L).le
  exact ⟨kNeutralMargin_pos hs,(le_add_of_nonneg_right h0).trans
    (kNeutral_charge_gap hs m hp hn hpd hnd)⟩

end Stripe

