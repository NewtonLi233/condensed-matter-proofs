import Stripe.NeutralBoxLimit
import Stripe.KNeutralGap
import Stripe.KBox

/-!
# Three-colour bounds on a finite open neutral system

The same short-bond argument gives a surface-corrected triangle
penalty and a global density cusp.
-/
noncomputable section
namespace Stripe
open Real Filter Topology MeasureTheory Set NeutralBox
variable {s c : ℝ} {η : Site → ℝ} {m : ℕ} {u : ℕ → Site → ℝ}

namespace NeutralBox
theorem corner_free (hs : 0 < s) (h : BinaryField η) (n : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    kNeutralM s * var n η / 2 + c*kNeutralMargin s *
      (NN (restrictBox n η)/boxVolume n - 3*(openDensity n η)^2 + 3*var n η/2) ≤
    neutralOpenEnergy s n η + (4*c*kNeutralMargin s)/((n+1:ℕ):ℝ) := by
  let A := fun t => c * cornerMargin t
  have ha : IntegrableOn (fun t => powerWeight s t * A t) (Ioi 0) := by
    simpa only [A,mul_left_comm c] using Integrable.const_mul (KNeutral.margin_integrable hs) c
  have he : neutralAverage s A = c*kNeutralMargin s := by
    unfold A neutralAverage kNeutralMargin
    simp only [mul_left_comm (powerWeight s _) c,integral_const_mul,neutralAverage]
  have hsup (t : ℝ) (ht : 0 < t) (x y : ℝ) :
      theta t Kx Ky + A t*(nn x y + 3) + 0*defect x y ≤ theta t x y := by
    rw [zero_mul,add_zero]
    refine le_trans ?_ (corner_supports ht x y)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (cornerMargin_pos ht).le hc') (K.X_nonneg _ _))
  have hu := free_bound (A := A) (B := fun _ => 0) hs KNeutral.corner_away ha
    (by simp) (fun _ ht => mul_nonneg hc (cornerMargin_pos ht).le) (fun _ _ => le_rfl)
    hsup h n
  rw [he,show neutralAverage s (fun _ => 0) = 0 by simp [neutralAverage],zero_mul,add_zero,
    slack] at hu
  have hb := mul_le_mul_of_nonneg_left (edge_one n) (mul_nonneg hc (kNeutralMargin_pos hs).le)
  unfold kNeutralM at *
  linear_combination hu + hb

theorem corner_estimate (hs : 0 < s) (h : BinaryField η) (m n : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    kNeutralFloor s m + kNeutralMu s m * (openDensity n η - kDensity m) -
      (kNeutralM s + 9*c*kNeutralMargin s)/2 * (openDensity n η - kDensity m)^2 +
      c*kNeutralMargin s*kLoss (restrictBox n η) m / (4*boxVolume n) ≤
    neutralOpenEnergy s n η + (4*c*kNeutralMargin s)/((n+1:ℕ):ℝ) := by
  refine le_trans (le_of_eq ?_) (corner_free hs h n hc hc')
  rw [kLoss_sum (h.restrict n),density_restrict]
  unfold kNeutralFloor kNeutralMu kDensity var boxVolume
  have hv := volume_pos (n+1)
  field_simp
  ring

end NeutralBox

theorem kNeutral_box_bound (hs : 0 < s) (h : BinaryField η) (m n : ℕ) :
    kNeutralFloor s m + kNeutralMu s m * (openDensity n η - kDensity m) +
      kNeutralCurvature s * (openDensity n η - kDensity m)^2 +
      kNeutralMargin s*kLoss (restrictBox n η) m / (12*boxVolume n) ≤
    neutralOpenEnergy s n η + (4*kNeutralMargin s/3)/((n+1:ℕ):ℝ) := by
  have hu := corner_estimate hs h m n (by norm_num : (0:ℝ)≤1/3) (by norm_num)
  unfold kNeutralCurvature
  rw [div_mul_eq_div_div]
  rw [div_mul_eq_div_div] at hu
  linear_combination hu

theorem kNeutral_box_cusp (hs : 0 < s) (h : BinaryField η) (m n : ℕ) :
    kNeutralFloor s m + kNeutralMu s m * (openDensity n η - kDensity m) +
      kNeutralCurvature s * (openDensity n η - kDensity m)^2 +
      kNeutralMargin s/2 * |openDensity n η-kDensity m| ≤
    neutralOpenEnergy s n η + (4*kNeutralMargin s/3)/((n+1:ℕ):ℝ) := by
  refine le_trans ?_ (kNeutral_box_bound hs h m n)
  refine add_le_add le_rfl ?_
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<12) (boxVolume_pos n))]
  have he := kLoss_lower (h.restrict n) m
  rw [density_restrict] at he
  unfold boxVolume
  linarith only [mul_le_mul_of_nonneg_left he (kNeutralMargin_pos hs).le]

def kNeutralBoxBase (s : ℝ) (m : ℕ) (ν : ℝ) :=
    kNeutralFloor s m + kNeutralMu s m * (ν-kDensity m) -
      (kNeutralM s + 9*kNeutralMargin s)/2 * (ν-kDensity m)^2

theorem kNeutral_box_surface (hs : 0 < s) (h : BinaryField η) (m n : ℕ) :
    kNeutralBoxBase s m (openDensity n η) - (4*kNeutralMargin s)/((n+1:ℕ):ℝ) +
      kNeutralMargin s/4 * kOpenLoss n η m ≤ neutralOpenEnergy s n η := by
  have h1 := corner_estimate hs h m n (by norm_num : (0:ℝ)≤1) (le_refl _)
  rw [div_mul_eq_div_div] at h1
  have h2 := mul_le_mul_of_nonneg_left (kOpenLoss_le n η m)
    (div_nonneg (kNeutralMargin_pos hs).le (by norm_num : (0:ℝ)≤4))
  unfold kNeutralBoxBase
  linear_combination h1+h2

theorem kNeutral_box_limit (s : ℝ)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m))) :
    Tendsto (fun n => kNeutralBoxBase s m (openDensity n (u n)) -
      (4*kNeutralMargin s)/((n+1:ℕ):ℝ)) atTop (𝓝 (kNeutralFloor s m)) := by
  have hc : Continuous (kNeutralBoxBase s m) := by
    unfold kNeutralBoxBase
    fun_prop
  have hl := ((hc.tendsto (kDensity m)).comp hd).sub (neutralSurface_limit (4*kNeutralMargin s))
  rw [show kNeutralBoxBase s m (kDensity m) = kNeutralFloor s m by simp [kNeutralBoxBase],
    sub_zero] at hl
  exact hl

theorem kNeutral_box_liminf_penalty (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, kNeutralFloor s m + kNeutralMargin s/4 * kOpenLoss n (u n) m - ε ≤
      neutralOpenEnergy s n (u n) := by
  have hl := kNeutral_box_limit s hd
  filter_upwards [hl.eventually_const_lt (sub_lt_self _ hε)] with n hn
  linarith only [hn,kNeutral_box_surface hs (h n) m n]

theorem kNeutral_box_liminf (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, kNeutralFloor s m - ε ≤ neutralOpenEnergy s n (u n) := by
  filter_upwards [kNeutral_box_liminf_penalty hs h hd hε] with n hn
  linarith only [hn,mul_nonneg (kNeutralMargin_pos hs).le (kOpenLoss_nonneg n (u n) m)]

theorem kNeutral_box_loss_vanish (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m)))
    (he : Tendsto (fun n => neutralOpenEnergy s n (u n)) atTop (𝓝 (kNeutralFloor s m))) :
    Tendsto (fun n => kOpenLoss n (u n) m) atTop (𝓝 0) := by
  have ht := (he.sub (kNeutral_box_limit s hd)).div_const (kNeutralMargin s/4)
  rw [sub_self,zero_div] at ht
  refine squeeze_zero (fun n => kOpenLoss_nonneg n (u n) m) ?_ ht
  intro n
  rw [le_div_iff₀ (div_pos (kNeutralMargin_pos hs) (by norm_num : (0:ℝ)<4))]
  linarith only [kNeutral_box_surface hs (h n) m n]

end Stripe
