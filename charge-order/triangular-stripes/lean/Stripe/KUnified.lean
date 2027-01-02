import Stripe.KGeometry
import Stripe.Triad
import Stripe.MixMeasure

/-!
# Quantitative Fourier bound at the two three-colour ordering vectors

We sum over triples in the reciprocal regime and use the norm-three
sublattice recursion in the direct regime. These are explicit bounds
rather than an appeal to qualitative uniqueness of a heat-kernel minimum.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory
namespace K
open Poisson

theorem triad_at (t h v : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) (z : Site) :
    let w := π/3-v
    3 * (1+dd h w/100) * term t 0 0 z ≤
      term t h w z + term t h w (turn z) + term t h w (turn (turn z)) := by
  let w := π/3-v
  have hd := sector_dist hh hv hc
  have hd5 : dd h w ≤ 5 :=
    hd.2.1.trans (by nlinarith [pi_lt_d2,pi_pos])
  have he := triad t _ _ _ _ _ ht ht' hd.1 hd5 (distance_min z).1
    (turn_sum z h w) (turn_square z h w) (sector_condition z hh hv hc)
  have hem := mul_le_mul_of_nonneg_left he (exp_pos (-distK z/t)).le
  dsimp only
  simp only [term,turn_dist,show linearK z 0 0 = 0 by simp [linearK],
    show dd 0 0 = 0 by simp [dd], sub_zero,zero_div,exp_zero,mul_one]
  dsimp only [w] at hem
  linarith only [hem]

theorem triad_sum (t h v : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    (1 + dd h (π/3-v)/100) * (∑' z, term t 0 0 z) ≤
      ∑' z, term t h (π/3-v) z := by
  let w := π/3-v
  have hs := term_sum ht h w
  have h1 : Summable (fun z => term t h w (turn z)) := hs.comp_injective turn.injective
  have h2 : Summable (fun z => term t h w (turn (turn z))) :=
    h1.comp_injective turn.injective
  have h0 := (term_sum ht 0 0).mul_left (3*(1 + dd h w/100))
  have he := h0.tsum_le_tsum (triad_at t h v ht ht' hh hv hc) ((hs.add h1).add h2)
  rw [tsum_mul_left,(hs.add h1).tsum_add h2, hs.tsum_add h1,
    turn.tsum_eq (fun z => term t h w (turn z)), turn.tsum_eq (term t h w)] at he
  unfold w at he
  linarith only [he]

theorem lower_chart (t h v : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    theta t Kx Ky + theta t Kx Ky / 600 * (nn (π-h+v) (π-h-v) + 3) ≤
      theta t (π-h+v) (π-h-v) := by
  have he := mul_le_mul_of_nonneg_left (triad_sum t h v ht ht' hh hv hc) (pref_pos ht).le
  rw [←full_peaks ht, mul_left_comm,← full_K ht] at he
  linarith only [he,mul_le_mul_of_nonneg_left (nn_upper h v) (thetaK_pos ht).le]

theorem reciprocal (t : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10) :
    KSupports (gauss t) (theta t Kx Ky/600) := by
  let a := theta t Kx Ky/600
  have h : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t Kx Ky + a ≤ Chamber.score t a 0 (π-h+v) (π-h-v) := by
    intro h v hh hv hc
    unfold Chamber.score a
    linarith only [lower_chart t h v ht ht' hh hv hc]
  intro x y
  have hi := Chamber.global_lower t a 0 h x y
  change theta t Kx Ky + a * _ ≤ theta t x y
  unfold Chamber.score at hi
  linarith only [hi]

end K

def cornerMargin (t : ℝ) := if t ≤ 11/10 then theta t Kx Ky / 600 else K.rate (exp (-t))

theorem cornerMargin_pos {t : ℝ} (ht : 0 < t) : 0 < cornerMargin t := by
  unfold cornerMargin
  split
  · exact div_pos (K.thetaK_pos ht) (by norm_num)
  next h =>
    exact lt_of_lt_of_le (div_pos (exp_pos _) (by norm_num))
      (K.rate_lower (exp_pos _) (Chamber.exp_cutoff (le_of_not_ge h)))

theorem cornerMargin_measurable : Measurable cornerMargin := by
  unfold cornerMargin
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    ((Widths.theta_measurable Kx Ky).div_const _)
    (by unfold K.rate; fun_prop)

theorem corner_supports {t : ℝ} (ht : 0 < t) : KSupports (gauss t) (cornerMargin t) := by
  unfold cornerMargin
  split
  next h => exact K.reciprocal t ht h
  next h => exact K.direct t ht (Chamber.exp_cutoff (le_of_not_ge h))

theorem corner_admissible {t : ℝ} (ht : 0 < t) : KAdmissible (gauss t) :=
  ⟨gauss_summable ht,_,cornerMargin_pos ht,corner_supports ht⟩

end Stripe
