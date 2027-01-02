import Stripe.HubbardFourGap
import Stripe.KTrig

/-!
# Sharp trade-off between first and second harmonics

The inequality 9(nn+2) + 2 defect ≥ 0 is sharp at K. It turns the value
of a supporting polynomial at K into a sufficient finite-U criterion,
without fixing how much of its defect penalty must be reserved for the
integer block argument.
-/
noncomputable section
namespace Stripe
open Real
variable {V : Site → ℝ} {a b k r : ℝ}

private theorem corner_polynomial {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : c ≤ 1) (h2 : d ≤ 1) :
    0 ≤ 15*c^2 + 2*d^2 - 9*c*d - 4*c^2*d^2 - 4*c^4 := by
  rcases le_total c (7/20) with he|he
  · have hu : 0 ≤ 1/2 - 4*c^2 := by nlinarith
    have hv : 0 ≤ 1 - 4*c^2 := by linarith only [hu]
    linarith only [mul_nonneg hu (sq_nonneg d),mul_nonneg hv (sq_nonneg c),
      sq_nonneg (d-3*c),sq_nonneg c]
  · have hu : 2-4*c^2 ≤ 151/100 := by nlinarith
    have hv : 0 ≤ 9*c - (2 - 4*c^2) * (1+d) := by
      have ht := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+d by linarith only [hd])
      linarith only [ht,he,h2]
    have hx := mul_nonneg (sub_nonneg.mpr h2) hv
    have hy := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (2*c-1)))
      (show 0 ≤ c+2 by linarith only [hc])
    linarith only [hx,hy]

private theorem sharp_mid (u v : ℝ) :
    0 ≤ 9 * (nn (u+v) (u-v) + 2) + 2 * defect (u+v) (u-v) := by
  have ht : defect (u+v) (u-v) =
      4 * (3*(cos v)^2 + (cos u)^2 - 2*(cos v)^2*(cos u)^2 - 2*(cos v)^4) := by
    rw [defect,show 2*(u+v) = 2*u+2*v by ring,
      show 2*(u-v) = 2*u-2*v by ring,show u+v-(u-v) = 2*v by ring,
      cos_add,cos_sub,cos_two_mul (2*v),cos_two_mul u,cos_two_mul v]
    ring
  have hp := corner_polynomial (abs_nonneg (cos v)) (abs_nonneg (cos u))
    (abs_cos_le_one _) (abs_cos_le_one _)
  rw [sq_abs,sq_abs,show |cos v| ^ 4 = cos v ^ 4 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at hp
  have hh := neg_abs_le (cos v * cos u)
  rw [abs_mul] at hh
  rw [ht,K.nn_mid]
  linarith only [hh,hp]

theorem nn_defect_sharp (x y : ℝ) : 0 ≤ 9 * (nn x y + 2) + 2 * defect x y := by
  have h := sharp_mid ((x+y)/2) ((x-y)/2)
  rwa [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at h

theorem corner_defect : defect Kx Ky = 9/2 := by
  have h : cos Kx = -(1/2) := by
    rw [show Kx = 2 * π - Ky by unfold Kx Ky;ring,cos_two_pi_sub,K.cos_third]
  rw [defect,show Kx - Ky = Ky by unfold Kx Ky;ring,cos_two_mul Kx,cos_two_mul Ky,
    h,K.cos_third]
  norm_num

/-- Value of the M-point supporting trigonometric polynomial at K. -/
def cornerFloor (V : Site → ℝ) (a b : ℝ) : ℝ := symbol V π 0 - a + 9*b/2

theorem cornerFloor_le (hc : Supports V a b) : cornerFloor V a b ≤ symbol V Kx Ky := by
  have h := hc Kx Ky
  rw [K.corner_nn,corner_defect] at h
  unfold cornerFloor
  linarith only [h]

theorem support_coefficients (hc : Supports V a b) (hK : KSupports V k) :
    k + 9*b/2 ≤ a := by
  have h := hK π 0
  simp [nn] at h
  have hh := cornerFloor_le hc
  unfold cornerFloor at hh
  linarith only [h,hh]

def tradedSlope (a b r : ℝ) : ℝ := a - 9 * (b-r) / 2

theorem Supports.trade (hc : Supports V a b) (hr : r ≤ b) :
    Supports V (tradedSlope a b r) r := by
  intro x y
  have hh := mul_nonneg (sub_nonneg.mpr hr) (nn_defect_sharp x y)
  unfold tradedSlope
  linarith only [hh,hc x y]

theorem tradedSlope_delta (hc : Supports V a b) (hK : KSupports V k)
    (hk : 0 < k) (hr : 0 ≤ r) : r < tradedSlope a b r := by
  unfold tradedSlope
  linarith only [support_coefficients hc hK,hk,hr]

theorem traded_cost (hc : Supports V a b) (hK : KSupports V k) (hk : 0 < k)
    (hr : 0 ≤ r) :
    hubbardFourCost V (tradedSlope a b r) r = cornerFloor V a b - 7*r/2 := by
  rw [hubbardFourCost,gapDelta,min_eq_right (tradedSlope_delta hc hK hk hr).le]
  unfold tradedSlope cornerFloor
  ring

def hubbardReserve (V : Site → ℝ) (a b : ℝ) : ℝ := min b (cornerFloor V a b / 7)

theorem hubbardReserve_pos (hb : 0 < b) (he : 0 < cornerFloor V a b) :
    0 < hubbardReserve V a b := lt_min hb (by positivity)

theorem hubbardReserve_bound (hc : Supports V a b) (hK : KSupports V k) (hk : 0 < k)
    (hb : 0 < b) (he : 0 < cornerFloor V a b) :
    cornerFloor V a b / 2 ≤
      hubbardFourCost V (tradedSlope a b (hubbardReserve V a b)) (hubbardReserve V a b) := by
  rw [traded_cost hc hK hk (hubbardReserve_pos hb he).le]
  have h : hubbardReserve V a b ≤ cornerFloor V a b / 7 := min_le_right _ _
  linarith only [h]

end Stripe
