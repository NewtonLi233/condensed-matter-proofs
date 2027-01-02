import Stripe.NeutralMinima
import Stripe.Gap

/-!
# Fixed-charge gaps with a compensating background

The background changes with the filling, so the quadratic coefficient
need not be positive. The exact lower envelope still has a cusp, giving
a positive one-particle addition/removal gap in the large-cell limit.
All constants below are independent of L.
-/
noncomputable section
namespace Stripe
open Real

variable {L : ℕ} [NeZero L] {s : ℝ} {f : Cell L → ℝ}

def neutralDelta (s : ℝ) : ℝ := min (neutralSlope s) (4*neutralConstant s)

def neutralCurvature (s : ℝ) : ℝ := -neutralSymbol s π 0 / 2 - 4*neutralSlope s

def neutralMu (s : ℝ) (m : ℕ) : ℝ :=
  2*neutralCurvature s * refDensity m + neutralSymbol s π 0 / 2 +
    (neutralSlope s - neutralDelta s) * (1 + 3*((m:ℝ)-1)) + 2*neutralDelta s*m

theorem neutralDelta_pos (hs : 0 < s) : 0 < neutralDelta s :=
  lt_min (neutralSlope_pos hs) (mul_pos (by norm_num) (neutralConstant_pos hs))

private theorem neutral_identity (s : ℝ) (m : ℕ) (ν : ℝ) :
    neutralFloor s (refDensity m) + neutralMu s m * (ν - refDensity m) +
      neutralCurvature s * (ν-refDensity m)^2 =
    neutralSymbol s π 0 / 2 * ν + neutralCurvature s * ν^2 +
      (neutralSlope s - neutralDelta s)*(ν+nnSupport m ν) +
      neutralDelta s/4*(8*m*ν-(m:ℝ)^2) := by
  unfold neutralFloor neutralCurvature neutralMu nnSupport refDensity
  unfold neutralCurvature
  ring

private theorem neutral_volume_bound (hs : 0 < s) (hf : IsBinary f) :
    volume L * (neutralSymbol s π 0 / 2 * density f + neutralCurvature s * density f^2) +
      neutralSlope s * (volume L*density f + NN f) + neutralConstant s * defects f ≤
      volume L * neutralEnergy s f := by
  have hv := volume_pos L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (neutral_bound hs hf) hv.le)
  apply le_of_eq
  unfold neutralFloor neutralCurvature
  field_simp
  ring

theorem neutral_block_bound (hs : 0 < s) (hf : IsBinary f) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    volume L * (neutralFloor s (refDensity m) + neutralMu s m * (density f - refDensity m) +
      neutralCurvature s * (density f-refDensity m)^2) +
      neutralDelta s/4 * blockLoss f m + neutralConstant s/2 * defects f ≤
      volume L * neutralEnergy s f := by
  have hδ := neutralDelta_pos hs
  have ha : 0 ≤ neutralSlope s - neutralDelta s := sub_nonneg.mpr (min_le_left _ _)
  have hb : 0 ≤ 4*neutralConstant s - neutralDelta s := sub_nonneg.mpr (min_le_right _ _)
  have hp := mul_le_mul_of_nonneg_left (NN_ge_support hf h1 h3) ha
  have hl := mul_le_mul_of_nonneg_left (blockLoss_upper hf m) hδ.le
  have he := mul_nonneg hb (defects_nonneg f)
  rw [neutral_identity]
  refine le_trans ?_ (neutral_volume_bound hs hf)
  linarith only [hp,hl,he]

/-- A lower bound valid at every binary density and against each of the three
reference fillings. The absolute-value term supplies the cusp. -/
theorem neutral_cusp (hs : 0 < s) (hf : IsBinary f) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    neutralFloor s (refDensity m) + neutralMu s m * (density f - refDensity m) +
      neutralCurvature s * (density f-refDensity m)^2 +
      neutralDelta s * |density f-refDensity m| +
      neutralConstant s/2 * defects f / volume L ≤ neutralEnergy s f := by
  have hv := volume_pos L
  have hl := mul_le_mul_of_nonneg_left (blockLoss_lower hf m) (neutralDelta_pos hs).le
  refine le_of_mul_le_mul_left (le_trans ?_ (neutral_block_bound hs hf h1 h3)) hv
  rw [mul_add, mul_div_cancel₀ _ hv.ne']
  unfold refDensity
  linarith only [hl]

theorem neutral_cusp_plain (hs : 0 < s) (hf : IsBinary f) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    neutralFloor s (refDensity m) + neutralMu s m * (density f - refDensity m) +
      neutralCurvature s * (density f-refDensity m)^2 +
      neutralDelta s * |density f-refDensity m| ≤ neutralEnergy s f :=
  le_trans (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (div_nonneg (neutralConstant_pos hs).le (by norm_num)) (defects_nonneg f))
    (volume_pos L).le)) (neutral_cusp hs hf h1 h3)

def neutralRadius (s : ℝ) : ℝ :=
  neutralDelta s / (2*(|neutralCurvature s|+1))

theorem neutralRadius_pos (hs : 0 < s) : 0 < neutralRadius s :=
  div_pos (neutralDelta_pos hs) (by positivity)

private theorem neutral_quadratic (s x : ℝ) (hx : |x| ≤ neutralRadius s) :
    -(neutralDelta s/2) * |x| ≤ neutralCurvature s * x^2 := by
  rw [neutralRadius, le_div_iff₀ (by positivity : 0 < 2*(|neutralCurvature s|+1))] at hx
  have h1 := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (neutralCurvature s)) (sq_nonneg x)
  have he : |x| * (2*(|neutralCurvature s|+1))*|x| =
      2*(|neutralCurvature s|+1)*x^2 := by
    rw [mul_comm _ (2*(_+1)),mul_assoc,←sq,sq_abs]
  rw [he] at h1
  linarith only [h1,h2,sq_nonneg x]

theorem neutral_local_cusp (hs : 0 < s) (hf : IsBinary f) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hx : |density f - refDensity m| ≤ neutralRadius s) :
    neutralFloor s (refDensity m) + neutralMu s m * (density f - refDensity m) +
      neutralDelta s/2 * |density f-refDensity m| +
      neutralConstant s/2 * defects f / volume L ≤ neutralEnergy s f := by
  linarith only [neutral_quadratic s _ hx, neutral_cusp hs hf h1 h3]

/-- Canonical particle-hole gap. Both perturbed occupations may be completely
arbitrary. They need not minimize their respective charge sectors. -/
theorem neutral_charge_gap (hs : 0 < s) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3)
    {p n : Cell L → ℝ} (hp : IsBinary p) (hn : IsBinary n)
    (hpd : density p = refDensity m + 1 / volume L)
    (hnd : density n = refDensity m - 1 / volume L) :
    2*neutralDelta s + 2*neutralCurvature s / volume L ≤
      volume L * (neutralEnergy s p + neutralEnergy s n -
        2*neutralFloor s (refDensity m)) := by
  have hv := volume_pos L
  have he : 0 < 1 / volume L := by positivity
  have hplus := neutral_cusp_plain hs hp h1 h3
  have hminus := neutral_cusp_plain hs hn h1 h3
  rw [hpd,add_sub_cancel_left,abs_of_pos he] at hplus
  rw [hnd,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos he,neg_sq] at hminus
  have hgap : 2*neutralDelta s * (1/volume L) +
      2*neutralCurvature s * (1/volume L)^2 ≤
      neutralEnergy s p + neutralEnergy s n - 2*neutralFloor s (refDensity m) := by
    linarith only [hplus,hminus]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap hv.le)
  apply le_of_eq
  field_simp
  ring

end Stripe

