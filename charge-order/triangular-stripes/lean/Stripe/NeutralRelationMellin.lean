import Stripe.NeutralRelationTheta
import Stripe.KNeutralBound

/-!
# A dilation identity for the neutral Mellin symbols

All integrals are of nonzero modes, including in the nonsummable range.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set
namespace NeutralRelation

def wave (s x y t : ℝ) := powerWeight s t * (theta t x y - 1)

def delta (s b x y t : ℝ) :=
  b ^ (1-s) * (b * wave s x y (b*t)) - wave s x y t

theorem delta_eq {s b x y t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    delta s b x y t = powerWeight s t * (b*(theta (b*t) x y - 1) - (theta t x y - 1)) := by
  have hscale : b ^ (1-s) * powerWeight s (b*t) = powerWeight s t := by
    unfold powerWeight
    rw [Real.mul_rpow hb.le ht.le,←mul_div_assoc,←mul_assoc,←Real.rpow_add hb,
      show 1-s+(s-1)=0 by ring, Real.rpow_zero,one_mul]
  unfold delta wave
  rw [←mul_assoc, mul_comm (b ^ (1-s)) b, mul_assoc, ←mul_assoc (b ^ (1-s)),hscale]
  ring

theorem delta_integral {s b x y : ℝ} (hs : 0 < s) (hb : 0 < b) (h : Neutral.away x y) :
    (∫ t : ℝ in Ioi 0, delta s b x y t) = (b^(1-s)-1)*neutralSymbol s x y := by
  have hw : IntegrableOn (wave s x y) (Ioi 0) := Neutral.integrable_mode hs h
  have hh : IntegrableOn (fun t => wave s x y (b*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ 0 hb, mul_zero]
    exact hw
  unfold delta
  rw [integral_sub (Integrable.const_mul (Integrable.const_mul hh b) _) hw,integral_const_mul,
    integral_const_mul,integral_comp_mul_left_Ioi _ 0 hb,mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hb.ne']
  change _ * neutralSymbol s x y - neutralSymbol s x y = _
  ring

theorem delta_relation {s t : ℝ} (ht : 0 < t) :
    3*delta s 3 π 0 t = 2*delta s 4 Kx Ky t := by
  rw [delta_eq (by norm_num : (0:ℝ)<3) ht,delta_eq (by norm_num : (0:ℝ)<4) ht,
    mul_left_comm,mul_left_comm (2:ℝ),heat_relation ht]

end NeutralRelation
open NeutralRelation

theorem neutral_MK_relation {s : ℝ} (hs : 0 < s) :
    3*((3:ℝ)^(1-s)-1)*neutralSymbol s π 0 = 2*((4:ℝ)^(1-s)-1)*kNeutralM s := by
  have heq : (∫ t : ℝ in Ioi 0, 3*delta s 3 π 0 t) =
      ∫ t : ℝ in Ioi 0, 2*delta s 4 Kx Ky t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => delta_relation ht
  rw [integral_const_mul,integral_const_mul,
      delta_integral hs (by norm_num : (0:ℝ)<3) Neutral.away_M,
      delta_integral hs (by norm_num : (0:ℝ)<4) KNeutral.corner_away,←mul_assoc,←mul_assoc] at heq
  exact heq

theorem kNeutralM_neg {s : ℝ} (hs : 0 < s) : kNeutralM s < 0 := by
  have hc := kNeutralCurvature_nonneg hs
  unfold kNeutralCurvature at hc
  linarith only [hc,kNeutralMargin_pos hs]

end Stripe
