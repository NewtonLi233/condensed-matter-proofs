import Stripe.ScalarPoly
import Mathlib.Tactic.Linarith

/-!
# Exact polynomial certificate on a triangle

Put x = h², z = v² − h² and w = 1 − (16 x + 9 z)/10.
All three numbers are nonnegative in the vertical sector. The cleared
residual below is C₇(x,z) + w C₃₋₆(x,z) + w² C₁₋₂(x,z), with
nonnegative rational coefficients in the three polynomials.
-/
noncomputable section
namespace Stripe.Vertical
open Small

def core (x : ℝ) :=
  1 + 99/100 * ((11/4:ℝ)^2*x/2 + (11/4:ℝ)^4*x^2/24)

def arg (x y : ℝ) := (x/3+y)*5/3

def target (x y : ℝ) :=
  1 + 4*cUp y*(cUp y - (1-x/2)) + (x/3+y)/100

theorem cert (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 16*x+9*z ≤ 10) :
    target x (x+z) * posD (arg x (x+z)) ≤ negN (arg x (x+z)) * Vertical.core x := by
  let w := 1-(16*x+9*z)/10
  have hw : 0 ≤ w := by unfold w; linarith only [hd]
  let A : ℝ :=
      (11789954011/607500000)*z^7 +
      (756079864661/3888000000)*x^1*z^6 +
      (1437465052395133/1866240000000)*x^2*z^5 +
      (635426973095359/419904000000)*x^3*z^4 +
      (313233002848337/209952000000)*x^4*z^3 +
      (55917351388181/87480000000)*x^5*z^2 +
      (32504443649/328050000)*x^6*z^1 +
      (52163761087/1025156250)*x^7
  let B : ℝ :=
      (1086017/6750)*z^3 +
      (108520861/216000)*x^1*z^2 +
      (11984484401/20736000)*x^2*z^1 +
      (23374999649/46656000)*x^3 +
      (1795451/67500)*z^4 +
      (809960603/6480000)*x^1*z^3 +
      (77587693/518400)*x^2*z^2 +
      (12945800729/466560000)*x^3*z^1 +
      (4734594863/174960000)*x^4 +
      (47383427/2025000)*z^5 +
      (3289152721/21600000)*x^1*z^4 +
      (1988503179983/6220800000)*x^2*z^3 +
      (1544597220829/6998400000)*x^3*z^2 +
      (50792144407/3499200000)*x^4*z^1 +
      (5712987343/291600000)*x^5 +
      (437388343/20250000)*z^6 +
      (115317438091/648000000)*x^1*z^5 +
      (2241289623881/4147200000)*x^2*z^4 +
      (10112446445431/13996800000)*x^3*z^3 +
      (875667137753/2332800000)*x^4*z^2 +
      (129206411963/2916000000)*x^5*z^1 +
      (17413962029/546750000)*x^6
  let C : ℝ :=
      (194/5)*z^1 +
      (43427/240)*x^1 +
      (3221/25)*z^2 +
      (28723/160)*x^1*z^1 +
      (78617399/230400)*x^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  apply sub_nonneg.mp
  refine le_trans (by positivity : 0 ≤ A + w*B + w^2*C) (le_of_eq ?_)
  unfold A B C w target arg negN posD cUp Vertical.core
  ring

end Stripe.Vertical
