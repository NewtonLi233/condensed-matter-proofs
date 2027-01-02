import Stripe.ScalarPoly

/-!
# Univariate endpoint certificates

All coefficients use the nonnegative basis x^i (L-x)^(n-i).
The horizontal Padé estimate is applied twice, at 2x/9.
-/
noncomputable section
namespace Stripe.VerticalMid
open Small

def factor (x : ℝ) :=
  let y := (11/4:ℝ)^2*x
  99/100*(1 + y/2 + y^2/24 + y^3/720 + y^4/40320 + y^5/3628800) + 1/100

theorem horizontal_poly (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 10) :
    0 ≤ negN (2*x/9)^2 * factor x - posD (2*x/9)^2 * (1+131/20*qUp x) := by
  have hw : 0 ≤ 10-x := sub_nonneg.mpr hu
  have he : negN (2*x/9)^2 * factor x - posD (2*x/9)^2 * (1+131/20*qUp x) =
      (691/20000000000)*x^1*(10-x)^10 +
      (2020889/128000000000)*x^2*(10-x)^9 +
      (79246493777/497664000000000)*x^3*(10-x)^8 +
      (52291487014463/74317824000000000)*x^4*(10-x)^7 +
      (513037570452166253/288947699712000000000)*x^5*(10-x)^6 +
      (284830238692560119/103195607040000000000)*x^6*(10-x)^5 +
      (21319525630740835937/7801587892224000000000)*x^7*(10-x)^4 +
      (10116466076934086659/5851190919168000000000)*x^8*(10-x)^3 +
      (47495112467012366297/70214291030016000000000)*x^9*(10-x)^2 +
      (1738679947738446709/11702381838336000000000)*x^10*(10-x)^1 +
      (43912062060222508091/3159643096350720000000000)*x^11 := by
    simp only [factor,qUp,cUp,negN,posD]
    ring
  rw [he]
  positivity

theorem constant_poly (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 5/8) :
    0 ≤ negN (4*x/3) - posD (4*x/3) * (1+4*cUp x*(cUp x-1)+x/100) := by
  have hw : 0 ≤ 5/8-x := sub_nonneg.mpr hu
  have he : negN (4*x/3) - posD (4*x/3) * (1+4*cUp x*(cUp x-1)+x/100) =
      (103284736/78125)*x^1*(5/8-x)^6 +
      (635437056/78125)*x^2*(5/8-x)^5 +
      (8692252672/421875)*x^3*(5/8-x)^4 +
      (11596904192/421875)*x^4*(5/8-x)^3 +
      (25754961856/1265625)*x^5*(5/8-x)^2 +
      (50070964256/6328125)*x^6*(5/8-x)^1 +
      (23910484588/18984375)*x^7 := by
    simp only [factor,qUp,cUp,negN,posD]
    ring
  rw [he]
  positivity

theorem linear_poly (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 5/8) :
    0 ≤ negN (4*x/3) * (131/20) - posD (4*x/3) * (4*cUp x+1/60) := by
  have hw : 0 ≤ 5/8-x := sub_nonneg.mpr hu
  have he : negN (4*x/3) * (131/20) - posD (4*x/3) * (4*cUp x+1/60) =
      (9961472/3125)*(5/8-x)^5 +
      (4489216/375)*x^1*(5/8-x)^4 +
      (94517248/5625)*x^2*(5/8-x)^3 +
      (106002944/10125)*x^3*(5/8-x)^2 +
      (125457152/50625)*x^4*(5/8-x)^1 +
      (7046752/253125)*x^5 := by
    simp only [factor,qUp,cUp,negN,posD]
    ring
  rw [he]
  positivity

end Stripe.VerticalMid
