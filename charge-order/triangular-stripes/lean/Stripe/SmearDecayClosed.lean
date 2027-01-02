import Stripe.SmearDecayPoisson

/-!
# Closed form of the K asymptotic coefficient

The geometric sums from the two sides of the sheet yield separate
factors for the bottom and top gate distances. Substitution into the
positive K expansion eliminates the remaining sum over transverse modes.
-/
noncomputable section
namespace Stripe.Smear
open Real MeasureTheory Set Filter Topology

namespace Line

def periodized (a x : ℝ) := (exp (-a*x)+exp (-a*(1-x)))/(1-exp (-a))

theorem geometric {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑' n : ℤ, exp (-a * |x+n|)) = periodized a x := by
  let f := fun n : ℤ => exp (-a * |x+n|)
  have h0 (n : ℕ) : f n = exp (-a*x)*exp (-a)^n := by
    unfold f
    push_cast
    rw [abs_of_nonneg (by positivity),←exp_nat_mul,←exp_add]
    congr 1
    ring
  have h1 (n : ℕ) : f (-((n:ℤ)+1)) = exp (-a*(1-x))*exp (-a)^n := by
    unfold f
    push_cast
    rw [abs_of_nonpos (by linarith only [hx',Nat.cast_nonneg (α := ℝ) n]),←exp_nat_mul,←exp_add]
    congr 1
    ring
  have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hs := summable_geometric_of_lt_one (exp_pos _).le he
  have hs0 : Summable (fun n : ℕ => f n) := (hs.mul_left _).congr fun n => (h0 n).symm
  have hs1 : Summable (fun n : ℕ => f (-((n:ℤ)+1))) := (hs.mul_left _).congr fun n => (h1 n).symm
  rw [tsum_of_nat_of_neg_add_one (f:=f) hs0 hs1]
  simp_rw [h0,h1,tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le he]
  unfold periodized
  ring

theorem resolvent_cos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    HasSum (fun n : ℤ => resolvent a n * cos (2*π*(n:ℝ)*x)) (periodized a x) := by
  rw [←geometric ha hx hx',pulse_poisson ha]
  exact (weighted_summable (resolvent_sum ha) _).hasSum

theorem resolvent_zero {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => resolvent a n) (periodized a 0) := by
  simpa only [mul_zero,cos_zero,mul_one] using resolvent_cos ha (le_refl 0) zero_le_one

theorem difference (a x : ℝ) : periodized a 0 - periodized a x =
    (1-exp (-a*x))*(1-exp (-a*(1-x)))/(1-exp (-a)) := by
  rw [periodized,periodized,mul_zero,exp_zero,sub_zero,mul_one,←sub_div]
  have he : exp (-a*x)*exp (-a*(1-x)) = exp (-a) := by
    rw [←exp_add]
    congr 1
    ring
  congr 1
  linarith only [he]

end Line

open Line

def gateFactor (u v D : ℝ) :=
  (1-exp (-(4*√D)*u)) * (1-exp (-(4*√D)*v)) / (1-exp (-(4*√D)*(u+v)))

def closedCoefficient (u v D : ℝ) := 2*π/(√3*√D) * gateFactor u v D

variable {d ξ D : ℝ}

private theorem transverse_line (hd : 0 < d) (hD : 0 < D) (ξ : ℝ) (n : ℤ) :
    transverse d ξ D n = 2*π/(√3*√D) *
      (Line.resolvent (4*d*√D) n - Line.resolvent (4*d*√D) n * cos (2*π*(n:ℝ)*ξ)) := by
  have hs : 0 < √D := Real.sqrt_pos_of_pos hD
  have hc : cos (2*π*(n:ℝ)*ξ) = 1 - 2*sin (π*n*ξ)^2 := by
    rw [show 2*π*(n:ℝ)*ξ = 2*(π*(n:ℝ)*ξ) by ring,cos_two_mul]
    linarith only [sin_sq_add_cos_sq (π*n*ξ)]
  rw [transverse,transverseRate,Line.resolvent,hc,mul_pow (4*d), Real.sq_sqrt hD.le]
  field_simp
  ring

theorem transverse_closed (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hD : 0 < D) :
    HasSum (transverse d ξ D) (closedCoefficient (d*ξ) (d*(1-ξ)) D) := by
  have ha : 0 < 4*d*√D := by positivity
  have he := ((resolvent_zero ha).sub (resolvent_cos ha h0.le h1.le)).mul_left
    (2*π/(√3*√D))
  have hc : closedCoefficient (d*ξ) (d*(1-ξ)) D =
      2*π/(√3*√D) * (periodized (4*d*√D) 0 - periodized (4*d*√D) ξ) := by
    rw [closedCoefficient,gateFactor,difference,
      show -(4*√D)*(d*ξ) = -(4*d*√D)*ξ by ring,
      show -(4*√D)*(d*(1-ξ)) = -(4*d*√D)*(1-ξ) by ring,
      show -(4*√D)*(d*ξ+d*(1-ξ)) = -(4*d*√D) by ring]
  rw [hc]
  exact he.congr_fun (fun n => transverse_line hd hD ξ n)

theorem coefficient_closed (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (z : Site) :
    coefficient d ξ (K.distK z) = closedCoefficient (d*ξ) (d*(1-ξ)) (K.distK z) :=
  (transverse_series hd h0 h1 z).unique
    (transverse_closed hd h0 h1 (rateK_pos.trans_le (distance_ge z)))

def leadingClosed (u v : ℝ) :=
  3*√3 * ((1-exp (-(8*π/3)*u)) * (1-exp (-(8*π/3)*v)) / (1-exp (-(8*π/3)*(u+v))))

theorem leading_closed (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    leading d ξ = leadingClosed (d*ξ) (d*(1-ξ)) := by
  have he := coefficient_closed hd h0 h1 (0,0)
  rw [nearest_rate (by decide : ((0,0):Site) ∈ nearest)] at he
  have hr : √rateK = 2*π/3 := by
    rw [show rateK = (2*π/3)^2 by unfold rateK; ring,Real.sqrt_sq (by positivity)]
  rw [leading,he,closedCoefficient,gateFactor,hr,
    show 4*(2*π/3) = 8*π/3 by ring,←mul_assoc,leadingClosed]
  congr 1
  field_simp
  linear_combination (-6*π) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem lambda_asymptotic_closed (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    Tendsto (fun h => exp ((4*π^2/9)*h) * (smearedGate d ξ h 0 - threshold d ξ h))
      atTop (𝓝 (leadingClosed (d*ξ) (d*(1-ξ)))) := by
  rw [←leading_closed hd h0 h1]
  refine (lambda_asymptotic hd h0 h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [lambda_eq hd h0 h1 hh]
  rfl

end Stripe.Smear
