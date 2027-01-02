import Stripe.HorizontalPoly
import Stripe.ScalarAnalytic
import Stripe.ScalarCos

/-! The two end-point estimates for the horizontal comparison. -/
noncomputable section
namespace Stripe.Horizontal
open Real Small

def base (h : ℝ) : ℝ := 5-4*cos h
def normP (h v : ℝ) := 1+4*cos v*(cos v-cos h)
def factor (z : ℝ) := (1-5*z/12)^2
def weight (h : ℝ) := 99/100*cosh (2*π*h/(3*(3/5))) + 1/100

theorem base_bounds (h : ℝ) : 1 ≤ base h ∧ base h ≤ 9 := by
  unfold base
  constructor <;> linarith only [neg_one_le_cos h,cos_le_one h]

theorem base_upper {h : ℝ} (hh : 0 ≤ h) (hp : h ≤ π) : base h ≤ upper h := by
  have hs := h_sq_le hh hp
  have hq := one_minus_cos_upper h hh
  unfold base upper
  unfold qUp at hq
  linarith only [hq,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ h^4),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ h^8),show 0 ≤ h^8 by positivity]

theorem core_approx {h : ℝ} (hh : 0 ≤ h) : core14 (h^2) ≤ weight h := by
  let r := 349/100*h
  have hr : 0 ≤ r := by unfold r; positivity
  have hi : r ≤ 2*π*h/(3*(3/5)) := by
    unfold r
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3*(3/5))]
    linarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le hh,hh]
  have hc : cosh r ≤ cosh (2*π*h/(3*(3/5))) := by
    apply cosh_le_cosh.mpr
    rwa [abs_of_nonneg hr,abs_of_nonneg (hr.trans hi)]
  have he := Summable.sum_le_tsum (Finset.range 8) (fun _ _ => by positivity)
    (Real.hasSum_cosh r).summable
  rw [← Real.cosh_eq_tsum] at he
  have ha : core14 (h^2) =
      1/100 + 99/100*(∑ n ∈ Finset.range 8, r ^ (2*n)/(Nat.factorial (2*n) : ℝ)) := by
    unfold core14 r
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  rw [ha,weight]
  linarith only [hc,he]

theorem axial {h : ℝ} (hh : 0 ≤ h) (hp : h ≤ π) :
    base h^2+h^2 ≤ exp (-(5*h^2/9)) * weight h := by
  have hn := positive_cubic (h^2) (sq_nonneg _) (h_sq_le hh hp)
  have hd := posD_pos (5*h^2/18) (by positivity)
  have hq : base h ≤ 1 + 4*qUp (h^2) := by
    unfold base
    linarith only [one_minus_cos_upper h hh]
  have he := pow_le_pow_left₀ (le_trans zero_le_one (base_bounds h).1) hq 2
  have hpade := pow_le_pow_left₀ hn (pade_lower _ (by positivity)) 2
  rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(5*h^2/18)) = -(5*h^2/9) by norm_num;ring] at hpade
  have hcore : 0 ≤ core14 (h^2) := by unfold core14;dsimp;positivity
  have h1 := mul_le_mul hpade (core_approx hh) hcore (by positivity)
  have h2 := core_certificate (h^2) (sq_nonneg _) (h_sq_le hh hp)
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right he (pow_pos hd 2).le]

theorem factor_lower {z : ℝ} (hz : z ≤ 2/3) :
    factor z ≤ exp (-(5*z/6)) := by
  have he := one_sub_div_pow_le_exp_neg (t := 5*z/6) (n := 2) (by norm_num;linarith)
  rw [show factor z = (1 - 5*z/6/(↑(2:ℕ):ℝ))^2 by unfold factor;norm_num;ring]
  exact he

theorem edge_bound {h : ℝ} (hh : 0 ≤ h) (hp : h ≤ π) :
    2 * Z h * upper h * excess (upper h) (Z h) ≤ room (Z h) * h^2 := by
  apply sub_nonneg.mp
  rcases le_total h 2 with h2|h2
  · exact edge_certificate1 h hh h2
  · exact edge_certificate2 h h2 (by linarith only [pi_lt_d2,hp])

end Stripe.Horizontal
