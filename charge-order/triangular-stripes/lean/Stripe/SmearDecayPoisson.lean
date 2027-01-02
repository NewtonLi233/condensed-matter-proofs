import Stripe.SmearDecayCoefficient

/-!
# Resolvent series on a periodic line

Apply the one-dimensional Poisson formula to exp(-a |x|). Splitting
the Fourier integral at the origin gives a Lorentzian. On the direct
side two geometric series give a closed expression throughout [0,1].
-/
noncomputable section
namespace Stripe.Smear.Line
open Real MeasureTheory Filter Set Asymptotics
open scoped FourierTransform Topology

def pulse (a x : ℝ) : ℂ := (exp (-a * |x|) : ℂ)

def resolvent (a w : ℝ) := 2*a / (a^2 + (2*π*w)^2)

theorem transform {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (pulse a) w = (resolvent a w : ℂ) := by
  let b := 2*π*w
  let l : ℂ := (a:ℂ) - (b:ℂ)*Complex.I
  let r : ℂ := -(a:ℂ) - (b:ℂ)*Complex.I
  have hl : 0 < l.re := by simpa [l] using ha
  have hr : r.re < 0 := by simpa [r] using ha
  let f := fun x : ℝ => Complex.exp ((↑(-2*π*x*w):ℂ)*Complex.I) • pulse a x
  have hfl : EqOn f (fun x : ℝ => Complex.exp (l*x)) (Iic 0) := by
    intro x hx
    dsimp only [f,pulse,l,b]
    rw [smul_eq_mul,Complex.ofReal_exp,←Complex.exp_add,abs_of_nonpos hx]
    congr 1
    push_cast
    ring
  have hfr : EqOn f (fun x : ℝ => Complex.exp (r*x)) (Ioi 0) := by
    intro x hx
    dsimp only [f,pulse,r,b]
    rw [smul_eq_mul,Complex.ofReal_exp,←Complex.exp_add,abs_of_pos hx]
    congr 1
    push_cast
    ring
  have il := (integrableOn_exp_mul_complex_Iic hl 0).congr_fun hfl.symm measurableSet_Iic
  have ir := (integrableOn_exp_mul_complex_Ioi hr 0).congr_fun hfr.symm measurableSet_Ioi
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,
    ← intervalIntegral.integral_Iic_add_Ioi il ir,setIntegral_congr_fun measurableSet_Iic hfl,
    setIntegral_congr_fun measurableSet_Ioi hfr,integral_exp_mul_complex_Iic hl,
    integral_exp_mul_complex_Ioi hr,Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero]
  have hln : l ≠ 0 := fun e => by simp [e] at hl
  have hrn : r ≠ 0 := fun e => by simp [e] at hr
  have hmul : l*r = -((a:ℂ)^2+(b:ℂ)^2) := by
    unfold l r
    linear_combination (b:ℂ)^2 * Complex.I_sq
  change 1/l + -1/r = ((2*a / (a^2+b^2):ℝ):ℂ)
  push_cast
  rw [div_add_div _ _ hln hrn,hmul,show 1*r + l * -1 = -((2:ℂ)*a) by unfold l r;ring,
    neg_div_neg_eq]

theorem resolvent_pos {a : ℝ} (ha : 0 < a) (w : ℝ) : 0 < resolvent a w := by
  unfold resolvent
  positivity

theorem resolvent_sum {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => resolvent a n) := by
  let f := fun n : ℤ => if n = 0 then resolvent a 0 else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := {0}) fun n hn =>
    if_neg (show n ≠ 0 from fun he => hn (by simp [he]))
  have hg := (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)).mul_left (2*a/(2*π)^2)
  refine Summable.of_nonneg_of_le (fun n : ℤ => (resolvent_pos ha n).le) ?_ (hf.add hg)
  intro n
  by_cases hn : n = 0
  · simp [f,hn,zero_rpow]
  · have hn' : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp only [f,if_neg hn,zero_add,Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs]
    rw [resolvent]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))).trans_eq ?_
    rw [mul_pow]
    ring

theorem pulse_decay {a : ℝ} (ha : 0 < a) :
    pulse a =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  have ht : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, ←comap_abs_atTop]
    exact tendsto_comap
  apply Asymptotics.IsBigO.of_norm_left
  have he := ((isLittleO_exp_neg_mul_rpow_atTop ha (-2)).isBigO.comp_tendsto ht)
  simpa only [pulse,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Function.comp_def] using he

theorem pulse_poisson {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' n : ℤ, exp (-a * |x+n|)) =
      ∑' n : ℤ, resolvent a n * cos (2*π*(n:ℝ)*x) := by
  have hc : Continuous (pulse a) := by unfold pulse; fun_prop
  have hi : Summable (fun n : ℤ => 𝓕 (pulse a) n) := by
    simp_rw [transform ha]
    exact Complex.summable_ofReal.mpr (resolvent_sum ha)
  have he := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay_of_summable hc
    (show (1:ℝ)<2 by norm_num) (pulse_decay ha) hi x
  have hq (n : ℤ) :
      fourier n (x : UnitAddCircle) = Complex.exp ((↑(2*π*(n:ℝ)*x):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  simp_rw [transform ha,hq] at he
  have hs : Summable (fun n : ℤ => (resolvent a n:ℂ) *
      Complex.exp ((↑(2*π*(n:ℝ)*x):ℂ)*Complex.I)) := by
    refine Summable.of_norm_bounded _ (resolvent_sum ha) ?_
    intro n
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,mul_one,
      Real.norm_of_nonneg (resolvent_pos ha _).le]
  unfold pulse at he
  rw [←Complex.ofReal_tsum] at he
  have hr := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.re_tsum hs] at hr
  simpa only [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re] using hr

end Stripe.Smear.Line
