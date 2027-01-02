import Stripe.GateDouble

/-!
# Gaussian density for a sheet at an arbitrary height between two grounded gates

The distance between the gates is d and the sheet has height ξ d, with
0 < ξ < 1. The transverse spectrum is nonnegative term by term. Its
zero mode is identically zero, providing the infrared gain.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter Topology

def offsetMode (d ξ t : ℝ) (n : ℤ) : ℝ :=
  sin (π*n*ξ)^2 * exp (-(π^2*(n:ℝ)^2/(4*d^2*t)))

def offsetWeight (d ξ t : ℝ) : ℝ := 1/(d*t) * ∑' n : ℤ, offsetMode d ξ t n

def offsetGate (d ξ : ℝ) (w : Site) : ℝ :=
  if w = 0 then 0 else ∫ t : ℝ in Ioi 0, offsetWeight d ξ t * gauss t w

def offsetConstant (d : ℝ) : ℝ := 32*d^3/π^4 * ∑' n : ℤ, |(n:ℝ)|^(-(4:ℝ))

theorem offsetMode_nonneg (d ξ t : ℝ) (n : ℤ) : 0 ≤ offsetMode d ξ t n :=
  mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem offsetMode_le {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) (n : ℤ) :
    offsetMode d ξ t n ≤ (32*d^4*t^2/π^4) * |(n:ℝ)|^(-(4:ℝ)) := by
  by_cases h : n = 0
  · subst n
    simp [offsetMode,Real.zero_rpow]
  have hn : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  let u := π^2*(n:ℝ)^2/(4*d^2*t)
  have hu : 0 < u := by unfold u; positivity
  have hle : u^2/2 ≤ exp u := by
    linarith [Real.quadratic_le_exp_of_nonneg hu.le]
  have hs : sin (π*n*ξ)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (π*n*ξ),sq_nonneg (cos (π*n*ξ))]
  calc
    _ ≤ exp (-u) := mul_le_of_le_one_left (exp_pos _).le hs
    _ = (exp u)⁻¹ := Real.exp_neg _
    _ ≤ (u^2/2)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hle
    _ = _ := by
      rw [Real.rpow_neg (abs_nonneg _),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [show |(n:ℝ)|^4 = (n:ℝ)^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]]
      unfold u
      field_simp
      ring

theorem offsetMode_summable {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) :
    Summable (offsetMode d ξ t) :=
  Summable.of_nonneg_of_le (offsetMode_nonneg d ξ t) (offsetMode_le hd ht ξ)
    ((Real.summable_abs_int_rpow (show (1:ℝ)<4 by norm_num)).mul_left _)

theorem offsetWeight_pos {d ξ t : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (ht : 0 < t) :
    0 < offsetWeight d ξ t := by
  refine mul_pos (by positivity : 0 < 1/(d*t)) ((offsetMode_summable hd ht ξ).tsum_pos
    (offsetMode_nonneg d ξ t) 1 ?_)
  rw [offsetMode,Int.cast_one,mul_one]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π*ξ)
    (mul_lt_of_lt_one_right Real.pi_pos h1)
  exact mul_pos (pow_pos hs _) (exp_pos _)

theorem offsetWeight_le {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ξ : ℝ) :
    offsetWeight d ξ t ≤ offsetConstant d * powerWeight 2 t := by
  have hle := (offsetMode_summable hd ht ξ).tsum_le_tsum (offsetMode_le hd ht ξ)
    ((Real.summable_abs_int_rpow (show (1:ℝ)<4 by norm_num)).mul_left _)
  rw [tsum_mul_left] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1/(d*t))).trans_eq ?_
  have hΓ : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
  rw [offsetConstant,powerWeight,hΓ,show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one]
  field_simp
  ring

theorem offsetWeight_measurable {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    AEStronglyMeasurable (offsetWeight d ξ) (MeasureTheory.volume.restrict (Ioi 0)) := by
  have hm : Measurable (fun t : ℝ => 1/(d*t)) :=
    measurable_const.div (measurable_const.mul measurable_id)
  have hf (n : ℤ) : Measurable (fun t : ℝ => offsetMode d ξ t n) :=
    measurable_const.mul (measurable_const.div (measurable_const.mul measurable_id)).neg.exp
  have hg : AEStronglyMeasurable (fun t => ∑' n : ℤ, offsetMode d ξ t n)
      (MeasureTheory.volume.restrict (Ioi 0)) := by
    apply aestronglyMeasurable_of_tendsto_ae
      (f := fun (s : Finset ℤ) t => ∑ n ∈ s, offsetMode d ξ t n)
      atTop (fun s => (Finset.measurable_sum s (fun n _ => hf n)).aestronglyMeasurable)
    exact ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => (offsetMode_summable hd ht ξ).hasSum
  exact hm.aestronglyMeasurable.mul hg

theorem offsetWeight_midpoint (d t : ℝ) : offsetWeight d (1/2) t = doubleWeight d t := by
  classical
  let σ := fun n : ℤ => 1-2*n
  have hs : Function.Injective σ := by
    intro a b h
    change 1-2*a=1-2*b at h
    omega
  have hc : Function.support (offsetMode d (1/2) t) ⊆ Set.range σ := by
    intro n hn
    by_contra ha
    have he : n = 2*(n/2) := by
      by_contra h
      apply ha
      exact ⟨-(n/2),by unfold σ;omega⟩
    have hz : sin (π*(n:ℝ)*(1/2)) = 0 := by
      rw [show π*(n:ℝ)*(1/2) = (((n/2:ℤ):ℝ)*π) by
            have hv : (n:ℝ) = 2*((n/2:ℤ):ℝ) := by exact_mod_cast he
            rw [hv];ring, Real.sin_int_mul_pi]
    exact hn (by rw [offsetMode,hz];norm_num)
  rw [offsetWeight,doubleWeight,← hs.tsum_eq hc]
  congr 1
  apply tsum_congr
  intro n
  change offsetMode d (1/2) t (σ n) = gateMode d t n
  have hsin : sin (π*(σ n:ℝ)*(1/2))^2 = 1 := by
    rw [show π*(σ n:ℝ)*(1/2) = π/2 - (n:ℝ)*π by unfold σ; push_cast;ring,
      Real.sin_pi_div_two_sub,←sq_abs,Real.abs_cos_int_mul_pi,one_pow]
  rw [offsetMode,hsin,one_mul,gateMode]
  unfold σ
  push_cast
  congr 1
  ring

theorem offsetGate_midpoint (d : ℝ) : offsetGate d (1/2) = doubleGate d := by
  funext w
  simp only [offsetGate,doubleGate,offsetWeight_midpoint]

end Stripe

