import Stripe.SmearDecay

/-!
# Explicit transverse series for every reciprocal coefficient

For D equal to any squared K distance, the t integral is a positive
resolvent sum over the sine modes between the two grounded planes.
The leading and subleading lattice coefficients require no quadrature.
-/
noncomputable section
namespace Stripe.Smear
open Real MeasureTheory Filter Set Poisson

def transverseRate (d D : ℝ) (n : ℤ) := D + π^2*(n:ℝ)^2/(4*d^2)

def transverse (d ξ D : ℝ) (n : ℤ) :=
  (2*π/(√3*d)) * (sin (π*n*ξ)^2 / transverseRate d D n)

private def profile (d ξ D : ℝ) (n : ℤ) (t : ℝ) :=
  (2*π/(√3*d)*sin (π*n*ξ)^2) * ((t^2)⁻¹ * exp (-transverseRate d D n / t))

variable {d ξ D t : ℝ}

theorem reciprocal_integral (hD : 0 < D) :
    (∫ t in Ioi (0:ℝ), (t^2)⁻¹ * exp (-D/t)) = 1/D := by
  have hi := integral_comp_rpow_Ioi (fun x => exp (-D*x))
    (show (-1:ℝ) ≠ 0 by norm_num)
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hD),mul_zero,exp_zero,neg_div_neg_eq] at hi
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [abs_neg,abs_one,one_mul,Real.rpow_neg_one,smul_eq_mul,
    show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg ht'.le,
    Real.rpow_natCast,div_eq_mul_inv]

private theorem profile_integral (hd : 0 < d) (hD : 0 < D) (ξ : ℝ) (n : ℤ) :
    (∫ t in Ioi (0:ℝ), profile d ξ D n t) = transverse d ξ D n := by
  have hp : 0 < transverseRate d D n := by unfold transverseRate; positivity
  unfold profile
  rw [integral_const_mul,reciprocal_integral hp,transverse]
  ring

private theorem profile_measurable (d ξ D : ℝ) (n : ℤ) : Measurable (profile d ξ D n) := by
  unfold profile
  fun_prop

private theorem profile_nonneg (hd : 0 < d) (ξ D : ℝ) (n : ℤ) (t : ℝ) :
    0 ≤ profile d ξ D n t := by unfold profile; positivity

private theorem profile_sum (hd : 0 < d) (ht : 0 < t) (ξ D : ℝ) :
    HasSum (fun n => profile d ξ D n t) (kernel d ξ D t) := by
  let c := 1/(d*t) * pref t * exp (-D/t)
  have he (n : ℤ) : profile d ξ D n t = c * offsetMode d ξ t n := by
    have hx : -transverseRate d D n / t = -D/t + -(π^2*(n:ℝ)^2/(4*d^2*t)) := by
      unfold transverseRate
      field_simp
      ring
    unfold c
    rw [profile,offsetMode,hx,exp_add,pref_eq ht]
    field_simp
    ring
  have hk : kernel d ξ D t = c * ∑' n, offsetMode d ξ t n := by
    unfold kernel c offsetWeight
    ring
  simp_rw [he,hk]
  exact (offsetMode_summable hd ht ξ).hasSum.mul_left _

theorem transverse_series (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (z : Site) :
    HasSum (transverse d ξ (K.distK z)) (coefficient d ξ (K.distK z)) := by
  have hD := rateK_pos.trans_le (distance_ge z)
  have hi : IntegrableOn (kernel d ξ (K.distK z)) (Ioi 0) := by
    by_contra hn
    exact (coefficient_pos hd h0 h1 z).ne' (integral_undef hn)
  have he : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)),
      HasSum (fun n => profile d ξ (K.distK z) n t) (kernel d ξ (K.distK z) t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => profile_sum hd ht ξ _
  have hb (n : ℤ) : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)),
      ‖profile d ξ (K.distK z) n t‖ ≤ profile d ξ (K.distK z) n t :=
    Eventually.of_forall fun t => (Real.norm_of_nonneg (profile_nonneg hd ξ _ n t)).le
  have hs := hasSum_integral_of_dominated_convergence (profile d ξ (K.distK z))
    (fun n => (profile_measurable d ξ _ n).aestronglyMeasurable) hb
    (he.mono fun _ hs => hs.summable) (hi.integrable.congr (he.mono fun _ hs => hs.tsum_eq.symm)) he
  simp_rw [profile_integral hd hD] at hs
  exact hs

theorem leading_series (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    leading d ξ =
      (6*π/(√3*d)) * ∑' n : ℤ, sin (π*n*ξ)^2 / (rateK + π^2*(n:ℝ)^2/(4*d^2)) := by
  have he := (transverse_series hd h0 h1 (0,0)).tsum_eq
  rw [nearest_rate (by decide : ((0,0):Site) ∈ nearest)] at he
  rw [leading,←he]
  simp only [transverse,transverseRate,tsum_mul_left]
  ring

end Stripe.Smear
