import Stripe.SmearPositive

/-!
# Reciprocal-space expansion of the on-site margin at K

In the planar transform the factor 1/(1+h t) cancels the factor
introduced by replacing t with t/(1+h t). Each reciprocal summand
therefore acquires exactly exp(-h D), where D is its squared distance
in the Poisson exponent. All coefficients are strictly positive.
-/
noncomputable section
namespace Stripe.Smear
open Real MeasureTheory Set Filter Poisson

def lambda (d ξ h : ℝ) := symbol (smearedGate d ξ h) Kx Ky

def kernel (d ξ D t : ℝ) := offsetWeight d ξ t * pref t * exp (-D/t)

def coefficient (d ξ D : ℝ) := ∫ t in Ioi (0:ℝ), kernel d ξ D t

def summand (d ξ h : ℝ) (z : Site) (t : ℝ) :=
  exp (-(K.distK z)*h) * kernel d ξ (K.distK z) t

def modeValue (d ξ h : ℝ) (z : Site) := exp (-(K.distK z)*h) * coefficient d ξ (K.distK z)

def heatValue (d ξ h t : ℝ) := weight d ξ h t * theta (width h t) Kx Ky

variable {d ξ h t : ℝ}

theorem pref_eq (ht : 0 < t) : pref t = 2*π/(√3*t) := by
  have he (s : ℝ) (hs : 0 < s) : scale s = 2*√π/√s := by
    rw [scale,←Real.sqrt_eq_rpow,Real.sqrt_div hs.le,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    field_simp
  rw [pref,he _ (by positivity),he _ ht,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
    div_mul_div_comm,show 2*√π*(2*√π) = 4*π by nlinarith only [Real.sq_sqrt pi_pos.le],
    mul_assoc (√3),←pow_two,Real.sq_sqrt ht.le]
  field_simp
  ring

theorem pref_width (hh : 0 < h) (ht : 0 < t) (d ξ : ℝ) :
    weight d ξ h t * pref (width h t) = offsetWeight d ξ t * pref t := by
  rw [pref_eq (width_pos hh ht),pref_eq ht,weight,width]
  field_simp
  ring

theorem summand_eq (hh : 0 < h) (ht : 0 < t) (d ξ : ℝ) (z : Site) :
    summand d ξ h z t =
      weight d ξ h t * pref (width h t) * K.term (width h t) 0 0 z := by
  have he : -(K.distK z)/width h t = -(K.distK z)*h + -(K.distK z)/t := by
    rw [width]
    field_simp
    ring
  rw [pref_width hh ht,K.term,he,exp_add]
  simp only [K.linearK,K.dd,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero,exp_zero,mul_one,summand,kernel]
  ring

theorem summand_sum (hh : 0 < h) (ht : 0 < t) (d ξ : ℝ) :
    HasSum (fun z => summand d ξ h z t) (heatValue d ξ h t) := by
  simp_rw [summand_eq hh ht]
  rw [heatValue,K.full_K (width_pos hh ht),←mul_assoc]
  exact (K.term_sum (width_pos hh ht) 0 0).hasSum.mul_left _

theorem summand_measurable (d ξ h : ℝ) (z : Site) : Measurable (summand d ξ h z) :=
  measurable_const.mul (((offsetWeight_measurable_all d ξ).mul pref_measurable).mul
    (measurable_const.div measurable_id).exp)

theorem summand_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (ht : 0 < t)
    (h : ℝ) (z : Site) : 0 < summand d ξ h z t :=
  mul_pos (exp_pos _) (mul_pos (mul_pos (offsetWeight_pos hd h0 h1 ht) (pref_pos ht)) (exp_pos _))

theorem heat_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    IntegrableOn (heatValue d ξ h) (Ioi 0) := by
  by_contra hn
  have he := smearedGate_K_pos hd h0 h1 hh
  rw [smearedGate_symbol hd h0 h1 hh] at he
  exact he.ne' (integral_undef hn)

theorem summand_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (z : Site) :
    IntegrableOn (summand d ξ h z) (Ioi 0) := by
  refine (heat_integrable hd h0 h1 hh).integrable.mono'
    (summand_measurable d ξ h z).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_of_nonneg (summand_pos hd h0 h1 ht h z).le]
  have he := summand_sum hh ht d ξ
  exact (he.summable.le_tsum z fun u _ => (summand_pos hd h0 h1 ht h u).le).trans_eq he.tsum_eq

theorem summand_integral (d ξ h : ℝ) (z : Site) :
    (∫ t in Ioi (0:ℝ), summand d ξ h z t) = modeValue d ξ h z := by
  rw [modeValue,coefficient,←integral_const_mul]
  rfl

theorem modeValue_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (z : Site) :
    0 < modeValue d ξ h z := by
  have he : Function.support (summand d ξ h z) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun _ ht => (summand_pos hd h0 h1 ht h z).ne'
  rw [←summand_integral,setIntegral_pos_iff_support_of_nonneg_ae _
    (summand_integrable hd h0 h1 hh z),he,volume_Ioi]
  · exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      (summand_pos hd h0 h1 ht h z).le

theorem coefficient_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (z : Site) :
    0 < coefficient d ξ (K.distK z) :=
  pos_of_mul_pos_right (modeValue_pos hd h0 h1 zero_lt_one z) (exp_pos _).le

theorem mode_series (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    HasSum (modeValue d ξ h) (lambda d ξ h) := by
  have he : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)),
      HasSum (fun z => summand d ξ h z t) (heatValue d ξ h t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => summand_sum hh ht d ξ
  have hi := (heat_integrable hd h0 h1 hh).integrable.congr
    (he.mono (fun _ hs => hs.tsum_eq.symm))
  have hb (z : Site) : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)),
      ‖summand d ξ h z t‖ ≤ summand d ξ h z t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      (Real.norm_of_nonneg (summand_pos hd h0 h1 ht h z).le).le
  have hs := hasSum_integral_of_dominated_convergence (summand d ξ h)
    (fun z => (summand_measurable d ξ h z).aestronglyMeasurable) hb
    (he.mono fun _ hs => hs.summable) hi he
  simp_rw [summand_integral] at hs
  rw [lambda,smearedGate_symbol hd h0 h1 hh]
  exact hs

theorem lambda_eq (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    lambda d ξ h = smearedGate d ξ h 0 - threshold d ξ h :=
  threshold_shift hd h0 h1 hh (fun _ _ => rfl)

end Stripe.Smear
