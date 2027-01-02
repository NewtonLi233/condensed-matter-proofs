import Stripe.Offset
import Stripe.KMixture
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Effective constants for offset gates

All distances are measured in units of the triangular period. No charge
or dielectric constant enters the dimensionless interaction. The complete
transverse spectrum at one Gaussian width controls both ordered sectors.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set
variable {d ξ : ℝ}

def gateScale (d ξ : ℝ) : ℝ := (11/10)/2 * offsetWeight d ξ (11/10)
def gateA (d ξ : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), offsetWeight d ξ t * gaussianSlope t
def gateB (d ξ : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), offsetWeight d ξ t * gaussianMargin t
def gateK (d ξ : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), offsetWeight d ξ t * cornerMargin t

theorem offsetWidths (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    Widths (offsetGate d ξ) (MeasureTheory.volume.restrict (Ioi 0)) (offsetWeight d ξ) := by
  refine ⟨offsetGate_summable hd h0 h1,offsetGate_pos hd h0 h1 (by decide),?_,?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => ⟨ht,(offsetWeight_pos hd h0 h1 ht).le⟩)
  · exact fun w hw => ⟨offsetGate_integrable hd h0 h1 w hw,by rw [offsetGate,if_neg hw]⟩

theorem gateScale_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    0 < gateScale d ξ :=
  mul_pos (by norm_num) (offsetWeight_pos hd h0 h1 (by norm_num))

theorem offsetWeight_mono (hd : 0 < d) (ξ : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * offsetWeight d ξ s ≤ t * offsetWeight d ξ t := by
  have ht := hs.trans_le hst
  have h (n : ℤ) : offsetMode d ξ s n ≤ offsetMode d ξ t n := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hst (by positivity))
  have hu := (offsetMode_summable hd hs ξ).tsum_le_tsum h (offsetMode_summable hd ht ξ)
  unfold offsetWeight
  rw [← mul_assoc,← mul_assoc,show s*(1/(d*s))=1/d by field_simp;ring,
    show t*(1/(d*t))=1/d by field_simp;ring]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem gate_weight_lower (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    {t : ℝ} (ht : 11/10 ≤ t) :
    gateScale d ξ * exp (1-t/2) ≤ offsetWeight d ξ t := by
  have hp : 0 < t := by linarith
  have hm : 2 * gateScale d ξ ≤ t * offsetWeight d ξ t := by
    unfold gateScale
    linarith only [offsetWeight_mono hd ξ (by norm_num) ht]
  have he : t * exp (1-t/2) ≤ 2 := by
    rw [show 1-t/2 = -(t/2-1) by ring, exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [add_one_le_exp (t/2-1)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm,mul_le_mul_of_nonneg_left he (gateScale_pos hd h0 h1).le]

theorem gateScale_modes (hd : 0 < d) (ξ : ℝ) :
    (sin (π*ξ)^2 * exp (-(5*π^2/(22*d^2))) +
     sin (2*π*ξ)^2 * exp (-(10*π^2/(11*d^2)))) / d ≤ gateScale d ξ := by
  have h := (offsetMode_summable hd (by norm_num : (0:ℝ)<11/10) ξ).sum_le_tsum
    ({1,-1,2,-2} : Finset ℤ) (fun i _ => offsetMode_nonneg _ _ _ _)
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_pair (by decide)] at h
  have eq (n : ℤ) : offsetMode d ξ (11/10) (-n) = offsetMode d ξ (11/10) n := by
    simp only [offsetMode,Int.cast_neg,mul_neg,neg_mul,sin_neg,neg_sq]
  rw [eq,eq] at h
  have h1 : offsetMode d ξ (11/10) 1 = sin (π*ξ)^2 * exp (-(5*π^2/(22*d^2))) := by
    rw [offsetMode,Int.cast_one,mul_one]
    congr 2
    ring
  have h2 : offsetMode d ξ (11/10) 2 = sin (2*π*ξ)^2 * exp (-(10*π^2/(11*d^2))) := by
    rw [offsetMode,Int.cast_ofNat,mul_comm π 2]
    congr 2
    ring
  rw [h1,h2] at h
  unfold gateScale offsetWeight
  rw [← mul_assoc,show (11/10:ℝ)/2 * (1/(d*(11/10))) = 1/2/d by ring,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [h]

namespace GateEstimate

theorem direct_a {t : ℝ} (ht : 11/10 < t) : exp (-t)^3/8 ≤ gaussianSlope t := by
  rw [gaussianSlope,if_neg (not_le.mpr ht)]
  have hu := Chamber.exp_cutoff ht.le
  have hp := exp_pos (-t)
  have hq : exp (-t)^2 ≤ 1/9 := by nlinarith
  linarith only [hp,Direct.slope_lower hp.le hu,
    mul_le_mul_of_nonneg_left hq hp.le]

theorem direct_b {t : ℝ} (ht : 11/10 < t) : exp (-t)^3/8 ≤ gaussianMargin t :=
  (if_neg (not_le.mpr ht) : gaussianMargin t = _).symm.le

theorem integral_lower {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ f t) (hg : IntegrableOn g (Ioi (11/10)))
    (h : ∀ t : ℝ, 11/10 < t → g t ≤ f t) :
    (∫ t in Ioi (11/10:ℝ), g t) ≤ ∫ t in Ioi (0:ℝ), f t := by
  have hi : Ioi (11/10:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  exact (setIntegral_mono_on hg (hf.mono_set hi) measurableSet_Ioi h).trans
    (setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Ioi hp)
      (Filter.Eventually.of_forall (fun _ hx => hi hx)))

end GateEstimate
end Stripe
