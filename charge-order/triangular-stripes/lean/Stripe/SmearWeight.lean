import Stripe.SmearGaussian
import Stripe.OffsetPoisson
import Stripe.DirectMeasurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Ultraviolet and infrared estimates for a projected gate

In the image sum, match translates at positive indices with the
unshifted positive indices. At nonpositive indices shift the matching by
one. All noncentral terms are dominated, giving a Coulomb upper bound.
The two bounds below apply even at zero lattice separation.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

theorem offsetWeight_measurable_all (d ξ : ℝ) : Measurable (offsetWeight d ξ) := by
  have hf (n : ℤ) : Measurable (fun t : ℝ => offsetMode d ξ t n) :=
    measurable_const.mul (measurable_const.div (measurable_const.mul measurable_id)).neg.exp
  exact (measurable_const.div (measurable_const.mul measurable_id)).mul
    (Direct.real_tsum_measurable (f := fun n t => offsetMode d ξ t n) hf)

theorem offsetWeight_coulomb {d ξ t : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (ht : 0 < t) : offsetWeight d ξ t ≤ powerWeight (1/2) t := by
  let f := fun n : ℤ => if n = 0 then 0 else offsetPulse d 0 t n
  let g := fun n : ℤ => if 0 < n then n else n-1
  have hg : Function.Injective g := by
    intro m n h
    unfold g at h
    split_ifs at h <;> omega
  have hn (n : ℤ) : g n ≠ 0 := by unfold g; split <;> omega
  have hs : Function.support f ⊆ Set.range g := by
    intro n h
    have hne : n ≠ 0 := by
      intro h'
      exact h (by simp [f,h'])
    rcases lt_or_ge 0 n with hp|hp
    · exact ⟨n, if_pos hp⟩
    · exact ⟨n+1,by unfold g;split <;> omega⟩
  have he : (∑' n, offsetPulse d 0 t n) = 1 + ∑' n, offsetPulse d 0 t (g n) := by
    rw [(Offset.pulse_summable hd ht 0).tsum_eq_add_tsum_ite 0, ← hg.tsum_eq hs]
    simp only [f,if_neg (hn _)]
    simp [offsetPulse]
  have hle : (∑' n, offsetPulse d 0 t (g n)) ≤ ∑' n, offsetPulse d ξ t n := by
    refine ((Offset.pulse_summable hd ht 0).comp_injective hg).tsum_le_tsum ?_
      (Offset.pulse_summable hd ht ξ)
    intro n
    change offsetPulse d 0 t (g n) ≤ _
    rw [offsetPulse,offsetPulse,exp_le_exp,sub_zero]
    apply mul_le_mul_of_nonpos_left _ (by exact neg_nonpos.mpr (by positivity))
    unfold g
    split
    · rename_i hn'
      have he' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    · rename_i hn'
      have he' : (n:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hn'
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ 1-ξ by linarith) (show 0 ≤ 1+ξ-2*n by linarith)]
  rw [offsetWeight_poisson hd ht,(Offset.pulse_summable hd ht 0).tsum_sub
    (Offset.pulse_summable hd ht ξ),he]
  exact mul_le_of_le_one_right (powerWeight_pos (by norm_num) ht).le (by linarith)

namespace Smear

def weight (d ξ h t : ℝ) := offsetWeight d ξ t / (1+h*t)

def integrand (d ξ h : ℝ) (w : Site) (t : ℝ) :=
  weight d ξ h t * gauss (width h t) w

def rate (w : Site) : ℝ := ((Q w:ℝ)+1)/2

def low (d h : ℝ) (w : Site) (t : ℝ) :=
  (offsetConstant d * exp (1/(2*h))) * (powerWeight 2 t * exp (-t * rate w))

def tail (h : ℝ) : ℝ → ℝ := (Ioi (1/h)).indicator
  (fun t : ℝ => (1/(h*Real.Gamma (1/2))) * t ^ (-(3:ℝ)/2))

def high (h : ℝ) (w : Site) (t : ℝ) := tail h t * gauss (1/(2*h)) w

theorem rate_pos (w : Site) : 0 < rate w :=
  div_pos (add_pos_of_nonneg_of_pos (lattice_Q_nonneg w) one_pos) (by norm_num)

theorem weight_measurable (d ξ h : ℝ) : Measurable (weight d ξ h) :=
  (offsetWeight_measurable_all d ξ).div (measurable_const.add (measurable_const.mul measurable_id))

theorem integrand_measurable (d ξ h : ℝ) (w : Site) : Measurable (integrand d ξ h w) :=
  (weight_measurable d ξ h).mul ((width_measurable h).neg.mul measurable_const).exp

variable {d ξ h t : ℝ}

theorem weight_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t) :
    0 < weight d ξ h t := div_pos (offsetWeight_pos hd h0 h1 ht) (by positivity)

theorem integrand_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t)
    (w : Site) : 0 < integrand d ξ h w t :=
  mul_pos (weight_pos hd h0 h1 hh ht) (exp_pos _)

theorem low_nonneg (hd : 0 < d) (ht : 0 < t) (h : ℝ) (w : Site) :
    0 ≤ low d h w t := by
  have hc : 0 ≤ offsetConstant d := by
    unfold offsetConstant
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_nonneg (mul_nonneg hc (exp_pos _).le)
    (mul_pos (powerWeight_pos (by norm_num) ht) (exp_pos _)).le

theorem tail_nonneg (hh : 0 < h) (ht : 0 < t) : 0 ≤ tail h t := by
  unfold tail
  rw [indicator]
  split
  · have hΓ : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  · exact le_rfl

theorem below (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t)
    (hs : t ≤ 1/h) (w : Site) : integrand d ξ h w t ≤ low d h w t := by
  have hw : weight d ξ h t ≤ offsetConstant d * powerWeight 2 t :=
    (div_le_self (offsetWeight_pos hd h0 h1 ht).le
      (le_add_of_nonneg_right (mul_pos hh ht).le)).trans (offsetWeight_le hd ht ξ)
  have hw' : t/2 ≤ width h t := by
    have hh' := (le_div_iff₀ hh).mp hs
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
  have he : gauss (width h t) w ≤ exp (1/(2*h)) * exp (-t * rate w) := by
    rw [gauss,←exp_add,exp_le_exp,rate]
    rw [show 1/(2*h) = (1/h)/2 by ring]
    nlinarith only [hs,mul_le_mul_of_nonneg_right hw' (lattice_Q_nonneg w)]
  refine (mul_le_mul hw he (exp_pos _).le ((weight_pos hd h0 h1 hh ht).le.trans hw)).trans_eq ?_
  unfold low
  ring

theorem above (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t)
    (hs : 1/h < t) (w : Site) : integrand d ξ h w t ≤ high h w t := by
  have hw : weight d ξ h t ≤ tail h t := by
    rw [weight,tail,indicator_of_mem (show t ∈ Ioi (1/h) from hs)]
    refine (div_le_div_of_nonneg_right (offsetWeight_coulomb hd h0 h1 ht)
      (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (powerWeight_pos (by norm_num) ht).le (mul_pos hh ht)
      (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
    rw [powerWeight,show -(3:ℝ)/2 = (1/2-1) + (-1) by ring,Real.rpow_add ht,Real.rpow_neg_one]
    ring
  have hw' : 1/(2*h) ≤ width h t := by
    rw [width,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(div_lt_iff₀ hh).mp hs]
  have he : gauss (width h t) w ≤ gauss (1/(2*h)) w := by
    rw [gauss,gauss,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hw') (lattice_Q_nonneg w)
  exact mul_le_mul hw he (exp_pos _).le (tail_nonneg hh ht)

theorem dominated (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (ht : 0 < t)
    (w : Site) : integrand d ξ h w t ≤ low d h w t + high h w t := by
  rcases le_or_gt t (1/h) with hs|hs
  · exact (below hd h0 h1 hh ht hs w).trans (le_add_of_nonneg_right
      (mul_nonneg (tail_nonneg hh ht) (exp_pos _).le))
  · exact (above hd h0 h1 hh ht hs w).trans (le_add_of_nonneg_left (low_nonneg hd ht h w))

end Smear
end Stripe
