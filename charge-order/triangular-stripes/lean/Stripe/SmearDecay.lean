import Stripe.SmearDecayModes

/-!
# Sharp decay of the projected on-site excess above the K threshold

For fixed gate geometry the width parameter h is the sum of the two
single-charge density parameters. Writing D₀ = 4π²/9, the leading
exponential has coefficient 3A(D₀). The remainder is strictly positive
and bounded on both sides at the faster rate exp(-4 D₀ h).
-/
noncomputable section
namespace Stripe.Smear
open Real Filter Topology

variable {d ξ h h₁ h₂ : ℝ}

theorem lambda_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    0 < lambda d ξ h := smearedGate_K_pos hd h0 h1 hh

theorem lambda_decay (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (h₁p : 0 < h₁)
    (hle : h₁ ≤ h₂) :
    0 < lambda d ξ h₂ ∧ lambda d ξ h₂ ≤ exp (-rateK*(h₂-h₁)) * lambda d ξ h₁ := by
  have h₂p := lt_of_lt_of_le h₁p hle
  refine ⟨lambda_pos hd h0 h1 h₂p,?_⟩
  have hA := mode_series hd h0 h1 h₁p
  have hB := mode_series hd h0 h1 h₂p
  rw [←hA.tsum_eq,←hB.tsum_eq,←tsum_mul_left]
  exact hB.summable.tsum_le_tsum (fun z => mode_le hd h0 h1 h₁p hle (distance_ge z))
    (hA.summable.mul_left _)

theorem lambda_decay_strict (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (h₁p : 0 < h₁)
    (hlt : h₁ < h₂) :
    lambda d ξ h₂ < exp (-rateK*(h₂-h₁)) * lambda d ξ h₁ := by
  have hA := mode_series hd h0 h1 h₁p
  have hB := mode_series hd h0 h1 (lt_trans h₁p hlt)
  rw [←hA.tsum_eq,←hB.tsum_eq,←tsum_mul_left]
  refine hB.summable.tsum_lt_tsum (i := (0,1))
    (fun z => mode_le hd h0 h1 h₁p hlt.le (distance_ge z)) ?_ (hA.summable.mul_left _)
  rw [mode_shift d ξ h₁ h₂]
  apply mul_lt_mul_of_pos_right _ (modeValue_pos hd h0 h1 h₁p _)
  rw [exp_lt_exp,distance_second]
  exact mul_lt_mul_of_pos_right (by linarith only [rateK_pos]) (sub_pos.mpr hlt)

theorem lambda_lower (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    leading d ξ * exp (-rateK*h) < lambda d ξ h := by
  rw [mul_comm]
  exact sub_pos.mp (remainder_pos hd h0 h1 hh)

theorem lambda_bound (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 1 ≤ h) :
    exp (-(4*rateK)*h) * coefficient d ξ (4*rateK) ≤
      lambda d ξ h - exp (-rateK*h) * leading d ξ ∧
    lambda d ξ h - exp (-rateK*h) * leading d ξ ≤
      exp (-(4*rateK)*(h-1)) * remainder d ξ 1 :=
  ⟨remainder_lower hd h0 h1 (zero_lt_one.trans_le hh),remainder_decay hd h0 h1 zero_lt_one hh⟩

theorem scaled_error (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 1 ≤ h) :
    0 < exp (rateK*h) * lambda d ξ h - leading d ξ ∧
    exp (rateK*h) * lambda d ξ h - leading d ξ ≤
      exp (-(3*rateK)*h) * (exp (4*rateK) * remainder d ξ 1) := by
  have he : exp (rateK*h) * lambda d ξ h - leading d ξ =
      exp (rateK*h) * remainder d ξ h := by
    rw [remainder,mul_sub,←mul_assoc,←exp_add,
      show rateK*h + -rateK*h = 0 by ring,exp_zero,one_mul]
  rw [he]
  refine ⟨mul_pos (exp_pos _) (remainder_pos hd h0 h1 (zero_lt_one.trans_le hh)),?_⟩
  refine (mul_le_mul_of_nonneg_left (remainder_decay hd h0 h1 zero_lt_one hh)
    (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←exp_add,←exp_add]
  congr 2
  ring

theorem lambda_asymptotic (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) :
    Tendsto (fun h => exp (rateK*h) * lambda d ξ h) atTop (𝓝 (leading d ξ)) := by
  have hz : Tendsto (fun h => exp (-(3*rateK)*h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by linarith only [rateK_pos] : -(3*rateK) < 0))
  have hi := (hz.mul_const (exp (4*rateK) * remainder d ξ 1)).const_add (leading d ξ)
  rw [zero_mul,add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with h hh
    exact (sub_pos.mp (scaled_error hd h0 h1 hh).1).le
  · filter_upwards [eventually_ge_atTop 1] with h hh
    exact sub_le_iff_le_add'.mp (scaled_error hd h0 h1 hh).2

theorem threshold_excess_decay (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (h₁p : 0 < h₁)
    (hle : h₁ ≤ h₂) :
    0 < smearedGate d ξ h₂ 0 - threshold d ξ h₂ ∧
      smearedGate d ξ h₂ 0 - threshold d ξ h₂ ≤
        exp (-(4*π^2/9)*(h₂-h₁)) * (smearedGate d ξ h₁ 0 - threshold d ξ h₁) := by
  rw [←lambda_eq hd h0 h1 (h₁p.trans_le hle),←lambda_eq hd h0 h1 h₁p]
  exact lambda_decay hd h0 h1 h₁p hle

end Stripe.Smear
