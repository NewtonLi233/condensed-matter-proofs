import Stripe.SmearDecaySeries

/-!
# Reciprocal shells at K

The exponent is D₀ times 1+3j with integral j. Exactly three points
have j=0, and the next shell starts at 4D₀. The leading coefficient
below includes all three nearest points.
-/
noncomputable section
namespace Stripe.Smear
open Real

def rateK : ℝ := 4*π^2/9

def shellIndex (z : Site) : ℤ := z.1^2 - z.1*z.2 + z.2^2 - z.1

def nearest : Finset Site := {(0,0),(1,1),(1,0)}

def leading (d ξ : ℝ) := 3 * coefficient d ξ rateK

def remainder (d ξ h : ℝ) := lambda d ξ h - exp (-rateK*h) * leading d ξ

theorem rateK_pos : 0 < rateK := by unfold rateK; positivity

theorem distance_index (z : Site) :
    K.distK z = rateK * (1+3*(shellIndex z:ℝ)) := by
  unfold K.distK K.pa K.pb rateK shellIndex
  push_cast
  ring

theorem nearest_rate {z : Site} (hz : z ∈ nearest) : K.distK z = rateK := by
  rw [distance_index]
  simp only [nearest,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> norm_num [shellIndex]

theorem next_rate {z : Site} (hz : z ∉ nearest) : 4*rateK ≤ K.distK z := by
  have hd : 3*rateK ≤ K.distK z := by
    rcases (K.distance_min z).2 with e|rfl|rfl|rfl
    · unfold rateK
      linarith only [e]
    all_goals exact False.elim (hz (by simp [nearest]))
  rw [distance_index] at hd ⊢
  have hi : 1 ≤ shellIndex z := by
    by_contra! hn
    have hx : (shellIndex z:ℝ) ≤ 0 := by exact_mod_cast (show shellIndex z ≤ 0 by omega)
    linarith only [hd,rateK_pos,mul_nonpos_of_nonneg_of_nonpos rateK_pos.le hx]
  have hr : (1:ℝ) ≤ shellIndex z := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left hr rateK_pos.le]

theorem distance_ge (z : Site) : rateK ≤ K.distK z := by
  by_cases hz : z ∈ nearest
  · exact (nearest_rate hz).ge
  · linarith only [next_rate hz,rateK_pos]

theorem distance_second : K.distK (0,1) = 4*rateK := by
  rw [distance_index]
  norm_num [shellIndex]
  ring

variable {d ξ h h₁ h₂ : ℝ}

theorem leading_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) : 0 < leading d ξ := by
  have hc := coefficient_pos hd h0 h1 (0,0)
  rw [nearest_rate (by decide : ((0,0):Site) ∈ nearest)] at hc
  exact mul_pos (by norm_num) hc

theorem nearest_sum (d ξ h : ℝ) :
    (∑ z ∈ nearest, modeValue d ξ h z) = exp (-rateK*h) * leading d ξ := by
  have hq : nearest.card = 3 := by decide
  have he (z : Site) (hz : z ∈ nearest) :
      modeValue d ξ h z = exp (-rateK*h) * coefficient d ξ rateK := by
    rw [modeValue,nearest_rate hz]
  rw [Finset.sum_congr rfl he, Finset.sum_const, hq, nsmul_eq_mul,leading]
  norm_num
  ring

theorem mode_shift (d ξ h₁ h₂ : ℝ) (z : Site) :
    modeValue d ξ h₂ z =
      exp (-(K.distK z)*(h₂-h₁)) * modeValue d ξ h₁ z := by
  rw [modeValue,modeValue,←mul_assoc,←exp_add]
  congr 2
  ring

theorem mode_le (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (h₁p : 0 < h₁)
    (hle : h₁ ≤ h₂) {z : Site} {R : ℝ} (hR : R ≤ K.distK z) :
    modeValue d ξ h₂ z ≤ exp (-R*(h₂-h₁)) * modeValue d ξ h₁ z := by
  rw [mode_shift d ξ h₁ h₂]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hR) (sub_nonneg.mpr hle)))
    (modeValue_pos hd h0 h1 h₁p z).le

theorem remainder_sum (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    HasSum (fun z : {z // z ∉ nearest} => modeValue d ξ h z.val) (remainder d ξ h) := by
  have hm := mode_series hd h0 h1 hh
  have hs : Summable (fun z : {z // z ∉ nearest} => modeValue d ξ h z.val) :=
    hm.summable.subtype {z | z ∉ nearest}
  have he := hm.summable.sum_add_tsum_subtype_compl nearest
  rw [nearest_sum,hm.tsum_eq] at he
  have hg : remainder d ξ h = ∑' z : {z // z ∉ nearest}, modeValue d ξ h z.val := by
    unfold remainder
    exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))
  rw [hg]
  exact hs.hasSum

theorem remainder_lower (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    exp (-(4*rateK)*h) * coefficient d ξ (4*rateK) ≤ remainder d ξ h := by
  have hr := remainder_sum hd h0 h1 hh
  let z : {z // z ∉ nearest} := ⟨(0,1),by decide⟩
  have he : modeValue d ξ h z.val = exp (-(4*rateK)*h) * coefficient d ξ (4*rateK) := by
    change modeValue d ξ h (0,1) = _
    rw [modeValue,distance_second]
  rw [← he,← hr.tsum_eq]
  exact hr.summable.le_tsum z fun _ _ => (modeValue_pos hd h0 h1 hh _).le

theorem remainder_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    0 < remainder d ξ h := by
  have hp := coefficient_pos hd h0 h1 (0,1)
  rw [distance_second] at hp
  exact lt_of_lt_of_le (mul_pos (exp_pos _) hp) (remainder_lower hd h0 h1 hh)

theorem remainder_decay (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (h₁p : 0 < h₁)
    (hle : h₁ ≤ h₂) :
    remainder d ξ h₂ ≤ exp (-(4 * rateK)*(h₂-h₁)) * remainder d ξ h₁ := by
  have hA := remainder_sum hd h0 h1 h₁p
  have hB := remainder_sum hd h0 h1 (lt_of_lt_of_le h₁p hle)
  rw [←hA.tsum_eq,←hB.tsum_eq,←tsum_mul_left]
  exact hB.summable.tsum_le_tsum (fun z => mode_le hd h0 h1 h₁p hle (next_rate z.property))
    (hA.summable.mul_left _)

end Stripe.Smear
