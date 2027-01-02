import Stripe.KGasTriangles

/-!
# The K-support inequality and its affine chemical-potential cusp

The loss coefficient is exactly a/2. By integer rounding this gives a
cusp with one-sided strength 3a in the ordered-pair convention.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {a ν μ₀ : ℝ} {m : ℕ}

def kSupportedValue (V : Site → ℝ) (a : ℝ) (k : Cell L) : ℝ :=
  symbol V Kx Ky + a * (nn (mode k.1) (mode k.2) + 3) +
    (if k = 0 then kGamma V a else 0)

omit [NeZero L] in
theorem kSupportedValue_le (hc : KSupports V a) (k : Cell L) :
    kSupportedValue V a k ≤ symbol V (mode k.1) (mode k.2) := by
  by_cases h : k = 0
  · subst k
    simp [kSupportedValue,mode,nn,kGamma]
    exact le_of_eq (by ring)
  · rw [kSupportedValue,if_neg h,add_zero]
    exact hc _ _

theorem kFinite_bound (hs : Summable V) (hc : KSupports V a) (hf : IsBinary f) :
    volume L * (symbol V Kx Ky * density f + kGamma V a * density f ^ 2) +
    a * (2*NN f + 3*volume L*density f) ≤ energy V f := by
  have hx (k : Cell L) :
      mass f k * kSupportedValue V a k =
      mass f k * (symbol V Kx Ky + 3*a) + a * (mass f k * nn (mode k.1) (mode k.2)) +
      (if k = 0 then mass f k * kGamma V a else 0) := by
    simp only [kSupportedValue,← mul_ite_zero]
    ring
  rw [energy_fourier hs]
  refine le_trans (b := ∑ k : Cell L, mass f k * kSupportedValue V a k) ?_
    (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (kSupportedValue_le hc k) (mass_nonneg f k))
  simp only [hx,sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,total_mass,
    hf.corr_zero,mass_nn,sum_ite_eq',mem_univ,ite_true,mass_zero_mode]
  exact le_of_eq (by ring)

theorem kFinite_gap (hs : Summable V) (hc : KSupports V a)
    (hf : IsBinary f) (m : ℕ) :
    volume L * (kEnergy V m + kSlope V a m * (density f-kDensity m) +
      kGamma V a * (density f-kDensity m)^2) + a/2 * kLoss f m ≤ energy V f := by
  refine le_trans ?_ (kFinite_bound hs hc hf)
  rw [kLoss_sum hf]
  unfold kEnergy kSlope kGamma kDensity
  exact le_of_eq (by ring)

theorem kFinite_plateau (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (hf : IsBinary f) (m : ℕ) :
    volume L * kFloor V a m (density f) ≤ energy V f := by
  refine le_trans ?_ (kFinite_gap hs hc hf m)
  have hr := mul_le_mul_of_nonneg_left (kLoss_lower hf m) ha
  unfold kFloor
  linarith only [hr]

theorem kFinite_at_density (hs : Summable V) (hc : KSupports V a)
    (hf : IsBinary f) (hd : density f = kDensity m) :
    volume L * kEnergy V m + a/2 * kLoss f m ≤ energy V f := by
  have hg := kFinite_gap hs hc hf m
  rw [hd] at hg
  simpa only [sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using hg

theorem kFinite_rigidity (hs : Summable V) (ha : 0 < a) (hc : KSupports V a)
    (hf : IsBinary f) (hd : density f = kDensity m)
    (he : energy V f = volume L * kEnergy V m) : kLoss f m = 0 := by
  have hl := kFinite_at_density hs hc hf hd
  have hn : a/2 * kLoss f m = 0 :=
    le_antisymm (by linarith only [he,hl])
      (mul_nonneg (div_nonneg ha.le (by norm_num)) (kLoss_nonneg _ _))
  exact (mul_eq_zero.mp hn).resolve_left (div_pos ha (by norm_num)).ne'

theorem kPlateau_strict (hc : KSupports V a)
    (hμ : |μ₀-kSlope V a m| < 3*a) (hne : ν ≠ kDensity m) :
    kEnergy V m - μ₀ * kDensity m < kFloor V a m ν - μ₀ * ν := by
  have hg := mul_nonneg (kGamma_nonneg hc) (sq_nonneg (ν-kDensity m))
  have hd := mul_lt_mul_of_pos_right hμ (abs_pos.mpr (sub_ne_zero.mpr hne))
  rw [← abs_mul] at hd
  have h := (le_abs_self _).trans_lt hd
  unfold kFloor
  linarith only [h,hg]

theorem kLoss_density (f : Cell L → ℝ) (m : ℕ) (h : kLoss f m = 0) :
    density f = kDensity m := by
  have hp := (kLoss_zero f m).mp h
  have he := kUp_sum f
  rw [Finset.sum_congr rfl (fun x _ => (hp x).1),sum_const,card_univ,nsmul_eq_mul] at he
  change volume L * (m:ℝ) = _ at he
  apply mul_left_cancel₀ (volume_pos L).ne'
  unfold kDensity
  linarith only [he]

end Stripe
