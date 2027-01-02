import Stripe.TripleCompress

/-!
# Recovering the original on-site pairs

The sharp defect estimate and Bernoulli's inequality bound the loss of
variance under n triangle additions. The constant mode is removed before
the comparison. Combining with block compression controls all three
penalties at once.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m n : ℕ} {q : ℤ} {s : ℝ}

theorem triangle_power_lower (x y : ℝ) (n : ℕ) :
    1 ≤ (nn x y + 3)^n + (2 * n / 9) * defect x y := by
  have hh : -2 ≤ nn x y + 2 := by
    have hn := K.X_nonneg x y
    unfold K.X at hn
    linarith only [hn]
  have hp := one_add_mul_le_pow hh n
  rw [show 1 + (nn x y + 2) = nn x y + 3 by ring] at hp
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (nn_defect_sharp x y)
  linarith only [hp,hd]

theorem triIter_variance_compare (f : Cell L → ℝ) (n : ℕ) :
    corr f 0 - volume L * density f ^ 2 ≤
      corr (triIter f n) 0 - volume L * density (triIter f n) ^ 2 + (n : ℝ) / 9 * defects f := by
  have hh (k : Cell L) :
      mass f k ≤ mass (triIter f n) k +
        (2 * n / 9) * (mass f k * defect (mode k.1) (mode k.2)) +
        (if k = 0 then mass f 0 - mass (triIter f n) 0 else 0) := by
    by_cases he : k = 0
    · rw [he,if_pos rfl]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div,defect,sub_zero,cos_zero]
      exact le_of_eq (by ring)
    · rw [if_neg he,triIter_mass]
      have hk := mul_le_mul_of_nonneg_left (triangle_power_lower (mode k.1) (mode k.2) n)
        (mass_nonneg f k)
      linarith only [hk]
  have h := Finset.sum_le_sum (s := univ) (fun k _ => hh k)
  simp only [sum_add_distrib,← Finset.mul_sum,total_mass,mass_defect,sum_ite_eq',
    mem_univ,ite_true,mass_zero_mode] at h
  linarith only [h]

theorem TripleOffset.variance_formula (h : TripleOffset m n q s) (f : Cell L → ℝ) :
    corr (triIter f n) 0 - volume L * Stripe.density (triIter f n) ^ 2 =
      doublons (recentered f n q s) +
      volume L * (refDensity m * (1 - refDensity m) +
        s * 3^n * (1 - 2 * refDensity m) * (Stripe.density f - refDensity m) -
        (3^n:ℝ)^2 * (Stripe.density f - refDensity m)^2) := by
  rw [← h.variance,corr_zero_occupation,h.density,add_sq,mul_pow,mul_pow,h.sq]
  ring

theorem TripleOffset.pair_bound (h : TripleOffset m n q s) (h3 : m ≤ 3)
    (f : Cell L → ℝ) :
    doublons f ≤ doublons (recentered f n q s) + (n:ℝ) / 9 * defects f +
      (3^n + 1 : ℝ) * (volume L * |Stripe.density f - refDensity m|) := by
  have hn : |1 - 2 * refDensity m| ≤ 1 := by
    have ha : (m:ℝ) ≤ 3 := by exact_mod_cast h3
    have hb := Nat.cast_nonneg (α := ℝ) m
    unfold refDensity
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  have hm : |s * 3^n - 1| ≤ (3^n + 1 : ℝ) := by
    have he := abs_sub (s * (3:ℝ)^n) 1
    rwa [abs_mul,h.abs,one_mul,abs_one,abs_of_nonneg (show (0:ℝ) ≤ 3^n by positivity)] at he
  have hp : |(s * 3^n - 1) * (1 - 2 * refDensity m)| ≤ (3^n + 1 : ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hm
  let d := Stripe.density f - refDensity m
  have ht := le_abs_self ((s * 3^n - 1) * (1 - 2 * refDensity m) * d)
  rw [abs_mul] at ht
  have hv := mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg d))) (volume_pos L).le
  have ha : 1 ≤ (3^n:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hx := mul_nonneg (volume_pos L).le (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg d))
  have hh := triIter_variance_compare f n
  rw [h.variance_formula,corr_zero_occupation] at hh
  unfold d at hv hx
  linarith only [hh,hv,hx]

def pairDrift (n : ℕ) : ℝ := 1 + (n:ℝ) / 9 + n * 3^n / 3

theorem pairDrift_pos (n : ℕ) : 0 < pairDrift n := by unfold pairDrift; positivity

theorem TripleOffset.penalty (h : TripleOffset m n q s)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hn : 2 ≤ n) (hf : IsOccupation f) :
    volume L * |Stripe.density f - refDensity m| + defects f + doublons f ≤
      3 * doublons (recentered f n q s) + pairDrift n * defects f := by
  have hd := mul_nonneg (show (0:ℝ) ≤ 3^n - 8 by linarith only [triIter_nine hn])
    (mul_nonneg (volume_pos L).le (abs_nonneg (Stripe.density f - refDensity m)))
  unfold pairDrift
  linarith only [hd,h.pair_bound h3 f,h.density_penalty h1 h3 hn hf]

end Stripe
