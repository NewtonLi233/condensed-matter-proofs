import Stripe.GasDefs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp

/-!
# Finite Fourier representation of gas correlations

The characters are normalized so that the Fourier mass at zero is the
volume times the squared density. At every other mode the mass is nonnegative.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Real ComplexConjugate

variable {L : ℕ} [NeZero L]

def mode (k : ZMod L) : ℝ := 2 * π * (k.val : ℝ) / (L : ℝ)

def wave (k p : Cell L) : ℂ :=
  ZMod.stdAddChar (p.1*k.1 + p.2*k.2)

theorem wave_zero (k : Cell L) : wave k 0 = 1 := by
  simp [wave, AddChar.map_zero_eq_one]

theorem wave_zero_mode (p : Cell L) : wave 0 p = 1 := by
  simp [wave, AddChar.map_zero_eq_one]

theorem wave_add (k p q : Cell L) : wave k (p+q) = wave k p * wave k q := by
  simp only [wave, Prod.fst_add, Prod.snd_add, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem wave_neg (k p : Cell L) : wave k (-p) = conj (wave k p) := by
  simp only [wave, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add,
    ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  exact Circle.coe_inv_eq_conj _

theorem wave_red (k : Cell L) (v : Site) :
    (wave k (red L v)).re = Real.cos (phase v (mode k.1) (mode k.2)) := by
  have he : (v.1 : ZMod L) * k.1 + (v.2 : ZMod L) * k.2 =
      ((v.1 * (k.1.val : ℤ) + v.2 * (k.2.val : ℤ) : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  unfold wave
  simp only [red, he, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold phase mode
  push_cast
  ring

theorem character_orthogonal (t : ZMod L) :
    (∑ i : ZMod L, ZMod.stdAddChar (t * i)) = if t = 0 then (L:ℂ) else 0 := by
  split_ifs with h
  · simp [h,AddChar.map_zero_eq_one,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L h)

theorem wave_orthogonal (p : Cell L) :
    (∑ k : Cell L, wave k p) = if p = 0 then (volume L:ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wave, AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    character_orthogonal, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  rw [volume_eq]
  push_cast
  by_cases hx : p.1 = 0 <;> by_cases hy : p.2 = 0 <;> simp [hx,hy,sq]

def amplitude (f : Cell L → ℝ) (k : Cell L) : ℂ :=
  ∑ p : Cell L, (f p:ℂ) * wave k p

def mass (f : Cell L → ℝ) (k : Cell L) : ℝ :=
  Complex.normSq (amplitude f k) / volume L

theorem mass_nonneg (f : Cell L → ℝ) (k : Cell L) : 0 ≤ mass f k :=
  div_nonneg (Complex.normSq_nonneg _) (volume_pos _).le

theorem mass_zero_mode (f : Cell L → ℝ) :
    mass f 0 = volume L * density f ^ 2 := by
  have he : amplitude f 0 = ((∑ p, f p : ℝ) : ℂ) := by
    simp only [amplitude,wave_zero_mode,mul_one,Complex.ofReal_sum]
  rw [mass,he,density]
  have hv := (volume_pos L).ne'
  simp only [Complex.normSq_ofReal]
  field_simp
  ring

theorem amplitude_expansion (f : Cell L → ℝ) (k v : Cell L) :
    (Complex.normSq (amplitude f k) : ℂ) * wave k v =
      ∑ p : Cell L, ∑ q : Cell L, (f p:ℂ) * (f q:ℂ) * wave k (p+v + -q) := by
  rw [← Complex.mul_conj]
  simp only [amplitude,map_sum,map_mul, Complex.conj_ofReal, ← wave_neg,
    sum_mul_sum, Finset.sum_mul, wave_add]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem amplitude_corr (f : Cell L → ℝ) (v : Cell L) :
    (∑ k : Cell L, (Complex.normSq (amplitude f k) : ℂ) * wave k v) =
      (volume L:ℂ) * (corr f v:ℂ) := by
  simp only [amplitude_expansion]
  rw [Finset.sum_comm]
  simp only [corr,Complex.ofReal_sum,Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,wave_orthogonal]
  rw [Finset.sum_eq_single (p+v)]
  · rw [add_neg_cancel, if_pos rfl]
    ring
  · intro q _ h
    have hne : p+v + -q ≠ 0 := by
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm h)
    rw [if_neg hne,mul_zero]
  · simp

theorem corr_fourier (f : Cell L → ℝ) (v : Cell L) :
    corr f v = ∑ k : Cell L, mass f k * (wave k v).re := by
  have he := congrArg Complex.re (amplitude_corr f v)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he
  simp only [mass,div_mul_eq_mul_div, ← Finset.sum_div]
  rw [he,mul_div_cancel_left₀ _ (volume_pos _).ne']

theorem corr_fourier_red (f : Cell L → ℝ) (v : Site) :
    corr f (red L v) = ∑ k : Cell L, mass f k *
      Real.cos (phase v (mode k.1) (mode k.2)) := by
  simp only [corr_fourier, wave_red]

theorem total_mass (f : Cell L → ℝ) :
    (∑ k : Cell L, mass f k) = corr f 0 := by
  simpa only [wave_zero,Complex.one_re,mul_one] using (corr_fourier f 0).symm

end Stripe
