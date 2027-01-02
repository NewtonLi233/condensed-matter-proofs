import Stripe.GasDFT
import Stripe.GasBounds

/-!
# A support-plane inequality for arbitrary periods, densities and kernels

The forward implication requires only a summable kernel and its spectral
lower certificate. A fixed background at frequency zero is kept exactly.
-/
noncomputable section
namespace Stripe
open Finset Real

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {a b : ℝ}

theorem gas_summable_cos (hs : Summable V) (x y : ℝ) :
    Summable (fun v : Site => V v * cos (phase v x y)) := by
  refine Summable.of_norm_bounded (fun v => |V v|) hs.abs ?_
  intro v
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem energy_fourier (hs : Summable V) (f : Cell L → ℝ) :
    energy V f = ∑ k : Cell L, mass f k * symbol V (mode k.1) (mode k.2) := by
  let F := fun (k : Cell L) (v : Site) =>
    mass f k * (V v * cos (phase v (mode k.1) (mode k.2)))
  have hF (k : Cell L) : Summable (F k) :=
    (gas_summable_cos hs _ _).mul_left _
  calc
    _ = ∑' v, ∑ k, F k v := by
      unfold energy
      apply tsum_congr
      intro v
      rw [corr_fourier_red,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ _ _)
    _ = ∑ k, ∑' v, F k v := Summable.tsum_finsetSum (fun k _ => hF k)
    _ = _ := Finset.sum_congr rfl fun k _ => (gas_summable_cos hs _ _).tsum_mul_left _

theorem mass_nn (f : Cell L → ℝ) :
    (∑ k : Cell L, mass f k * nn (mode k.1) (mode k.2)) = 2 * NN f := by
  have hx := corr_fourier_red f (1,0)
  have hy := corr_fourier_red f (0,1)
  have hz := corr_fourier_red f (1,-1)
  simp only [red,phase,Int.cast_one,Int.cast_zero,Int.cast_neg,one_mul,zero_mul,
    zero_add,add_zero,neg_mul,← sub_eq_add_neg] at hx hy hz
  rw [NN,hx,hy,hz]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, nn]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mass_defect (f : Cell L → ℝ) :
    (∑ k : Cell L, mass f k * defect (mode k.1) (mode k.2)) = defects f / 2 := by
  have hx := corr_fourier_red f (2,0)
  have hy := corr_fourier_red f (0,2)
  have hz := corr_fourier_red f (2,-2)
  simp only [red,phase,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,zero_mul,zero_add,add_zero,
    neg_mul,← sub_eq_add_neg, ← mul_sub] at hx hy hz
  rw [defects,diffSq_eq,diffSq_eq,diffSq_eq,hx,hy,hz,← total_mass]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    defect]
  apply Finset.sum_congr rfl
  intro k _
  ring

def supportedValue (V : Site → ℝ) (a b : ℝ) (k : Cell L) : ℝ :=
  symbol V π 0 + a * (nn (mode k.1) (mode k.2) + 2) +
    b * defect (mode k.1) (mode k.2) +
    (if k = 0 then symbol V 0 0 - symbol V π 0 - 8*a else 0)

omit [NeZero L] in
theorem supportedValue_zero (V : Site → ℝ) (a b : ℝ) :
    supportedValue V a b (0 : Cell L) = symbol V 0 0 := by
  simp [supportedValue,mode,nn,defect]
  ring

omit [NeZero L] in
theorem supportedValue_le (hc : Supports V a b) (k : Cell L) :
    supportedValue V a b k ≤ symbol V (mode k.1) (mode k.2) := by
  by_cases h : k = 0
  · rw [h,supportedValue_zero]
    simp [mode]
  · rw [supportedValue,if_neg h,add_zero]
    exact hc _ _

theorem sum_supportedValue (V : Site → ℝ) (a b : ℝ) (hf : IsBinary f) :
    (∑ k : Cell L, mass f k * supportedValue V a b k) =
      volume L * gasFloor V a (density f) + b/2 * defects f +
      2*a*(NN f - volume L * nnFloor (density f)) := by
  let c := symbol V 0 0 - symbol V π 0 - 8*a
  have iden (k : Cell L) :
      mass f k * supportedValue V a b k =
      mass f k * (symbol V π 0 + 2*a) + a * (mass f k * nn (mode k.1) (mode k.2)) +
      b * (mass f k * defect (mode k.1) (mode k.2)) +
      (if k = 0 then mass f k * c else 0) := by
    simp only [supportedValue,c,← mul_ite_zero]
    ring
  simp only [iden,Finset.sum_add_distrib, ← Finset.sum_mul,← Finset.mul_sum,
    total_mass,hf.corr_zero,mass_nn,mass_defect, Finset.sum_ite_eq',mem_univ,ite_true,
    mass_zero_mode,gasFloor,c]
  ring

/-- A quantitative estimate retaining the triangular packing slack. -/
theorem gas_bound_slack (hs : Summable V) (hc : Supports V a b) (hf : IsBinary f) :
    volume L * gasFloor V a (density f) + b/2 * defects f +
      2*a*(NN f - volume L * nnFloor (density f)) ≤ energy V f := by
  rw [← sum_supportedValue V a b hf,energy_fourier hs]
  exact Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (supportedValue_le hc k) (mass_nonneg f k))

/-- Lower bound for all densities, with a two-step defect penalty. -/
theorem gas_bound (hs : Summable V) (ha : 0 ≤ a) (hc : Supports V a b) (hf : IsBinary f) :
    volume L * gasFloor V a (density f) + b/2 * defects f ≤ energy V f := by
  refine le_trans ?_ (gas_bound_slack hs hc hf)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) ha)
    (sub_nonneg.mpr (NN_bound hf)))

theorem gas_bound_plain (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hf : IsBinary f) :
    volume L * gasFloor V a (density f) ≤ energy V f :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hb (by norm_num))
    (defects_nonneg f))) (gas_bound hs ha hc hf)

theorem gas_lower_rigidity (hs : Summable V) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : Supports V a b) (hf : IsBinary f)
    (he : energy V f = volume L * gasFloor V a (density f)) : periodTwo f := by
  have h := gas_bound hs ha hc hf
  rw [he] at h
  have hd : b/2 * defects f = 0 :=
    le_antisymm (by linarith only [h]) (mul_nonneg (div_nonneg hb.le (by norm_num))
      (defects_nonneg f))
  exact (defects_zero_iff _).mp ((mul_eq_zero.mp hd).resolve_left
    (div_pos hb (by norm_num)).ne')

end Stripe
