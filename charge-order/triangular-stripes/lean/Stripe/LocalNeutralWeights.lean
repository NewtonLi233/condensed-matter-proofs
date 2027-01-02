import Stripe.Local
import Stripe.Gaussian

/-!
# The potential of a period-two motif

On the parity quotient the three nonconstant modes have equal symbol.
Consequently convolution with a period-two reference equals a constant
plus the M-point value times the reference occupation.
-/
noncomputable section
namespace Stripe.Local
open Finset Real

variable {V : Site → ℝ}

private theorem parity_neg : ∀ p : Cell 2, -p = p := by decide

private theorem wave_im_zero (k p : Cell 2) : (wave k p).im = 0 := by
  have h := congrArg Complex.im (wave_neg k p)
  rw [parity_neg, Complex.conj_im] at h
  linarith

private theorem parity_ortho (u v : Cell 2) :
    (∑ k : Cell 2, (wave k u).re * (wave k v).re) =
      if v = u then (4:ℝ) else 0 := by
  have hh := congrArg Complex.re (wave_orthogonal (v-u))
  simp only [Complex.re_sum,sub_eq_zero] at hh
  have he (k : Cell 2) :
      (wave k (v-u)).re = (wave k u).re * (wave k v).re := by
    rw [sub_eq_add_neg,wave_add,parity_neg,Complex.mul_re,wave_im_zero,zero_mul,
      sub_zero,mul_comm]
  simp_rw [he] at hh
  refine hh.trans ?_
  split <;> norm_num [volume_eq]

private theorem parity_sum (u : Cell 2) :
    (∑ k : Cell 2, (wave k u).re) = if u = 0 then 4 else 0 := by
  have h := parity_ortho 0 u
  simpa only [wave_zero,Complex.one_re,one_mul] using h

private theorem mode_value (hm : equalM V) (k : Cell 2) :
    symbol V (mode k.1) (mode k.2) =
      symbol V π 0 + (if k = 0 then symbol V 0 0-symbol V π 0 else 0) := by
  have hc : ∀ x : ZMod 2, 2*x = 0 := by decide
  have hz : mode (0:ZMod 2) = 0 := by simp [mode]
  by_cases h : k=0
  · rw [if_pos h,h,Prod.fst_zero,Prod.snd_zero,hz]
    ring
  rw [if_neg h, add_zero]
  by_cases hx : k.1 = 0
  · have hy : k.2 ≠ 0 := fun he => h (Prod.ext hx he)
    rw [hx,hz,double_mode (hc _) hy,hm.1]
  · rw [double_mode (hc _) hx]
    by_cases hy : k.2 = 0
    · rw [hy,hz]
    · rw [double_mode (hc _) hy,hm.2]

theorem coset_potential (hs : Summable V) (hm : equalM V) (u : Cell 2) :
    (∑' v : Site, V v * (if red 2 v = u then (1:ℝ) else 0)) =
    (symbol V 0 0 - symbol V π 0)/4 + (if u = 0 then symbol V π 0 else 0) := by
  let F := fun (k : Cell 2) (v : Site) =>
    (wave k u).re * (V v * cos (phase v (mode k.1) (mode k.2)))
  have hF (k : Cell 2) : Summable (F k) := (gas_summable_cos hs _ _).mul_left _
  have orbit (v : Site) : (∑ k : Cell 2, F k v) =
      4 * (V v * (if red 2 v = u then (1:ℝ) else 0)) := by
    have he (k : Cell 2) : F k v = V v * ((wave k u).re * (wave k (red 2 v)).re) := by
      rw [wave_red]
      unfold F
      ring
    simp_rw [he, ← Finset.mul_sum,parity_ortho]
    split <;> ring
  have hh : (∑' v, ∑ k, F k v) = ∑ k, ∑' v, F k v :=
    Summable.tsum_finsetSum (fun k _ => hF k)
  have hk (k : Cell 2) : (∑' v, F k v) = (wave k u).re * symbol V (mode k.1) (mode k.2) :=
    (gas_summable_cos hs _ _).tsum_mul_left _
  simp_rw [orbit,tsum_mul_left,hk,mode_value hm] at hh
  simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,parity_sum,
    mul_ite_zero,Finset.sum_ite_eq', Finset.mem_univ,if_true,wave_zero_mode,
    Complex.one_re,one_mul] at hh
  simp only [mul_ite_zero]
  by_cases he : u = 0
  · rw [if_pos he] at hh ⊢
    linarith
  · rw [if_neg he] at hh ⊢
    linarith

private theorem occ_formula (A : Motif) (p v : Site) :
    reference A (p+v) = ∑ u ∈ A, if red 2 v = u-red 2 p then (1:ℝ) else 0 := by
  have h (u : Cell 2) : red 2 v = u - red 2 p ↔ red 2 (p+v) = u := by
    rw [eq_sub_iff_add_eq,red_plus,add_comm]
  simp only [h]
  rw [Finset.sum_ite_eq]
  rfl

theorem reference_summable (hs : Summable V) (A : Motif) (p : Site) :
    Summable (fun v => V v * reference A (p+v)) := by
  refine Summable.of_norm_bounded _ hs.abs (fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases reference_binary A (p+v) with h|h <;> simp [h]

theorem reference_potential (hs : Summable V) (hm : equalM V) (A : Motif) (p : Site) :
    (∑' v, V v * reference A (p+v)) =
      (A.card:ℝ) * ((symbol V 0 0 - symbol V π 0)/4) + symbol V π 0 * reference A p := by
  have h (u : Cell 2) :
      Summable (fun v => V v * (if red 2 v = u - red 2 p then (1:ℝ) else 0)) := by
    refine Summable.of_norm_bounded _ hs.abs (fun v => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    split <;> simp
  simp_rw [occ_formula,Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun u _ => h u)]
  simp only [coset_potential hs hm,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    sub_eq_zero,Finset.sum_ite_eq',reference,localOcc]
  split <;> simp

theorem reference_reverse (A : Motif) (p v : Site) :
    reference A (p-v) = reference A (p+v) := by
  rw [reference,reference,red_minus,red_plus,sub_eq_add_neg,parity_neg]

end Stripe.Local
