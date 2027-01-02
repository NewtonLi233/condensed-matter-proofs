import Stripe.Gaussian
import Stripe.BlendDef
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Inverse powers in the positive Gaussian cone

The squared triangular-lattice distance is Q. A force law r^(-α)
therefore uses the exponent s = α/2. For s > 0 the off-site
Laplace representation is exact. Absolute convergence in the plane
is proved separately under s > 1.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

def powerLaw (s : ℝ) (w : Site) : ℝ := (Q w : ℝ) ^ (-s)

def powerWeight (s t : ℝ) : ℝ := t ^ (s-1) / Real.Gamma s

theorem powerWeight_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < powerWeight s t := div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hs)

theorem lattice_Q_pos {w : Site} (hw : w ≠ 0) : 0 < Q w := by
  unfold Q
  have h : 0 < w.1^2 + w.2^2 := by
    by_cases h0 : w.1 = 0
    · have h1 : w.2 ≠ 0 := fun h' => hw (Prod.ext h0 h')
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  nlinarith [sq_nonneg (w.1+w.2)]

theorem lattice_Q_pos_real {w : Site} (hw : w ≠ 0) : 0 < (Q w : ℝ) := by
  exact_mod_cast lattice_Q_pos hw

theorem lattice_Q_nonneg (w : Site) : 0 ≤ (Q w : ℝ) := by
  rw [q_cast]
  nlinarith [sq_nonneg (w.1 : ℝ),sq_nonneg (w.2 : ℝ),sq_nonneg ((w.1:ℝ)+w.2)]

theorem powerLaw_zero {s : ℝ} (hs : 0 < s) : powerLaw s 0 = 0 := by
  simp only [powerLaw,Q,Prod.fst_zero,Prod.snd_zero]
  norm_num [Real.zero_rpow (neg_ne_zero.mpr hs.ne')]

theorem powerLaw_nonneg (s : ℝ) (w : Site) : 0 ≤ powerLaw s w :=
  Real.rpow_nonneg (lattice_Q_nonneg w) _

theorem powerLaw_unit (s : ℝ) : powerLaw s (1,0) = 1 := by
  simp [powerLaw,Q]

theorem power_laplace {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, powerWeight s t * exp (-t*r)) = r ^ (-s) := by
  have eq (t : ℝ) : powerWeight s t * exp (-t*r) =
      (t^(s-1)*exp (-(r*t)))/Real.Gamma s := by
    rw [powerWeight, show -t*r = -(r*t) by ring]
    ring
  simp_rw [eq]
  rw [integral_div,Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hs).ne',one_div,
      Real.inv_rpow hr.le,Real.rpow_neg hr.le]

theorem power_integrable {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t => powerWeight s t * exp (-t*r)) (Ioi 0) := by
  unfold IntegrableOn
  by_contra hn
  have he := integral_undef hn
  rw [power_laplace hs hr] at he
  exact (Real.rpow_pos_of_pos hr _).ne' he

theorem power_offsite {s : ℝ} (hs : 0 < s) (w : Site) (hw : w ≠ 0) :
    IntegrableOn (fun t => powerWeight s t * gauss t w) (Ioi 0) ∧
    powerLaw s w = ∫ t in Ioi (0:ℝ), powerWeight s t * gauss t w :=
  ⟨power_integrable hs (lattice_Q_pos_real hw),(power_laplace hs (lattice_Q_pos_real hw)).symm⟩

theorem half_axis_pos (n : ℤ) : 0 < |(n:ℝ) - 1/2| := by
  apply abs_pos.mpr
  rcases le_or_gt n 0 with h|h
  · have hn : (n:ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    linarith

theorem half_axis_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℤ => |(n:ℝ) - 1/2| ^ (-s)) := by
  simpa only [sub_eq_add_neg,Real.rpow_neg (abs_nonneg _), one_div] using
    (Real.summable_one_div_int_add_rpow (-(1/2)) s).mpr hs

private theorem axis_product {w : Site} (hw : w ≠ 0) :
    |(w.1:ℝ)-1/2| * |(w.2:ℝ)-1/2| / 3 ≤ (Q w : ℝ) := by
  have hq : (1:ℝ) ≤ Q w := by
    exact_mod_cast (show 1 ≤ Q w from lattice_Q_pos hw)
  rw [q_cast] at hq ⊢
  have ht := sq_nonneg (|(w.1:ℝ)-1/2| - |(w.2:ℝ)-1/2|)
  rw [sub_sq, sq_abs, sq_abs] at ht
  nlinarith only [ht,hq,sq_nonneg ((w.1:ℝ)+w.2),
    sq_nonneg ((w.1:ℝ)+1/2),sq_nonneg ((w.2:ℝ)+1/2)]

/-- Absolute summability by comparison with two shifted one-dimensional p-series. -/
theorem power_summable {s : ℝ} (hs : 1 < s) : Summable (powerLaw s) := by
  have h := half_axis_summable hs
  have h0 := lt_trans zero_lt_one hs
  have ha := h.mul_of_nonneg h
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine Summable.of_nonneg_of_le (powerLaw_nonneg s) ?_ (ha.mul_left ((1/3:ℝ)^(-s)))
  intro w
  by_cases hw : w = 0
  · subst w
    rw [powerLaw_zero h0]
    positivity
  · let m := |(w.1:ℝ)-1/2|
    let n := |(w.2:ℝ)-1/2|
    have hm : 0 < m := half_axis_pos _
    have hn : 0 < n := half_axis_pos _
    have hl : 1/3 * (m*n) ≤ (Q w : ℝ) := by
      rw [one_div,inv_mul_eq_div]
      exact axis_product hw
    have e := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1:ℝ)/3*(m*n)) hl
      (neg_nonpos.mpr h0.le : -s ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/3) (mul_pos hm hn).le,
        Real.mul_rpow hm.le hn.le] at e
    exact e

theorem power_blend {s : ℝ} (hs : 1 < s) : GaussianBlend (powerLaw s) := by
  have h0 := lt_trans zero_lt_one hs
  exact ⟨power_summable hs,by rw [powerLaw_unit]; exact zero_lt_one,
    powerWeight s,fun _ ht => (powerWeight_pos h0 ht).le,power_offsite h0⟩

end Stripe

