import Stripe.BlendDef
import Stripe.Unified
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Nonnegative measures over Gaussian widths

The measure on positive widths may have atoms, no finite total mass is
assumed. We require summability only on the physical lattice, excluding
any divergence in the fictitious interaction at zero separation.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter
open scoped Classical

structure Widths (V : Site → ℝ) (μ : Measure ℝ) (W : ℝ → ℝ) : Prop where
  sum : Summable V
  near : 0 < V (1,0)
  dom : ∀ᵐ t ∂μ, 0 < t ∧ 0 ≤ W t
  rep : ∀ w : Site, w ≠ 0 → Integrable (fun t => W t * gauss t w) μ ∧
    V w = ∫ t, W t * gauss t w ∂μ

def off (V : Site → ℝ) (w : Site) := if w = 0 then 0 else V w

theorem off_sum {V : Site → ℝ} (h : Summable V) : Summable (off V) := by
  apply Summable.of_norm_bounded _ h.abs
  intro w
  by_cases e : w = 0
  · simp [off,e]
  · simp [off,e]

namespace Widths
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}

def term (W : ℝ → ℝ) (w : Site) (t : ℝ) := W t * off (gauss t) w

def major (W : ℝ → ℝ) (t : ℝ) := ∑' w : Site, term W w t

theorem measurable_weight (r : Widths V μ W) : AEMeasurable W μ := by
  have he := (r.rep (1,0) (by decide)).1.aestronglyMeasurable.aemeasurable
  have hm : Measurable (fun t : ℝ => gauss t (1,0)) :=
    (measurable_id.neg.mul measurable_const).exp
  have ha := he.div (hm.aemeasurable (μ := μ))
  exact ha.congr (Eventually.of_forall (fun t => mul_div_cancel_right₀ _ (exp_pos _).ne'))

theorem term_integrable (r : Widths V μ W) (w : Site) :
    Integrable (term W w) μ := by
  unfold term
  by_cases hw : w = 0
  · simp [off,hw]
  · simpa only [off,if_neg hw] using (r.rep w hw).1

theorem term_integral (r : Widths V μ W) (w : Site) :
    (∫ t, term W w t ∂μ) = off V w := by
  by_cases hw : w = 0
  · simp [term,off,hw]
  · simpa only [term,off,if_neg hw] using (r.rep w hw).2.symm

theorem term_nonneg (w : Site) {t : ℝ} (hw : 0 ≤ W t) : 0 ≤ term W w t := by
  apply mul_nonneg hw
  unfold off
  split
  · exact le_rfl
  · exact (exp_pos _).le

theorem term_norm (r : Widths V μ W) (w : Site) :
    (∫ t, ‖term W w t‖ ∂μ) = off V w := by
  rw [← r.term_integral]
  apply integral_congr_ae
  filter_upwards [r.dom] with t h
  exact Real.norm_of_nonneg (term_nonneg w h.2)

theorem off_nonneg (r : Widths V μ W) (w : Site) : 0 ≤ off V w := by
  rw [← r.term_norm]
  exact integral_nonneg fun _ => norm_nonneg _

theorem term_summable {t : ℝ} (ht : 0 < t) (W : ℝ → ℝ) :
    Summable (fun w => term W w t) :=
  (off_sum (gauss_summable ht)).mul_left (W t)

theorem major_integral (r : Widths V μ W) :
    (∫ t, major W t ∂μ) = ∑' w, off V w := by
  have he : Summable (fun w => ∫ t, ‖term W w t‖ ∂μ) := by
    simp_rw [r.term_norm]
    exact off_sum r.sum
  unfold major
  rw [← integral_tsum_of_summable_integral_norm r.term_integrable he]
  simp_rw [r.term_integral]

theorem major_integrable (r : Widths V μ W) : Integrable (major W) μ := by
  have hpos : 0 < ∫ t, major W t ∂μ := by
    rw [r.major_integral]
    exact (off_sum r.sum).tsum_pos r.off_nonneg (1,0)
      (by rw [off, if_neg (by decide : ((1,0):Site) ≠ 0)]; exact r.near)
  by_contra he
  exact hpos.ne' (integral_undef he)

theorem major_nonneg {t : ℝ} (hw : 0 ≤ W t) : 0 ≤ major W t :=
  tsum_nonneg fun w => term_nonneg w hw

def diff (x y : ℝ) (w : Site) := cos (phase w x y) - cos (phase w π 0)

theorem diff_abs (x y : ℝ) (w : Site) : |diff x y w| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [abs_cos_le_one (phase w x y),abs_cos_le_one (phase w π 0)])

theorem difference {U : Site → ℝ} (hu : Summable U) (x y : ℝ) :
    symbol U x y - symbol U π 0 = ∑' w : Site, off U w * diff x y w := by
  unfold symbol
  rw [← (weighted_summable hu _).tsum_sub (weighted_summable hu _)]
  apply tsum_congr
  intro w
  by_cases h : w = 0
  · simp [h,phase,off]
  · simp only [off,if_neg h,diff,mul_sub]

theorem weighted_difference {t : ℝ} (ht : 0 < t) (W : ℝ → ℝ) (x y : ℝ) :
    W t * (theta t x y - theta t π 0) = ∑' w, term W w t * diff x y w := by
  rw [theta,theta,difference (gauss_summable ht),← tsum_mul_left]
  exact tsum_congr fun _ => (mul_assoc _ _ _).symm

theorem diff_bound {t : ℝ} (ht : 0 < t) (hw : 0 ≤ W t) (x y : ℝ) :
    ‖W t * (theta t x y - theta t π 0)‖ ≤ 2 * major W t := by
  rw [weighted_difference ht]
  have h (w : Site) : ‖term W w t * diff x y w‖ ≤ 2 * term W w t := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (term_nonneg w hw),mul_comm]
    exact mul_le_mul_of_nonneg_right (diff_abs x y w) (term_nonneg w hw)
  have hs := (term_summable ht W).mul_left 2
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  exact (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum h hs).trans_eq (tsum_mul_left ..))

theorem theta_measurable (x y : ℝ) : Measurable (fun t => theta t x y) := by
  unfold theta symbol
  refine Direct.real_tsum_measurable (f := fun w t => gauss t w * cos (phase w x y)) ?_
  exact fun w => ((measurable_id.neg.mul measurable_const).exp).mul_const _

theorem diff_integrable (r : Widths V μ W) (x y : ℝ) :
    Integrable (fun t => W t * (theta t x y - theta t π 0)) μ := by
  apply (r.major_integrable.const_mul 2).mono'
  · exact (r.measurable_weight.mul
      ((theta_measurable x y).sub (theta_measurable π 0)).aemeasurable).aestronglyMeasurable
  · filter_upwards [r.dom] with _ h using diff_bound h.1 h.2 x y

theorem diff_integral (r : Widths V μ W) (x y : ℝ) :
    (∫ t, W t * (theta t x y - theta t π 0) ∂μ) = symbol V x y - symbol V π 0 := by
  let f : Site → ℝ → ℝ := fun w t => term W w t * diff x y w
  have hi (w) : Integrable (f w) μ := (r.term_integrable w).mul_const _
  have hs : Summable (fun w => ∫ t, ‖f w t‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((off_sum r.sum).mul_left 2)
    intro w
    simp only [f,norm_mul,integral_mul_const,r.term_norm]
    rw [Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (diff_abs x y w) (r.off_nonneg w)
  have h : (fun t => W t * (theta t x y - theta t π 0)) =ᵐ[μ] fun t => ∑' w, f w t := by
    filter_upwards [r.dom] with t h using weighted_difference h.1 W x y
  rw [integral_congr_ae h, ← integral_tsum_of_summable_integral_norm hi hs, difference r.sum]
  exact tsum_congr fun w => by simp only [f,integral_mul_const,r.term_integral]

end Widths
end Stripe
