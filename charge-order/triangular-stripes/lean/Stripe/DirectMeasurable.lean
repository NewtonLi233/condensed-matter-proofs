import Stripe.Direct
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Measurability of the affine coefficient

For q outside the direct-space regime the real series defining the slope
need not converge. The definition of tsum returns zero when it diverges.
The measurable proof works on the whole real line with that convention.
-/
noncomputable section
namespace Stripe.Direct
open MeasureTheory Filter Topology

theorem real_tsum_measurable {α ι : Type*} [MeasurableSpace α] [Countable ι] {f : ι → α → ℝ}
    (h : ∀ n, Measurable (f n)) :
    Measurable fun x => ∑' n, f n x := by
  classical
  have he (x : α) : Summable (fun n => f n x) ↔
      ∑' n, (‖f n x‖₊ : ENNReal) < ⊤ := by
    rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    change Summable (fun n => f n x) ↔ Summable (fun n => ‖f n x‖)
    exact ⟨fun hs => by simpa only [Real.norm_eq_abs] using hs.abs, fun hs => hs.of_norm⟩
  have hm : MeasurableSet {x | Summable (fun n => f n x)} := by
    simp only [he]
    exact measurableSet_lt (Measurable.ennreal_tsum fun n =>
      (h n).nnnorm.coe_nnreal_ennreal) measurable_const
  let F (n : Finset ι) (x : α) :=
    if Summable (fun i => f i x) then ∑ i ∈ n, f i x else 0
  have hF : ∀ n, Measurable (F n) := fun n =>
    Measurable.ite hm (Finset.measurable_sum _ (fun i _ => h i)) measurable_const
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) hF
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases hs : Summable (fun n => f n x)
  · simpa only [F,if_pos hs] using (show Tendsto (fun s : Finset ι => ∑ i ∈ s, f i x) atTop (𝓝 (∑' i, f i x)) from hs.hasSum)
  · simp only [F,if_neg hs,tsum_eq_zero_of_not_summable hs]
    exact tendsto_const_nhds

theorem derivShell_measurable (d : ℕ) : Measurable (fun q => derivShell q d) := by
  unfold derivShell
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_id : Measurable (fun q : ℝ => q)).pow_const
      (shellQ i (d-i))).mul_const (derivH i (d-i))

theorem slope_measurable : Measurable slope :=
  (real_tsum_measurable (f := fun d q => derivShell q d) derivShell_measurable).div_const 2

theorem exp_slope_measurable : Measurable (fun t : ℝ => slope (Real.exp (-t))) :=
  slope_measurable.comp (Real.continuous_exp.comp continuous_neg).measurable

end Stripe.Direct
