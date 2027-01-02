import Stripe.NeutralInfrared
import Stripe.Power
import Stripe.Gas

/-!
# The Mellin transform is finite at every nonzero Fourier frequency

For small t, use the previous reciprocal estimate. For large t remove
the on-site term before comparison with an absolutely summable Gaussian.
This yields one integrable majorant for each fixed mode and each s > 0.
-/
noncomputable section
namespace Stripe.Neutral
open Real Filter MeasureTheory Set

theorem theta_high (x y : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |theta t x y - 1| ≤ (∑' z, gauss (1/2) z) * exp (-t*(1/2)) := by
  have ht0 : 0 < t := by linarith
  have h0 : Summable (fun z : Site => if z = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 (1:ℝ)).summable
  have h1 := theta_summable ht0 x y
  have h2 := gauss_summable (show (0:ℝ)<1/2 by norm_num)
  have h3 := (h1.sub h0).norm
  have he : theta t x y - 1 =
      ∑' z : Site, (gauss t z * cos (phase z x y) - if z = 0 then 1 else 0) := by
    rw [h1.tsum_sub h0,tsum_ite_eq]
    rfl
  rw [he,←Real.norm_eq_abs,←tsum_mul_right]
  refine (norm_tsum_le_tsum_norm h3).trans
    (h3.tsum_le_tsum (fun z => ?_) (h2.mul_right _))
  rw [Real.norm_eq_abs]
  by_cases hz : z = 0
  · simp [hz,gauss,Q,phase,Real.exp_nonneg]
  rw [if_neg hz,sub_zero,abs_mul,abs_of_pos (show 0 < gauss t z from exp_pos _)]
  refine (mul_le_of_le_one_right (show 0 ≤ gauss t z from (exp_pos _).le)
    (abs_cos_le_one _)).trans ?_
  have hq : (1:ℝ) ≤ (Q z:ℝ) := by exact_mod_cast (show 1 ≤ Q z from lattice_Q_pos hz)
  rw [gauss,gauss,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [ht,hq,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hq)]

theorem theta_global {x y : ℝ} (h : away x y) :
    ∃ C : ℝ, ∀ t, 0 < t → |theta t x y - 1| ≤ C * exp (-t*(1/2)) := by
  obtain ⟨A,ha⟩ := theta_low h
  refine ⟨max ((|A|+1)*exp (1/2)) (∑' z, gauss (1/2) z),fun t ht => ?_⟩
  rcases le_total t 1 with hh|hh
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)
    rw [mul_assoc,← exp_add]
    have hu := ha t ht hh
    have h0 := theta_pos x y ht
    have hep := one_le_exp (by linarith : 0 ≤ 1/2 + -t*(1/2))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hep)
    rw [abs_le]
    constructor <;> linarith [le_abs_self A,abs_nonneg A]
  · exact (theta_high x y hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le)

theorem theta_meas (x y : ℝ) :
    AEStronglyMeasurable (fun t => theta t x y)
      (MeasureTheory.volume.restrict (Ioi (0:ℝ))) := by
  let F (v : Site) (t : ℝ) := gauss t v * cos (phase v x y)
  have hm (z : Site) : Measurable (F z) :=
    ((measurable_id.neg.mul measurable_const).exp).mul measurable_const
  apply aestronglyMeasurable_of_tendsto_ae
    (f := fun (s : Finset Site) t => ∑ z ∈ s, F z t)
    atTop (fun s => (Finset.measurable_sum s (fun z _ => hm z)).aestronglyMeasurable)
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    (theta_summable ht x y).hasSum

theorem weight_meas (s : ℝ) : Measurable (powerWeight s) :=
  (measurable_id.pow_const (s-1)).div measurable_const

theorem integrable_mode {s x y : ℝ} (hs : 0 < s) (h : away x y) :
    IntegrableOn (fun t => powerWeight s t * (theta t x y - 1)) (Ioi 0) := by
  obtain ⟨A,ha⟩ := theta_global h
  have hi := Integrable.const_mul (power_integrable hs (by norm_num : (0:ℝ)<1/2)) A
  refine hi.mono' ((weight_meas s).aestronglyMeasurable.mul
    ((theta_meas x y).sub aestronglyMeasurable_const)) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change ‖powerWeight s t * (theta t x y - 1)‖ ≤ A * (powerWeight s t * exp (-t*(1/2)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (powerWeight_pos hs ht),mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (ha _ ht) (powerWeight_pos hs ht).le

theorem away_M : away π 0 := by
  exact ⟨pi_pos.le,by linarith [pi_pos],le_rfl,by positivity,by simpa using pi_pos⟩

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem mode_nonneg (i : ZMod L) : 0 ≤ mode i := by unfold mode; positivity

theorem mode_positive {i : ZMod L} (hi : i ≠ 0) : 0 < mode i := by
  have hn : 0 < (i.val:ℝ) := Nat.cast_pos.mpr (ZMod.val_pos.mpr hi)
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold mode
  positivity

theorem mode_lt (i : ZMod L) : mode i < 2*π := by
  unfold mode
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_lt_iff₀ hL]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.val_lt) (by positivity)

theorem away_of_mode {k : Cell L} (hk : k ≠ 0) : away (mode k.1) (mode k.2) := by
  refine ⟨mode_nonneg _,mode_lt _,mode_nonneg _,mode_lt _,?_⟩
  by_cases h : k.1 = 0
  · exact add_pos_of_nonneg_of_pos (mode_nonneg _)
      (mode_positive (fun hh => hk (Prod.ext h hh)))
  · exact add_pos_of_pos_of_nonneg (mode_positive h) (mode_nonneg _)

end Stripe.Neutral

