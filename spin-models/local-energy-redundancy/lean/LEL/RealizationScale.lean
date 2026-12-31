import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary limits for tunable lattice patches

A nonnegative real multiple of the core area can be rounded to a
nondecreasing sequence of integers without changing its limiting ratio.
We also record the lower-order terms needed for boundary estimates.
-/

noncomputable section
namespace LEL
open Filter Topology

/-- Length schedule with a prescribed coefficient of the squared radius. -/
def quadFloor (a : ℝ) (r : ℕ) : ℕ := ⌊a * (r : ℝ)^2⌋₊

theorem quadFloor_mono (a : ℝ) (ha : 0 ≤ a) : Monotone (quadFloor a) := by
  intro r s hrs
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hrs) 2) ha)

private theorem inv_radius :
    Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem quadratic_scale_linear {t : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun r : ℕ => (r : ℝ)^2 / t r) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => (r : ℝ) / t r) atTop (𝓝 0) := by
  have ht := h.mul inv_radius
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  rw [← mul_div_right_comm]
  congr 1
  field_simp
  exact pow_two _

theorem quadratic_scale_const {t : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun r : ℕ => (r : ℝ)^2 / t r) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => 1 / t r) atTop (𝓝 0) := by
  have ht := (quadratic_scale_linear h).mul inv_radius
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  rw [← mul_div_right_comm, mul_inv_cancel₀ (by positivity)]

theorem quadratic_scale_self :
    Tendsto (fun r : ℕ => (r : ℝ)^2 / (r : ℝ)^2) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  exact (div_self (by positivity : (r : ℝ)^2 ≠ 0)).symm

theorem cubic_scale_quadratic :
    Tendsto (fun r : ℕ => (r : ℝ)^2 / (r : ℝ)^3) atTop (𝓝 0) := by
  refine inv_radius.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  field_simp
  exact pow_succ _ 2

theorem cubic_scale_self :
    Tendsto (fun r : ℕ => ((r^3 : ℕ) : ℝ) / (r : ℝ)^3) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  rw [Nat.cast_pow, div_self (by positivity)]

theorem quadFloor_ratio (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun r : ℕ => (quadFloor a r : ℝ) / (r : ℝ)^2) atTop (𝓝 a) := by
  have ht := (tendsto_const_nhds (x := a)).sub (quadratic_scale_const quadratic_scale_self)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hpos : 0 < (r : ℝ)^2 := by positivity
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    rw [div_le_iff₀ (by positivity : 0 < (r : ℝ)^2)]
    exact Nat.floor_le (by positivity)

theorem scaled_ratio {n z t : ℕ → ℝ} {a b : ℝ} (ht : ∀ᶠ r in atTop, t r ≠ 0)
    (hb : b ≠ 0) (hn : Tendsto (fun r => n r / t r) atTop (𝓝 a))
    (hz : Tendsto (fun r => z r / t r) atTop (𝓝 b)) :
    Tendsto (fun r => n r / z r) atTop (𝓝 (a/b)) := by
  refine (hn.div hz hb).congr' ?_
  filter_upwards [ht] with r hr
  exact div_div_div_cancel_right₀ hr _ _

end LEL
