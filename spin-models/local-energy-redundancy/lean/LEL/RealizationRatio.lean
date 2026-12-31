import LEL.RealizationScale
import Mathlib.Tactic.Linarith

/-!
# Choosing the growth exponent of a connected patch

The ball and its six arms have combined size 3r²+3r+1+6k.
Both overlap estimates have leading part 3r²+2k. Their discrepancy
is at most linear in the radius. Dividing both by a common positive
scale handles quadratic arm growth and the cubic endpoint together.
-/

noncomputable section
namespace LEL
open Filter Topology

/-- Both the lower and the upper geometric estimates have limiting fraction ρ. -/
def SpokedRatios (k : ℕ → ℕ) (ρ : ℝ) : Prop :=
  Tendsto (fun r : ℕ => ((3*r*r + 2*k r : ℕ) : ℝ) /
    ((3*r*(r+1)+1 + 6*k r : ℕ) : ℝ)) atTop (𝓝 ρ) ∧
  Tendsto (fun r : ℕ => ((3*r*r + 17*r + 2*k r + 14 : ℕ) : ℝ) /
    ((3*r*(r+1)+1 + 6*k r : ℕ) : ℝ)) atTop (𝓝 ρ)

/-- The common scale may depend on both the core and the arms. -/
theorem spoked_ratios_scaled (k : ℕ → ℕ) (t : ℕ → ℝ) (a b : ℝ)
    (ht : ∀ᶠ r in atTop, t r ≠ 0) (hden : 3*a + 6*b ≠ 0)
    (hr : Tendsto (fun r : ℕ => (r : ℝ)^2 / t r) atTop (𝓝 a))
    (hk : Tendsto (fun r : ℕ => (k r : ℝ) / t r) atTop (𝓝 b)) :
    SpokedRatios k ((3*a + 2*b)/(3*a + 6*b)) := by
  have hlinear := quadratic_scale_linear hr
  have hconst := quadratic_scale_const hr
  have hdenom : Tendsto (fun r : ℕ => ((3*r*(r+1)+1 + 6*k r : ℕ) : ℝ) / t r)
      atTop (𝓝 (3*a + 6*b)) := by
    have h := (((hr.const_mul 3).add (hlinear.const_mul 3)).add hconst).add (hk.const_mul 6)
    rw [mul_zero, add_zero, add_zero] at h
    refine h.congr ?_
    intro r
    push_cast
    ring
  have hlo : Tendsto (fun r : ℕ => ((3*r*r + 2*k r : ℕ) : ℝ) / t r)
      atTop (𝓝 (3*a + 2*b)) := by
    refine ((hr.const_mul 3).add (hk.const_mul 2)).congr ?_
    intro r
    push_cast
    ring
  have hhi : Tendsto (fun r : ℕ => ((3*r*r + 17*r + 2*k r + 14 : ℕ) : ℝ) / t r)
      atTop (𝓝 (3*a + 2*b)) := by
    have h := (hlo.add (hlinear.const_mul 17)).add (hconst.const_mul 14)
    simp only [mul_zero, add_zero] at h
    refine h.congr ?_
    intro r
    push_cast
    ring
  exact ⟨scaled_ratio ht hden hlo hdenom, scaled_ratio ht hden hhi hdenom⟩

/-- A finite limit b of k/r² produces the ratio (3+2b)/(3+6b). -/
theorem spoked_ratios_quadratic (k : ℕ → ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hk : Tendsto (fun r : ℕ => (k r : ℝ) / (r : ℝ)^2) atTop (𝓝 b)) :
    SpokedRatios k ((3+2*b)/(3+6*b)) := by
  have hpos : ∀ᶠ r : ℕ in atTop, (r : ℝ)^2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    positivity
  simpa only [mul_one] using spoked_ratios_scaled k (fun r => (r : ℝ)^2) 1 b
    hpos (by positivity) quadratic_scale_self hk

/-- For arms dominating the core, the limiting fraction is exactly one third. -/
theorem spoked_ratios_dominant (k : ℕ → ℕ)
    (hpos : ∀ᶠ r in atTop, 0 < k r)
    (hk : Tendsto (fun r : ℕ => (r : ℝ)^2 / (k r : ℝ)) atTop (𝓝 0)) :
    SpokedRatios k (1/3) := by
  have ht : ∀ᶠ r in atTop, (k r : ℝ) ≠ 0 := by
    filter_upwards [hpos] with r hr
    exact Nat.cast_ne_zero.mpr hr.ne'
  have hu : Tendsto (fun r => (k r : ℝ) / (k r : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with r hr
    exact (div_self hr).symm
  have h := spoked_ratios_scaled k (fun r => (k r : ℝ)) 0 1 ht (by norm_num) hk hu
  rwa [show ((3:ℝ)*0 + 2*1) / (3*0 + 6*1) = 1/3 by norm_num] at h

theorem spoked_ratios_cubic : SpokedRatios (fun r => r^3) (1/3) := by
  have hpos : ∀ᶠ r : ℕ in atTop, (r : ℝ)^3 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    positivity
  have h := spoked_ratios_scaled (fun r => r^3) (fun r => (r : ℝ)^3) 0 1
    hpos (by norm_num) cubic_scale_quadratic cubic_scale_self
  rwa [show ((3:ℝ)*0 + 2*1) / (3*0 + 6*1) = 1/3 by norm_num] at h

/-- The inverse of the finite arm-to-area parametrization for ρ > 1/3. -/
def armWeight (ρ : ℝ) : ℝ := 3*(1-ρ)/(6*ρ-2)

theorem armWeight_nonneg (ρ : ℝ) (hlo : 1/3 < ρ) (hhi : ρ ≤ 1) : 0 ≤ armWeight ρ := by
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhi)) (by linarith)

theorem armWeight_ratio (ρ : ℝ) (hlo : 1/3 < ρ) (hhi : ρ ≤ 1) :
    (3 + 2*armWeight ρ) / (3 + 6*armWeight ρ) = ρ := by
  have hp := armWeight_nonneg ρ hlo hhi
  rw [div_eq_iff (by positivity)]
  have hd : 6*ρ-2 ≠ 0 := by linarith
  unfold armWeight
  field_simp
  ring

/-- Explicit nested family: cubic arms at the lower endpoint, rounded
    quadratic arms otherwise. The upper endpoint has zero additional length. -/
def armSchedule (ρ : ℝ) (r : ℕ) : ℕ :=
  if ρ = 1/3 then r^3 else quadFloor (armWeight ρ) r

theorem armSchedule_third : armSchedule (1/3) = (fun r => r^3) := by
  funext r
  simp only [armSchedule, if_true]

theorem armSchedule_gt {ρ : ℝ} (h : 1/3 < ρ) : armSchedule ρ = quadFloor (armWeight ρ) := by
  funext r
  simp only [armSchedule, if_neg h.ne']

theorem armSchedule_one : armSchedule 1 = (fun _ => 0) := by
  rw [armSchedule_gt (by norm_num : (1:ℝ)/3 < 1)]
  funext r
  simp [quadFloor, armWeight]

theorem armSchedule_mono (ρ : ℝ) (hlo : 1/3 ≤ ρ) (hhi : ρ ≤ 1) :
    Monotone (armSchedule ρ) := by
  rcases hlo.eq_or_lt with he | hl
  · rw [← he, armSchedule_third]
    exact fun _ _ h => Nat.pow_le_pow_left h 3
  · rw [armSchedule_gt hl]
    exact quadFloor_mono _ (armWeight_nonneg ρ hl hhi)

theorem armSchedule_ratios (ρ : ℝ) (hlo : 1/3 ≤ ρ) (hhi : ρ ≤ 1) :
    SpokedRatios (armSchedule ρ) ρ := by
  rcases hlo.eq_or_lt with he | hl
  · rw [← he, armSchedule_third]
    exact spoked_ratios_cubic
  · have hp := armWeight_nonneg ρ hl hhi
    have h := spoked_ratios_quadratic _ _ hp (quadFloor_ratio _ hp)
    rw [armWeight_ratio ρ hl hhi] at h
    rwa [armSchedule_gt hl]

end LEL
