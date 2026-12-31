import LEL.EffectiveLower
import LEL.Exponent

/-!
# An asymptotic criterion with no regularity assumption on the shapes

The discrepancy between the logarithmic dimension per site and the largest
fractional overlap admitting inequivalent placements, times log 2, tends to
zero. In particular either quantity determines the convergence of the other.
-/
noncomputable section
namespace LEL
open Finset Filter Topology

variable {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym}

/-- The subleading estimate is uniform even for a sequence with oscillating overlap. -/
theorem overlap_rate_error (hz : Tendsto (fun i => (S i).card) l atTop)
    (hG : ∀ᶠ i in l, PointGroup (S i) G) :
    Tendsto (fun i => logRate (S i) G -
      ((maxOverlap (S i) G : ℝ) / ((S i).card : ℝ)) * Real.log 2) l (𝓝 0) := by
  have h0 : Tendsto (fun i => ((0 : ℕ) : ℝ) / ((S i).card : ℝ)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  have hlo := RateBounds.lower_limit G.card (2*G.card) (m := fun _ => 0) hz h0
  have hhi := RateBounds.upper_limit (m := fun _ => 0) hz h0
  rw [zero_mul] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hG] with i H
    have he := RateBounds.lower_le (card_pos.mpr ⟨_,H.one⟩) (lower_effective H)
    unfold RateBounds.lower at he ⊢
    rw [Nat.cast_zero,zero_div,zero_mul]
    exact (sub_le_sub_right he _).trans' (le_of_eq (by ring))
  · filter_upwards [hG,hz.eventually_gt_atTop 0] with i H hi
    have he := RateBounds.le_upper hi (upper_effective H)
    unfold RateBounds.upper at he ⊢
    rw [Nat.cast_zero,zero_div,zero_mul]
    exact (sub_le_sub_right he _).trans (le_of_eq (by ring))

theorem overlap_rate_iff (hz : Tendsto (fun i => (S i).card) l atTop)
    (hG : ∀ᶠ i in l, PointGroup (S i) G) (ρ : ℝ) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (ρ * Real.log 2)) ↔
    Tendsto (fun i => (maxOverlap (S i) G : ℝ) / ((S i).card : ℝ)) l (𝓝 ρ) := by
  have he := overlap_rate_error hz hG
  constructor
  · intro hr
    have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have h := (hr.sub he).div_const (Real.log 2)
    simpa only [sub_zero,sub_sub_cancel,mul_div_cancel_right₀ _ hp] using h
  · intro hm
    simpa only [zero_add,sub_add_cancel] using he.add (hm.mul_const (Real.log 2))

end LEL
