import LEL.RealizationLog
import LEL.RealizationRatio
import LEL.Star

/-!
# Every connected growth exponent between log(2)/3 and log(2)

Start with a radius-r solid hexagon. Extend each of its six rays by k(r)
sites. The overlap for the horizontal unit translation and the upper
bound for every nonzero translation converge to the same fraction.
One choice of arm lengths works simultaneously for rotations alone
and for rotations with reflections.
-/

namespace LEL
open Filter Topology

/-- The horizontal displacement alone attains the limiting overlap fraction. -/
theorem spoked_overlap_limit {k : ℕ → ℕ} {ρ : ℝ} (h : SpokedRatios k ρ) :
    Tendsto (fun r => ((overlap (spoked r (k r)) (1,0)).card : ℝ) /
      ((spoked r (k r)).card : ℝ)) atTop (𝓝 ρ) := by
  simp only [spoked_card]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.1 h.2 ?_ ?_
  · apply Eventually.of_forall
    intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (spoked_lower r (k r))) (by positivity)
  · apply Eventually.of_forall
    intro r
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (spoked_upper r (k r) (1,0) (by decide))) (by positivity)

/-- Any fixed point group preserving the patches eventually gives the same rate. -/
theorem spoked_log_rate {k : ℕ → ℕ} {G : Finset Sym} {ρ : ℝ}
    (hG : ∀ᶠ r in atTop, PointGroup (spoked r (k r)) G)
    (h : SpokedRatios k ρ) :
    Tendsto (fun r => logRate (spoked r (k r)) G) atTop (𝓝 (ρ * Real.log 2)) := by
  refine overlap_log_rate (v := fun _ => (1,0))
    (M := fun r => 3*r*r+17*r+2*k r+14) (spoked_card_tendsto k) ?_
    (spoked_overlap_limit h) (Eventually.of_forall (fun r => spoked_upper r (k r))) ?_
  · filter_upwards [hG, eventually_ge_atTop (1 : ℕ)] with r hg hr
    exact ⟨hg, spoked_zero r _, spoked_e r _ hr, by decide⟩
  · simpa only [spoked_card] using h.2

/-- The arm sequence need not be monotone for this asymptotic implication. -/
theorem spoked_quadratic_rate {k : ℕ → ℕ} {G : Finset Sym} {b : ℝ}
    (hG : ∀ᶠ r in atTop, PointGroup (spoked r (k r)) G)
    (hb : 0 ≤ b) (hk : Tendsto (fun r : ℕ => (k r : ℝ) / (r : ℝ)^2) atTop (𝓝 b)) :
    Tendsto (fun r => logRate (spoked r (k r)) G) atTop
      (𝓝 (((3+2*b)/(3+6*b)) * Real.log 2)) :=
  spoked_log_rate hG (spoked_ratios_quadratic k b hb hk)

/-- If the arms dominate the core, the general connected lower exponent is sharp. -/
theorem spoked_dominant_rate {k : ℕ → ℕ} {G : Finset Sym}
    (hG : ∀ᶠ r in atTop, PointGroup (spoked r (k r)) G)
    (hpos : ∀ᶠ r in atTop, 0 < k r)
    (hk : Tendsto (fun r : ℕ => (r : ℝ)^2 / (k r : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun r => logRate (spoked r (k r)) G) atTop (𝓝 (Real.log 2 / 3)) := by
  simpa only [one_div, inv_mul_eq_div] using
    spoked_log_rate hG (spoked_ratios_dominant k hpos hk)

private theorem all_spoked_C6 (k : ℕ → ℕ) :
    ∀ᶠ r in atTop, PointGroup (spoked r (k r)) cSix :=
  Eventually.of_forall fun r => cGroup (spoked_stableC r (k r))

private theorem all_spoked_D6 (k : ℕ → ℕ) :
    ∀ᶠ r in atTop, PointGroup (spoked r (k r)) dSix :=
  Eventually.of_forall fun r => dGroup (spoked_stableD r (k r))

/-- Explicit arm lengths realize both exponents on exactly the same patches. -/
theorem armSchedule_rates (ρ : ℝ) (hlo : 1/3 ≤ ρ) (hhi : ρ ≤ 1) :
    Tendsto (fun r => logRate (spoked r (armSchedule ρ r)) cSix) atTop (𝓝 (ρ * Real.log 2)) ∧
    Tendsto (fun r => logRate (spoked r (armSchedule ρ r)) dSix) atTop (𝓝 (ρ * Real.log 2)) :=
  ⟨spoked_log_rate (all_spoked_C6 _) (armSchedule_ratios ρ hlo hhi),
    spoked_log_rate (all_spoked_D6 _) (armSchedule_ratios ρ hlo hhi)⟩

/-- Same statement with the ordinary logarithm of the physical dimension. -/
theorem armSchedule_logs (ρ : ℝ) (hlo : 1/3 ≤ ρ) (hhi : ρ ≤ 1) :
    Tendsto (fun r => Real.log (dimD (spoked r (armSchedule ρ r)) cSix : ℝ) /
      ((spoked r (armSchedule ρ r)).card : ℝ)) atTop (𝓝 (ρ * Real.log 2)) ∧
    Tendsto (fun r => Real.log (dimD (spoked r (armSchedule ρ r)) dSix : ℝ) /
      ((spoked r (armSchedule ρ r)).card : ℝ)) atTop (𝓝 (ρ * Real.log 2)) := by
  obtain ⟨hC, hD⟩ := armSchedule_rates ρ hlo hhi
  exact ⟨spoked_log_of_logRate (all_spoked_C6 _) hC,
    spoked_log_of_logRate (all_spoked_D6 _) hD⟩

/-- Every rate in the closed interval is realized by a nested, exhaustive,
    connected family with the full triangular symmetry, simultaneously for
    the two choices of equivalence of local structures. -/
theorem spoked_realization (ρ : ℝ) (hlo : 1/3 ≤ ρ) (hhi : ρ ≤ 1) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Monotone (fun r => spoked r (k r)) ∧
      (∀ x : Site, ∃ r, ∀ t ≥ r, x ∈ spoked t (k t)) ∧
      (∀ r, ConnectedPatch (spoked r (k r)) ∧ PointGroup (spoked r (k r)) cSix ∧
        PointGroup (spoked r (k r)) dSix) ∧
      Tendsto (fun r => logRate (spoked r (k r)) cSix) atTop (𝓝 (ρ * Real.log 2)) ∧
      Tendsto (fun r => logRate (spoked r (k r)) dSix) atTop (𝓝 (ρ * Real.log 2)) := by
  have hm := armSchedule_mono ρ hlo hhi
  refine ⟨armSchedule ρ, hm, ?_, spoked_exhausts _, ?_, armSchedule_rates ρ hlo hhi⟩
  · exact fun _ _ h => spoked_mono h (hm h)
  · exact fun r => ⟨spoked_connected _ _, cGroup (spoked_stableC _ _),
      dGroup (spoked_stableD _ _)⟩

end LEL
