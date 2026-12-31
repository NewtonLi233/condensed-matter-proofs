import LEL.PairWitness
import LEL.Criterion

/-!
# Effective overlap from sites and pairs only

The search ranges over translations in the difference set, at most
two sites in the overlap, and the given finite list of symmetries.
No enumeration of subsets of an overlap is needed.
-/

namespace LEL
open Finset Filter Topology

/-- A pair with repeated coordinates represents a singleton. -/
def pairDirs (S : Patch) (G : Finset Sym) : Patch :=
  (directions S).filter (fun v =>
    ∃ p ∈ overlap S v, ∃ q ∈ overlap S v,
      ∀ g ∈ G, ({p,q} : Patch).image g ≠ shift {p,q} v)

/-- Largest overlap distinguished by a pair, or zero if there is none. -/
def pairMaxOverlap (S : Patch) (G : Finset Sym) : ℕ :=
  (pairDirs S G).sup (fun v => (overlap S v).card)

section Patch

variable {S : Patch} {G : Finset Sym}

theorem pairDirs_eq (H : PointGroup S G) : pairDirs S G = goodDirs S G := by
  ext v
  simp only [pairDirs, goodDirs, mem_filter, distinguishes_pair_iff H]

theorem pairMaxOverlap_eq (H : PointGroup S G) : pairMaxOverlap S G = maxOverlap S G := by
  rw [pairMaxOverlap, pairDirs_eq H, maxOverlap]

theorem positive_iff_pair (H : PointGroup S G) :
    0 < dimD S G ↔ (pairDirs S G).Nonempty := by
  rw [pairDirs_eq H, positive_iff_good H]

/-- Finite bounds in terms of the pair search alone. -/
theorem pair_overlap_bounds (H : PointGroup S G) :
    2^(pairMaxOverlap S G - 2*G.card) ≤ (dimD S G + 1) * G.card ∧
    dimD S G ≤ S.card^2 * 2^(pairMaxOverlap S G) := by
  rw [pairMaxOverlap_eq H]
  exact ⟨lower_effective H, upper_effective H⟩

end Patch

variable {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym}

/-- A vanishing discrepancy even without convergence of the overlap fraction. -/
theorem pair_overlap_rate_error (hz : Tendsto (fun i => (S i).card) l atTop)
    (hG : ∀ᶠ i in l, PointGroup (S i) G) :
    Tendsto (fun i => logRate (S i) G -
      ((pairMaxOverlap (S i) G : ℝ) / ((S i).card : ℝ)) * Real.log 2) l (𝓝 0) := by
  refine (overlap_rate_error hz hG).congr' ?_
  filter_upwards [hG] with i hi
  rw [pairMaxOverlap_eq hi]

/-- The displacement exponent converges exactly when the largest pair-distinguished
    overlap fraction does, with the stated conversion factor. -/
theorem pair_overlap_rate_iff (hz : Tendsto (fun i => (S i).card) l atTop)
    (hG : ∀ᶠ i in l, PointGroup (S i) G) (ρ : ℝ) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (ρ * Real.log 2)) ↔
    Tendsto (fun i => (pairMaxOverlap (S i) G : ℝ) / ((S i).card : ℝ)) l (𝓝 ρ) := by
  rw [overlap_rate_iff hz hG ρ]
  apply tendsto_congr'
  filter_upwards [hG] with i hi
  rw [pairMaxOverlap_eq hi]

end LEL
