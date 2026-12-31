import LEL.DiluteFamily
import LEL.StarGeometry
import LEL.StarCross

/-!
# All exponents from zero to log 2 without a connectivity requirement

The same strictly nested and exhaustive sequence realizes a prescribed
exponent with either of the triangular lattice point groups. A hexagonal
core supplies the extensive part of the largest overlap. The isolated
sites change the area but affect the maximal overlap by only O(r).
-/

noncomputable section
namespace LEL
open Finset Filter Topology

/-- At most the three axes of the core can be counted twice. -/
theorem dilute_card_lower (r k : ℕ) :
    3*r*(r+1)+1+6*k ≤ (dilute r k).card + 6*r := by
  have h := card_union_add_card_inter (hex r) (sparse k)
  have hi := card_le_card (dilute_core_inter r k)
  rw [star_card] at hi
  rw [hex_card, sparse_card] at h
  unfold dilute
  omega

/-- Each nonzero shift has at most the core area plus a linear error.
    The estimate is uniform in the number and outer radius of the shells. -/
theorem dilute_overlap_upper (r k : ℕ) (v : Site) (hv : v ≠ 0) :
    (overlap (dilute r k) v).card ≤ 3*r*r + 9*r + 8 := by
  have h := (card_le_card (dilute_overlap_cover r k v)).trans (card_union_le _ _)
  have hu := card_union_le (hex r) ((star (5^k)).filter (fun x => x + v ∈ hex r))
  have hx := star_hex_cross (5^k) r v
  have hs : (overlap (sparse k) v).card ≤ 4 := sparse_shift_le k v hv
  refine h.trans ((Nat.add_le_add (hu.trans (Nat.add_le_add_left hx _)) hs).trans ?_)
  rw [hex_card, Nat.mul_add, Nat.mul_one]
  omega

/-- Core radius squared is the natural scale for the number of sites. -/
theorem dilute_area_limit {k : ℕ → ℕ} {a : ℝ}
    (hk : Tendsto (fun r : ℕ => (k r : ℝ) / (r : ℝ)^2) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => ((dilute r (k r)).card : ℝ) / (r : ℝ)^2)
      atTop (𝓝 (3+6*a)) :=
  DiluteScale.full_card hk (fun r => dilute_card_lower r (k r))

/-- The exponent formula holds for every shell schedule with a finite
    limiting ratio to the squared core radius. -/
theorem dilute_log_rate {k : ℕ → ℕ} {a : ℝ} {G : Finset Sym} (ha : 0 ≤ a)
    (hk : Tendsto (fun r : ℕ => (k r : ℝ) / (r : ℝ)^2) atTop (𝓝 a))
    (hG : ∀ r, PointGroup (dilute r (k r)) G) :
    Tendsto (fun r => logRate (dilute r (k r)) G) atTop (𝓝 (3 / (3+6*a) * Real.log 2)) :=
  DiluteScale.rate ha (dilute_area_limit hk) (fun r => dilute_overlap_upper r (k r)) hG

theorem diluteFamily_log_rate {G : Finset Sym} (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hG : ∀ r, PointGroup (diluteFamily ρ r) G) :
    Tendsto (fun r => logRate (diluteFamily ρ r) G) atTop (𝓝 (ρ * Real.log 2)) := by
  rcases h₀.eq_or_lt with e | h
  · rw [← e, diluteFamily_zero, zero_mul]
    exact thin_log_rate G
  · have ha := shellWeight_nonneg ρ h.le h₁
    have hk : Tendsto (fun r : ℕ => (shellSchedule ρ r : ℝ) / (r : ℝ)^2) atTop
        (𝓝 (shellWeight ρ)) := by
      rw [shellSchedule_pos h]
      exact quadFloor_ratio _ ha
    have H := dilute_log_rate ha hk hG
    rw [shellWeight_ratio ρ h h₁] at H
    exact H

/-- One explicit family realizes each prescribed rate in both symmetry conventions. -/
theorem dilute_realization (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    Monotone (diluteFamily ρ) ∧
    (∀ r, hex r ⊆ diluteFamily ρ r) ∧
    (∀ x : Site, ∃ N : ℕ, ∀ r ≥ N, x ∈ diluteFamily ρ r) ∧
    Tendsto (fun r => (diluteFamily ρ r).card) atTop atTop ∧
    (∀ r, PointGroup (diluteFamily ρ r) dSix) ∧
    (∀ r, PointGroup (diluteFamily ρ r) cSix) ∧
    Tendsto (fun r => logRate (diluteFamily ρ r) dSix) atTop (𝓝 (ρ * Real.log 2)) ∧
    Tendsto (fun r => logRate (diluteFamily ρ r) cSix) atTop (𝓝 (ρ * Real.log 2)) :=
  ⟨(diluteFamily_strict ρ h₀ h₁).monotone, diluteFamily_contains ρ,
    diluteFamily_exhausts ρ, diluteFamily_card_tendsto ρ, diluteFamily_D ρ,
    diluteFamily_C ρ, diluteFamily_log_rate ρ h₀ h₁ (diluteFamily_D ρ),
    diluteFamily_log_rate ρ h₀ h₁ (diluteFamily_C ρ)⟩

end LEL
