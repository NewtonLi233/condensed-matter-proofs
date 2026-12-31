import LEL.SpectrumBounds
import LEL.Realization
import LEL.StarRate
import LEL.Dilute

/-!
# Classification of the attainable growth exponents

Both intervals are sharp even under nesting and exhaustion. Each witness
family is common to the two symmetry conventions. The unrestricted upper
bounds apply to either convention independently.
-/
noncomputable section
namespace LEL
open Filter Topology Finset

/-- Requiring centered nearest-neighbor connectedness selects [1/3,1]. -/
theorem connected_spectrum (ρ : ℝ) :
    (∃ S : ℕ → Patch, JointRate S ρ ∧ (∀ i, ConnectedPatch (S i))) ↔
    1/3 ≤ ρ ∧ ρ ≤ 1 := by
  constructor
  · rintro ⟨S,⟨h,hs,_,hD⟩,hc⟩
    exact possible_connected_rate h.2.2 cSix_subset_dSix
      (Eventually.of_forall fun i => ⟨dGroup (hs i),hc i⟩) hD
  · rintro ⟨hlo,hhi⟩
    obtain ⟨k,_,hm,_,hs,hC,hD⟩ := spoked_realization ρ hlo hhi
    exact ⟨fun r => spoked r (k r),
      ⟨exhaustive_core hm (fun i => spoked_contains i (k i)),fun i => (hs i).2.2.stable,hC,hD⟩,
      fun i => (hs i).1⟩

/-- With no connectedness requirement, the exact interval is [0,1].
The witness clusters contain the origin even at the first step. -/
theorem unrestricted_spectrum (ρ : ℝ) :
    (∃ S : ℕ → Patch, JointRate S ρ ∧ (∀ i, (0 : Site) ∈ S i)) ↔
    0 ≤ ρ ∧ ρ ≤ 1 := by
  constructor
  · rintro ⟨S,⟨h,hs,_,hD⟩,_⟩
    exact possible_rate h.2.2 (Eventually.of_forall fun i => dGroup (hs i)) hD
  · rintro ⟨hlo,hhi⟩
    obtain ⟨hm,hc,_,_,hs,_,hD,hC⟩ := dilute_realization ρ hlo hhi
    exact ⟨diluteFamily ρ,
      ⟨exhaustive_core hm hc,fun i => (hs i).stable,hC,hD⟩,fun i => hc i (by simp)⟩

/-- The same sharp endpoints hold if only one of the two conventions is required. -/
theorem one_group_connected_spectrum (G : Finset Sym) (hG : G = cSix ∨ G = dSix) (ρ : ℝ) :
    (∃ S : ℕ → Patch, Exhaustion S ∧ (∀ i, PointGroup (S i) G ∧ ConnectedPatch (S i)) ∧
      HasRate S G ρ) ↔ 1/3 ≤ ρ ∧ ρ ≤ 1 := by
  constructor
  · rintro ⟨S,h,hc,hr⟩
    have sub : cSix ⊆ G := hG.elim (fun e => e.symm ▸ Subset.refl _) (fun e =>
      e.symm ▸ cSix_subset_dSix)
    exact possible_connected_rate h.2.2 sub (Eventually.of_forall hc) hr
  · intro hh
    obtain ⟨S,⟨h,hs,hC,hD⟩,hc⟩ := (connected_spectrum ρ).mpr hh
    rcases hG with rfl|rfl
    · exact ⟨S,h,fun i => ⟨cGroup (fun g hg => hs i g (cSix_subset_dSix hg)),hc i⟩,hC⟩
    · exact ⟨S,h,fun i => ⟨dGroup (hs i),hc i⟩,hD⟩

theorem one_group_unrestricted_spectrum (G : Finset Sym) (hG : G = cSix ∨ G = dSix) (ρ : ℝ) :
    (∃ S : ℕ → Patch, Exhaustion S ∧ (∀ i, PointGroup (S i) G ∧ (0 : Site) ∈ S i) ∧
      HasRate S G ρ) ↔ 0 ≤ ρ ∧ ρ ≤ 1 := by
  constructor
  · rintro ⟨S,h,hc,hr⟩
    exact possible_rate h.2.2 (Eventually.of_forall fun i => (hc i).1) hr
  · intro hh
    obtain ⟨S,⟨h,hs,hC,hD⟩,hc⟩ := (unrestricted_spectrum ρ).mpr hh
    rcases hG with rfl|rfl
    · exact ⟨S,h,fun i => ⟨cGroup (fun g hg => hs i g (cSix_subset_dSix hg)),hc i⟩,hC⟩
    · exact ⟨S,h,fun i => ⟨dGroup (hs i),hc i⟩,hD⟩

end LEL
