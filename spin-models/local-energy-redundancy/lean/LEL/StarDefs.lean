import LEL.Growth

/-!
# Centered three-axis stars and hexagons with six radial arms

The core has radius `r`. Each arm extends for `k` additional nearest-neighbour
steps beyond the corresponding vertex of the core.
-/

namespace LEL

open Finset

def star (r : ℕ) : Patch :=
  (hex r).filter (fun x => x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0)

def spoked (r k : ℕ) : Patch := hex r ∪ star (r+k)

theorem star_mem (r : ℕ) (x : Site) :
    x ∈ star r ↔ x ∈ hex r ∧ (x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0) :=
  mem_filter

theorem star_subset_hex (r : ℕ) : star r ⊆ hex r := filter_subset _ _

theorem spoked_contains (r k : ℕ) : hex r ⊆ spoked r k := subset_union_left

theorem spoked_contains_star (r k : ℕ) : star (r+k) ⊆ spoked r k := subset_union_right

theorem star_zero (r : ℕ) : (0 : Site) ∈ star r :=
  (star_mem r _).mpr ⟨by simp, Or.inl rfl⟩

theorem star_e (r : ℕ) (hr : 1 ≤ r) : ((1,0) : Site) ∈ star r := by
  refine (star_mem r _).mpr ⟨?_, Or.inr (Or.inl rfl)⟩
  simp only [hex_mem_bounds]
  omega

theorem spoked_zero (r k : ℕ) : (0 : Site) ∈ spoked r k :=
  spoked_contains_star r k (star_zero _)

theorem spoked_e (r k : ℕ) (hr : 1 ≤ r) : ((1,0) : Site) ∈ spoked r k :=
  spoked_contains_star r k (star_e _ (by omega))

end LEL
