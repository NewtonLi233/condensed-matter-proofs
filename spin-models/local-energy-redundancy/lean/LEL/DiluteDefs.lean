import LEL.StarDefs

/-!
# Adding separated shells to a hexagonal core

The patch contains the full ball of radius r and six sites at each of
k scales 1, 5, ..., 5^(k-1). Sites in the intersection are counted once.
-/

namespace LEL
open Finset

def dilute (r k : ℕ) : Patch := hex r ∪ sparse k

theorem dilute_contains (r k : ℕ) : hex r ⊆ dilute r k := subset_union_left

theorem dilute_zero (r k : ℕ) : (0 : Site) ∈ dilute r k := dilute_contains r k (by simp)

theorem dilute_e (r k : ℕ) (hr : 1 ≤ r) : ((1,0) : Site) ∈ dilute r k :=
  dilute_contains r k (star_subset_hex r (star_e r hr))

theorem dilute_stableD (r k : ℕ) : Stable (dilute r k) dSix := by
  intro g hg x
  simp only [dilute, mem_union, sparse_stableD _ g hg x, (hexD r).stable _ hg x]

theorem dilute_stableC (r k : ℕ) : Stable (dilute r k) cSix :=
  fun g hg => dilute_stableD r k g (cSix_subset_dSix hg)

theorem dilute_nested {k : ℕ → ℕ} (hk : Monotone k) :
    Monotone (fun r => dilute r (k r)) := by
  intro r t hr
  apply union_subset_union _ (sparse_nested (hk hr))
  intro x hx
  rw [hex_mem] at hx ⊢
  omega

theorem dilute_exhausts (k : ℕ → ℕ) (x : Site) :
    ∃ N : ℕ, ∀ r ≥ N, x ∈ dilute r (k r) := by
  refine ⟨x.1.natAbs + x.2.natAbs, fun r hr => dilute_contains r (k r) ?_⟩
  rw [hex_mem_bounds]
  omega

/-- All sparse sites lie on the three axes, even at the largest scale. -/
theorem sparse_subset_star (k : ℕ) : sparse k ⊆ star (5^k) := by
  induction k with
  | zero =>
    rw [sparse]
    exact singleton_subset_iff.mpr (star_zero _)
  | succ k ih =>
    intro x hx
    rw [sparse] at hx
    rcases mem_union.mp hx with hu | hs
    · have hpos : 1 ≤ 5^(k+1) := Nat.one_le_pow _ _ (by decide)
      simp only [sparseUnit, mem_insert, mem_singleton, Prod.ext_iff] at hu
      rw [star_mem, hex_mem_bounds]
      omega
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      have h := ih hp
      change (5 * p.1, 5 * p.2) ∈ star (5^(k+1))
      rw [star_mem, hex_mem_bounds] at h
      rw [star_mem, hex_mem_bounds, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      omega

theorem dilute_core_inter (r k : ℕ) : hex r ∩ sparse k ⊆ star r := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
  exact (star_mem _ _).mpr ⟨h₁, ((star_mem _ _).mp (sparse_subset_star k h₂)).2⟩

/-- All horizontal bonds of the core survive in the larger patch. -/
theorem dilute_overlap_lower (r k : ℕ) :
    3*r*r+r ≤ (overlap (dilute r k) (1,0)).card := by
  rw [← hex_shift_card]
  apply card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨dilute_contains r k h₁, dilute_contains r k h₂⟩

theorem dilute_card_ge (r k : ℕ) : 3*r*(r+1)+1 ≤ (dilute r k).card := by
  rw [← hex_card]
  exact card_le_card (dilute_contains r k)

/-- The origin belongs to both pieces, including when r or k is zero. -/
theorem dilute_card_le (r k : ℕ) : (dilute r k).card ≤ 3*r*(r+1)+1+6*k := by
  have h := card_union_add_card_inter (hex r) (sparse k)
  have hn : (hex r ∩ sparse k).Nonempty :=
    ⟨0, mem_inter.mpr ⟨by simp, sparse_zero k⟩⟩
  have hp := card_pos.mpr hn
  rw [hex_card, sparse_card] at h
  unfold dilute
  omega

/-- Only one cross term is needed. Count every start in the core, then
    the sparse starts which end in the core or on a sparse shell. -/
theorem dilute_overlap_cover (r k : ℕ) (v : Site) :
    overlap (dilute r k) v ⊆
      hex r ∪ ((star (5^k)).filter (fun x => x + v ∈ hex r)) ∪ overlap (sparse k) v := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  rcases mem_union.mp h₁ with h | h
  · exact mem_union_left _ (mem_union_left _ h)
  · rcases mem_union.mp h₂ with he | he
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨sparse_subset_star k h,he⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h,he⟩)

end LEL
