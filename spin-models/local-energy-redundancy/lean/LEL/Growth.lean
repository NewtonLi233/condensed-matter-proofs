import LEL.Lower
import LEL.Connected
import LEL.Sparse

/-!
# Scope of exponential growth

Nearest-neighbour connected centred clusters with the full rotational symmetry
have a uniform exponential lower bound. A single highly overlapping shift
improves the exponent. Point symmetry and nesting alone are insufficient.
-/
noncomputable section
namespace LEL
open Finset

theorem cGroup {S : Patch} (h : Stable S cSix) : PointGroup S cSix :=
  ⟨cSix_id,cSix_mul,h⟩

theorem dGroup {S : Patch} (h : Stable S dSix) : PointGroup S dSix :=
  ⟨dSix_id,dSix_mul,h⟩

theorem hexC (r : ℕ) : PointGroup (hex r) cSix := by
  apply cGroup
  intro g hg x
  rw [hex_mem,hex_mem]
  exact cSix_preserves g hg x r

theorem hexD (r : ℕ) : PointGroup (hex r) dSix := by
  apply dGroup
  intro g hg x
  rw [hex_mem,hex_mem]
  exact dSix_preserves g hg x r

theorem growth_connected {S : Patch} {G : Finset Sym}
    (H : PointGroup S G) (hc : ConnectedPatch S) (h1 : hex 1 ⊆ S) :
    2 ^ ((S.card - 1 + 2) / 3 - 2) ≤ dimD S G * G.card ∧ dimD S G ≤ 2 ^ S.card := by
  obtain ⟨v,hv,hm⟩ := hc.overlap
  have h0 : (0 : Site) ∈ S := h1 (by simp)
  refine ⟨le_trans ?_ (dimD_ge_overlap H h0 (h1 (mem_erase.mp hv).2) hv.ne_zero),dimD_le _ _⟩
  apply Nat.pow_le_pow_right (by decide)
  unfold overlap
  omega

theorem growth_no_isolates {S : Patch} {G : Finset Sym}
    (H : PointGroup S G) (h1 : hex 1 ⊆ S)
    (hne : ∀ x ∈ S, x ≠ 0 → ∃ v : Site, NN v ∧ x + v ∈ S) :
    2 ^ ((S.card - 1 + 5) / 6 - 2) ≤ dimD S G * G.card := by
  obtain ⟨v,hv,hm⟩ := neighbour_overlap hne
  have h0 : (0 : Site) ∈ S := h1 (by simp)
  refine le_trans ?_ (dimD_ge_overlap H h0 (h1 (mem_erase.mp hv).2) hv.ne_zero)
  apply Nat.pow_le_pow_right (by decide)
  unfold overlap
  omega

/-- Rotation-only version. Connectedness is equivalent to nearest-neighbour reachability. -/
theorem connected_C6 {S : Patch} (hs : Stable S cSix) (hc : ConnectedPatch S)
    (hz : 2 ≤ S.card) :
    2 ^ ((S.card - 1 + 2) / 3 - 2) ≤ dimD S cSix * 6 ∧ dimD S cSix ≤ 2 ^ S.card := by
  simpa only [cSix_card] using
    growth_connected (cGroup hs) hc (hc.contains_hex_one hz hs (Subset.refl _))

/-- Rotation-and-reflection version. -/
theorem connected_D6 {S : Patch} (hs : Stable S dSix) (hc : ConnectedPatch S)
    (hz : 2 ≤ S.card) :
    2 ^ ((S.card - 1 + 2) / 3 - 2) ≤ dimD S dSix * 12 ∧ dimD S dSix ≤ 2 ^ S.card := by
  simpa only [dSix_card] using
    growth_connected (dGroup hs) hc (hc.contains_hex_one hz hs cSix_subset_dSix)

theorem hex_bounds {r : ℕ} {G : Finset Sym} (H : PointGroup (hex r) G) (hr : 1 ≤ r) :
    2 ^ (3*r*r + r - 2) ≤ dimD (hex r) G * G.card ∧
    dimD (hex r) G ≤ (3*r*(r+1)+1)^2 * 2^(3*r*r+r) := by
  have h0 : (0 : Site) ∈ hex r := by simp
  have he : ((1,0) : Site) ∈ hex r := by rw [hex_mem]; simp; omega
  have lo := dimD_ge_overlap H h0 he (by decide)
  have hi := dimD_le_overlap (hex r) G (3*r*r+r) (hex_shift_le r)
  rw [overlap,hex_shift_card] at lo
  rw [hex_card] at hi
  exact ⟨lo,hi⟩

/-- A nested centred point-symmetric family with at most quadratic growth, for any G. -/
theorem sparse_bound (N : ℕ) (G : Finset Sym) :
    dimD (sparse N) G ≤ (6*N+1)^2 * 16 := by
  have h := dimD_le_overlap (sparse N) G 4 (sparse_shift_le N)
  rw [sparse_card] at h
  exact h

theorem sparse_contains (N : ℕ) (hN : 1 ≤ N) : hex 1 ⊆ sparse N := by
  refine Subset.trans ?_ (sparse_nested hN)
  intro x hx
  by_cases h : x = 0
  · rw [h]; exact sparse_zero _
  · rw [hex_mem] at hx
    exact mem_union_left _ ((sparseUnit_mem x).mpr ⟨h,hx⟩)

/-- Adding a finite set costs at most twice its size in any translation overlap. -/
theorem overlap_union (A B : Patch) (v : Site) :
    (overlap (A ∪ B) v).card ≤ (overlap A v).card + 2 * B.card := by
  have hsub : overlap (A ∪ B) v ⊆ (overlap A v ∪ B) ∪ shift B (-v) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    rcases mem_union.mp h1 with ha|hb
    · rcases mem_union.mp h2 with ha'|hb'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,ha'⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_,hb',by simp⟩)
    · exact mem_union_left _ (mem_union_right _ hb)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_union_le (overlap A v) B
  have h2 : (shift B (-v)).card ≤ B.card := card_image_le
  omega

/-- This nested family even exhausts every fixed neighbourhood. -/
def thin (r : ℕ) : Patch := sparse (r^4) ∪ hex r

theorem thin_large (r : ℕ) : 6*r^4+1 ≤ (thin r).card := by
  rw [← sparse_card]
  exact card_le_card subset_union_left

theorem thin_contains (r : ℕ) : hex r ⊆ thin r := subset_union_right

theorem thin_nested : Monotone thin := by
  intro r t h
  apply union_subset_union (sparse_nested (Nat.pow_le_pow_left h 4))
  intro x hx
  rw [hex_mem] at hx ⊢
  omega

theorem thin_exhausts (x : Site) : ∃ r, ∀ t ≥ r, x ∈ thin t := by
  refine ⟨x.1.natAbs + x.2.natAbs,fun t ht => thin_contains t ?_⟩
  rw [hex_mem]
  simp only [abs_le]
  omega

theorem thin_stableD (r : ℕ) : Stable (thin r) dSix := by
  intro g hg x
  simp only [thin,mem_union,sparse_stableD _ g hg x,(hexD r).stable _ hg x]

theorem thin_stableC (r : ℕ) : Stable (thin r) cSix :=
  fun g hg => thin_stableD r g (cSix_subset_dSix hg)

theorem thin_bound (r : ℕ) (G : Finset Sym) :
    dimD (thin r) G ≤ (thin r).card^2 * 2^(4 + 2*(3*r*(r+1)+1)) := by
  apply dimD_le_overlap
  intro v hv
  refine (overlap_union _ _ v).trans ?_
  rw [hex_card]
  exact Nat.add_le_add_right (sparse_shift_le _ _ hv) _

end LEL
