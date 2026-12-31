import LEL.StarBounds

/-!
# Nearest-neighbour connectivity of stars and spoked hexagons

Step toward the center along the occupied axis. Each step remains in the
star and decreases the required radius by one.
-/

namespace LEL
open Finset

private theorem star_predecessor {r : ℕ} {x : Site} (hx : x ∈ star (r+1)) (hn : x ≠ 0) :
    ∃ v : Site, NN v ∧ x - v ∈ star r := by
  have he : NN (1, 0) := by unfold NN; rw [mem_erase, hex_mem]; decide
  have hf : NN (0, 1) := by unfold NN; rw [mem_erase, hex_mem]; decide
  have hd : NN (1, -1) := by unfold NN; rw [mem_erase, hex_mem]; decide
  rw [star_mem, hex_mem_bounds] at hx
  change x ≠ (0, 0) at hn
  simp only [Ne, Prod.ext_iff] at hn
  have hcases : (0 < x.1 ∧ x.2 = 0) ∨ (x.1 < 0 ∧ x.2 = 0) ∨
      (0 < x.2 ∧ x.1 = 0) ∨ (x.2 < 0 ∧ x.1 = 0) ∨
      (0 < x.1 ∧ x.1 + x.2 = 0) ∨ (x.1 < 0 ∧ x.1 + x.2 = 0) := by omega
  rcases hcases with h | h | h | h | h | h
  · refine ⟨_, he, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, he.neg, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega
  · refine ⟨_, hf, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, hf.neg, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega
  · refine ⟨_, hd, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, hd.neg, ?_⟩
    simp only [star_mem, hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega

theorem star_connected (r : ℕ) : ConnectedPatch (star r) := by
  rw [connectedPatch_iff]
  refine ⟨star_zero r, ?_⟩
  induction r with
  | zero =>
    intro x hx
    have h := star_subset_hex _ hx
    rw [hex_mem_bounds] at h
    have he : x = (0, 0) := by
      simp only [Prod.ext_iff]
      omega
    rw [he]
    exact .origin (star_zero _)
  | succ r ih =>
    intro x hx
    by_cases hn : x = 0
    · rw [hn]
      exact .origin (star_zero _)
    obtain ⟨v, hv, hp⟩ := star_predecessor hx hn
    have hsub := star_mono (Nat.le_succ r)
    have hh := ((ih _ hp).mono hsub).step hv (by rw [sub_add_cancel]; exact hx)
    rwa [sub_add_cancel] at hh

theorem spoked_connected (r k : ℕ) : ConnectedPatch (spoked r k) := by
  rw [connectedPatch_iff]
  refine ⟨spoked_zero _ _, ?_⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (((connectedPatch_iff _).mp (hex_connected r)).2 x h).mono (spoked_contains _ _)
  · exact (((connectedPatch_iff _).mp (star_connected (r+k))).2 x h).mono
      (spoked_contains_star _ _)

end LEL
