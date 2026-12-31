import LEL.StarDefs

/-!
# Sizes, nesting and point symmetry of stars and spoked hexagons
-/

namespace LEL
open Finset

theorem star_card (r : ℕ) : (star r).card = 6*r+1 := by
  let X := (hex r).filter (fun x => x.1 = 0)
  let Y := (hex r).filter (fun x => x.2 = 0)
  let Z := (hex r).filter (fun x => x.1 + x.2 = 0)
  have hseg : (Icc (-(r : ℤ)) r).card = 2*r+1 := by rw [Int.card_Icc]; omega
  have hX : X.card = 2*r+1 := by
    rw [← hseg]
    refine card_nbij' Prod.snd (fun t => (0,t)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [X, mem_filter, hex_mem_bounds, mem_Icc] at hx ⊢
      omega
    · intro x hx
      simp only [X, mem_filter, hex_mem_bounds, mem_Icc, and_true] at hx ⊢
      omega
    · intro x hx
      exact Prod.ext (mem_filter.mp hx).2.symm rfl
    · exact fun _ _ => rfl
  have hY : Y.card = 2*r+1 := by
    rw [← hseg]
    refine card_nbij' Prod.fst (fun t => (t,0)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Y, mem_filter, hex_mem_bounds, mem_Icc] at hx ⊢
      omega
    · intro x hx
      simp only [Y, mem_filter, hex_mem_bounds, mem_Icc, and_true] at hx ⊢
      omega
    · intro x hx
      exact Prod.ext rfl (mem_filter.mp hx).2.symm
    · exact fun _ _ => rfl
  have hZ : Z.card = 2*r+1 := by
    rw [← hseg]
    refine card_nbij' Prod.fst (fun t => (t,-t)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Z, mem_filter, hex_mem_bounds, mem_Icc] at hx ⊢
      omega
    · intro x hx
      simp only [Z, mem_filter, hex_mem_bounds, mem_Icc] at hx ⊢
      omega
    · intro x hx
      have h := (mem_filter.mp hx).2
      exact Prod.ext rfl (show -x.1 = x.2 by omega)
    · exact fun _ _ => rfl
  have hyz : Y ∩ Z = {0} := by
    ext p
    simp only [Y, Z, mem_inter, mem_filter, hex_mem_bounds, mem_singleton,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    omega
  have hxyz : X ∩ (Y ∪ Z) = {0} := by
    ext p
    simp only [X, Y, Z, mem_inter, mem_union, mem_filter, hex_mem_bounds, mem_singleton,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    omega
  have he : star r = X ∪ (Y ∪ Z) := by rw [star, filter_or, filter_or]
  rw [he, card_union, card_union, hxyz, hyz, card_singleton, hX, hY, hZ]
  omega

theorem star_mono {r R : ℕ} (hr : r ≤ R) : star r ⊆ star R := by
  intro x hx
  rw [star_mem, hex_mem_bounds] at hx ⊢
  omega

theorem spoked_mono {r k R K : ℕ} (hr : r ≤ R) (hk : k ≤ K) :
    spoked r k ⊆ spoked R K := by
  refine union_subset_union ?_ (star_mono (Nat.add_le_add hr hk))
  intro x hx
  rw [hex_mem_bounds] at hx ⊢
  omega

theorem spoked_exhausts (k : ℕ → ℕ) (x : Site) :
    ∃ r, ∀ t ≥ r, x ∈ spoked t (k t) := by
  refine ⟨x.1.natAbs + x.2.natAbs, ?_⟩
  intro t ht
  apply spoked_contains
  rw [hex_mem_bounds]
  omega

theorem spoked_card (r k : ℕ) : (spoked r k).card = 3*r*(r+1)+1+6*k := by
  have common : hex r ∩ star (r+k) = star r := by
    ext x
    simp only [mem_inter, star_mem, hex_mem_bounds]
    omega
  rw [spoked, card_union, common, star_card, star_card, hex_card]
  omega

private def on_axis (x : Site) : Prop := x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0

private theorem on_axis_rot (x : Site) : on_axis (rot60 x) ↔ on_axis x := by
  simp only [on_axis, rot60_apply]
  omega

private theorem on_axis_swap (x : Site) : on_axis (axisSwap x) ↔ on_axis x := by
  simp only [on_axis, axisSwap_apply]
  omega

private theorem on_axis_cSix (g : Sym) (hg : g ∈ cSix) (x : Site) :
    on_axis (g x) ↔ on_axis x := by
  obtain ⟨n, -, rfl⟩ := mem_cSix.mp hg
  clear hg
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (on_axis_rot _).trans ih

theorem star_stableD (r : ℕ) : Stable (star r) dSix := by
  intro g hg x
  rw [star_mem, star_mem, (hexD r).stable g hg]
  apply and_congr_right'
  change on_axis (g x) ↔ on_axis x
  rcases mem_dSix.mp hg with h | ⟨a, ha, rfl⟩
  · exact on_axis_cSix _ h x
  · exact (on_axis_swap (a x)).trans (on_axis_cSix _ ha x)

theorem star_stableC (r : ℕ) : Stable (star r) cSix :=
  fun g hg => star_stableD r g (cSix_subset_dSix hg)

theorem spoked_stableD (r k : ℕ) : Stable (spoked r k) dSix := by
  intro g hg x
  simp only [spoked, mem_union, (hexD r).stable g hg x, star_stableD _ g hg x]

theorem spoked_stableC (r k : ℕ) : Stable (spoked r k) cSix :=
  fun g hg => spoked_stableD r k g (cSix_subset_dSix hg)

end LEL
