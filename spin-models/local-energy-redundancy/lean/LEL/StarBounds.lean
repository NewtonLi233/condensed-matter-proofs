import LEL.StarCross
import LEL.StarGeometry

/-!
# Translation-overlap bounds for spoked hexagons

Along the horizontal axis the two outer arms add exactly `2k`
horizontal bonds outside the core. For the uniform upper estimate,
the two cross terms are bounded by the sizes of three line sections.
-/

namespace LEL
open Finset

private def armStarts (r : ℕ) : Patch :=
  (Ico (-(r : ℤ)) r).image (fun t => (t, 0))

private theorem armStarts_card (r : ℕ) : (armStarts r).card = 2*r := by
  have hinj : Function.Injective (fun t : ℤ => (t, (0 : ℤ))) :=
    fun _ _ h => (Prod.mk.inj h).1
  rw [armStarts, card_image_of_injective _ hinj, Int.card_Ico]
  omega

private theorem armStarts_mem (r : ℕ) (x : Site) :
    x ∈ armStarts r ↔ -(r : ℤ) ≤ x.1 ∧ x.1 < (r : ℤ) ∧ x.2 = 0 := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact mem_image.mpr ⟨x.1, mem_Ico.mpr ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

private theorem armStarts_sub (r : ℕ) : armStarts r ⊆ overlap (star r) (1, 0) := by
  intro x hx
  rw [armStarts_mem] at hx
  simp only [overlap, mem_filter, star_mem, hex_mem_bounds, Prod.fst_add, Prod.snd_add]
  omega

theorem star_lower (r : ℕ) : 2*r ≤ (overlap (star r) (1, 0)).card := by
  rw [← armStarts_card]
  exact card_le_card (armStarts_sub r)

private theorem overlap_mono' {A B : Patch} (h : A ⊆ B) (v : Site) :
    overlap A v ⊆ overlap B v := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h h1, h h2⟩

theorem spoked_lower_strong (r k : ℕ) :
    3*r*r+r+2*k ≤ (overlap (spoked r k) (1, 0)).card := by
  have hsub : overlap (hex r) (1, 0) ∪ armStarts (r+k) ⊆ overlap (spoked r k) (1, 0) :=
    union_subset (overlap_mono' (spoked_contains r k) _)
      ((armStarts_sub _).trans (overlap_mono' (spoked_contains_star r k) _))
  have hcommon : overlap (hex r) (1, 0) ∩ armStarts (r+k) = armStarts r := by
    ext x
    simp only [mem_inter, armStarts_mem, overlap, mem_filter, hex_mem_bounds,
      Prod.fst_add, Prod.snd_add]
    omega
  refine le_trans ?_ (card_le_card hsub)
  rw [card_union, hcommon, armStarts_card, armStarts_card, overlap, hex_shift_card]
  omega

theorem spoked_lower (r k : ℕ) : 3*r*r+2*k ≤ (overlap (spoked r k) (1, 0)).card :=
  le_trans (by omega) (spoked_lower_strong r k)

theorem spoked_upper_strong (r k : ℕ) (v : Site) (hv : v ≠ 0) :
    (overlap (spoked r k) v).card ≤ 3*r*r+15*r+2*k+13 := by
  refine (overlap_union_four (hex r) (star (r+k)) v).trans ?_
  have hh : (overlap (hex r) v).card ≤ 3*r*r+r := hex_shift_le r v hv
  have hs := star_upper (r+k) v hv
  have h₁ := hex_star_cross r (r+k) v
  have h₂ := star_hex_cross (r+k) r v
  omega

theorem spoked_upper (r k : ℕ) (v : Site) (hv : v ≠ 0) :
    (overlap (spoked r k) v).card ≤ 3*r*r+17*r+2*k+14 :=
  (spoked_upper_strong r k v hv).trans (by omega)

end LEL
