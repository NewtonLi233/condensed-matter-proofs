import LEL.CanonTools

/-!
# Canonical supports for the three rotations

The quotient of the axial translation lattice by `(1-g)` has respectively
one, three and four classes. Explicit integral representatives allow the
center to be rounded without moving any spin outside the chosen hexagon.
-/

namespace LEL

open Placement

private theorem rotTwo (x : Site) : rotN 2 x = (-(x.1 + x.2), x.1) := by
  simp only [rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply, Prod.mk.injEq,
    true_and]
  omega

private theorem rotThree (x : Site) : rotN 3 x = (-x.1, -x.2) := by
  change rot60 (rotN 2 x) = _
  rw [rotTwo, rot60_apply]
  simp only [Prod.mk.injEq, true_and]
  omega

/-- A sixth turn has a unique centered integral placement. -/
theorem canonical_60 (r : ℕ) : Canonical r rot60 canon60 := by
  apply canonical_from_forward
  · intro A ha hA t ht
    have h60 : rot60 ∈ dSix := cSix_subset_dSix (rotN_mem_cSix 1)
    have hf := offset_fits hA (dSix_mul _ (dSix_mul _ h60 _ h60) _ h60)
      (offset_comp (offset_comp ht ht) ht)
    let w : Site := (-t.2, t.1 + t.2)
    refine ⟨w, fits_half hA hf w ?_ ?_ ?_, (shift_fixed_iff ha ht w).mpr ?_⟩
    all_goals
      simp only [w, rot60_apply, Prod.fst_add, Prod.snd_add, abs_le, Prod.ext_iff]
      omega
  · intro B hb _ hB v _ hq
    have ht : B.image rot60 = shift B 0 := hB.trans (shift_zero B).symm
    have h := (shift_fixed_iff hb ht v).mp hq
    simp only [zero_add, rot60_apply, Prod.ext_iff] at h
    unfold Forward
    omega

private theorem placed120 {A : Patch} {t : Site} (ha : A.Nonempty)
    (ht : A.image (rotN 2) = shift A t) (w : Site) :
    canon120 (shift A w) ↔
      t + rotN 2 w = w ∨ t + rotN 2 w = w + stepE ∨ t + rotN 2 w = w + -stepE := by
  rw [canon120, shift_fixed_iff ha ht, shift_image_iff ha ht, shift_image_iff ha ht]

/-- A third turn permits a vertex center or one of two triangle centers. -/
theorem canonical_120 (r : ℕ) : Canonical r (rotN 2) canon120 := by
  apply canonical_from_forward
  · intro A ha hA t ht
    have hg := cSix_subset_dSix (rotN_mem_cSix 2)
    have h1 := offset_fits hA hg ht
    have h2 := offset_fits hA (dSix_mul _ hg _ hg) (offset_comp ht ht)
    let p := (t.1 - t.2 + 1) / 3
    let w : Site := (p, p + t.2)
    refine ⟨w, fits_third hA h1 h2 w ?_ ?_ ?_, (placed120 ha ht w).mpr ?_⟩
    all_goals
      simp only [w, p, rotTwo, stepE, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, abs_le, Prod.ext_iff]
      omega
  · intro B hb _ hB v _ hq
    have hrep : ∃ t : Site, B.image (rotN 2) = shift B t ∧
        t.2 = 0 ∧ -1 ≤ t.1 ∧ t.1 ≤ 1 := by
      rcases hB with h | h | h
      · exact ⟨0, h.trans (shift_zero B).symm, by decide⟩
      · exact ⟨stepE, h, by decide⟩
      · exact ⟨-stepE, h, by decide⟩
    obtain ⟨t, ht, hy, hlo, hhi⟩ := hrep
    rw [placed120 hb ht] at hq
    simp only [rotTwo, stepE, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg] at hq
    unfold Forward
    omega

private theorem placed180 {A : Patch} {t : Site} (ha : A.Nonempty)
    (ht : A.image (rotN 3) = shift A t) (w : Site) :
    canon180 (shift A w) ↔
      t + rotN 3 w = w ∨ t + rotN 3 w = w + stepE ∨
      t + rotN 3 w = w + stepF ∨ t + rotN 3 w = w + (stepF - stepE) := by
  rw [canon180, shift_fixed_iff ha ht, shift_image_iff ha ht,
    shift_image_iff ha ht, shift_image_iff ha ht]

/-- A half turn permits a vertex center or one of three edge midpoints. -/
theorem canonical_180 (r : ℕ) : Canonical r (rotN 3) canon180 := by
  apply canonical_from_forward
  · intro A ha hA t ht
    have hf := offset_fits hA (cSix_subset_dSix (rotN_mem_cSix 3)) ht
    let w : Site := ((t.1 + t.2 % 2) / 2, t.2 / 2)
    refine ⟨w, fits_half hA hf w ?_ ?_ ?_, (placed180 ha ht w).mpr ?_⟩
    all_goals
      simp only [w, rotThree, stepE, stepF, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, abs_le, Prod.ext_iff]
      omega
  · intro B hb _ hB v _ hq
    have hrep : ∃ t : Site, B.image (rotN 3) = shift B t ∧
        ((t.2 = 0 ∧ 0 ≤ t.1 ∧ t.1 ≤ 1) ∨ (t.2 = 1 ∧ -1 ≤ t.1 ∧ t.1 ≤ 0)) := by
      rcases hB with h | h | h | h
      · exact ⟨0, h.trans (shift_zero B).symm, by decide⟩
      · exact ⟨stepE, h, by decide⟩
      · exact ⟨stepF, h, by decide⟩
      · exact ⟨stepF - stepE, h, by decide⟩
    obtain ⟨t, ht, hr⟩ := hrep
    rw [placed180 hb ht] at hq
    simp only [rotThree, stepE, stepF, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at hq
    unfold Forward
    omega

end LEL
