import LEL.CanonDefs

/-!
# Geometry shared by the six choices of canonical placement

Feasible translations are finite for every nonempty support. For a
symmetry with an invariant direction we maximize the second coordinate
first, then the first coordinate. For rotations the center determines
a placement, with rounding allowed by the integral strip boundaries.
-/

namespace LEL.Placement

open Finset

def Forward (d : Site) : Prop := 0 < d.2 ∨ (d.2 = 0 ∧ 0 < d.1)

theorem forwardE : Forward stepE := Or.inr ⟨rfl, by decide⟩
theorem forwardF : Forward stepF := Or.inl (by decide)
theorem forwardFE : Forward (stepF - stepE) := Or.inl (by decide)

theorem shift_nonempty {A : Patch} (ha : A.Nonempty) (w : Site) :
    (shift A w).Nonempty := ha.image _

/-- Reduce uniqueness to checking pairs in forward lexicographic order. -/
theorem canonical_from_forward {r : ℕ} {g : Sym} {Q : Patch → Prop}
    (place : ∀ A : Patch, A.Nonempty → A ⊆ hex r →
      ∀ t : Site, A.image g = shift A t → ∃ w : Site, fits r A w ∧ Q (shift A w))
    (block : ∀ B : Patch, B.Nonempty → B ⊆ hex r → Q B →
      ∀ v : Site, fits r B v → Q (shift B v) → ¬ Forward v) : Canonical r g Q := by
  intro A ha hA hg
  obtain ⟨t, ht⟩ := hg.symm
  obtain ⟨w, hw, hq⟩ := place A ha hA t ht.symm
  have hb : Translates A (shift A w) := ⟨w, rfl⟩
  refine ⟨shift A w, ⟨hb, hw, hq⟩, ?_⟩
  rintro C ⟨hc, hC, hq'⟩
  obtain ⟨v, rfl⟩ := hb.symm.trans hc
  have h1 := block _ (shift_nonempty ha w) hw hq v hC hq'
  have h2 : ¬ Forward (-v) := by
    apply block _ (shift_nonempty (shift_nonempty ha w) v) hC hq' (-v)
    · rw [fits, shift_add, add_neg_cancel, shift_zero]
      exact hw
    · rwa [shift_add, add_neg_cancel, shift_zero]
  have he : v = 0 := by
    change v = (0, 0)
    simp only [Forward, Prod.fst_neg, Prod.snd_neg, Prod.ext_iff] at h1 h2 ⊢
    omega
  rw [he, shift_zero]

/-- Maximize among all feasible placements satisfying a preliminary predicate. -/
theorem maximal {r : ℕ} {A : Patch} (ha : A.Nonempty) (P : Patch → Prop)
    (h : ∃ w : Site, fits r A w ∧ P (shift A w)) :
    ∃ w : Site, fits r A w ∧ P (shift A w) ∧
      ∀ v : Site, Forward v → fits r (shift A w) v → ¬ P (shift (shift A w) v) := by
  classical
  obtain ⟨x, hx⟩ := ha
  let W : Patch := ((hex r).image (fun y => y - x)).filter
    (fun w => fits r A w ∧ P (shift A w))
  have hmem (w : Site) : w ∈ W ↔ fits r A w ∧ P (shift A w) := by
    refine ⟨fun hm => (mem_filter.mp hm).2, fun hw => mem_filter.mpr ⟨?_, hw⟩⟩
    refine mem_image.mpr ⟨x + w, (fits_iff r A w).mp hw.1 x hx, ?_⟩
    rw [add_sub_cancel_left]
  obtain ⟨w₀, hw₀⟩ := h
  obtain ⟨u, hu, hmaxY⟩ := exists_max_image W Prod.snd ⟨w₀, (hmem _).mpr hw₀⟩
  let V := W.filter (fun w => w.2 = u.2)
  have hv : u ∈ V := mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨w, hw, hmaxX⟩ := exists_max_image V Prod.fst ⟨u, hv⟩
  obtain ⟨hw', hy⟩ := mem_filter.mp hw
  obtain ⟨hfit, hp⟩ := (hmem _).mp hw'
  refine ⟨w, hfit, hp, ?_⟩
  intro v hf hfit' hp'
  rw [fits_shift_iff] at hfit'
  rw [shift_add] at hp'
  have hplus := (hmem _).mpr ⟨hfit', hp'⟩
  have hY := hmaxY _ hplus
  rw [Prod.snd_add] at hY
  unfold Forward at hf
  have hX := hmaxX (w + v) (mem_filter.mpr ⟨hplus, by rw [Prod.snd_add]; omega⟩)
  rw [Prod.fst_add] at hX
  omega

/-- A symmetry of an embedded support gives another feasible translation. -/
theorem offset_fits {r : ℕ} {A : Patch} {g : Sym} {t : Site}
    (hA : A ⊆ hex r) (hg : g ∈ dSix) (ht : A.image g = shift A t) :
    fits r A t := by
  rw [fits, ← ht]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [hex_mem, dSix_preserves g hg, ← hex_mem]
  exact hA hx

theorem offset_comp {A : Patch} {g h : Sym} {t u : Site}
    (ht : A.image g = shift A t) (hu : A.image h = shift A u) :
    A.image (g.trans h) = shift A (u + h t) := by
  have hcomp : A.image (g.trans h) = (A.image g).image h := by
    rw [image_image]
    rfl
  rw [hcomp, ht, image_shift, hu, shift_add]

theorem offset_involution {A : Patch} {g : Sym} {t : Site}
    (ha : A.Nonempty) (ht : A.image g = shift A t)
    (hg : ∀ x : Site, g (g x) = x) : t + g t = 0 := by
  have hh : g.trans g = AddEquiv.refl Site := AddEquiv.ext hg
  apply shift_inj ha
  rw [← offset_comp ht ht, hh, shift_zero]
  exact image_id

/-- A half-integral average may be rounded in either direction provided
    the rounding error in each of the three strip coordinates is at most 1/2. -/
theorem fits_half {r : ℕ} {A : Patch} {t : Site} (hA : A ⊆ hex r)
    (ht : fits r A t) (w : Site)
    (hx : |2 * w.1 - t.1| ≤ 1) (hy : |2 * w.2 - t.2| ≤ 1)
    (hz : |2 * (w.1 + w.2) - (t.1 + t.2)| ≤ 1) : fits r A w := by
  rw [fits_iff] at ht ⊢
  intro x h
  have h0 := hA h
  have h1 := ht x h
  simp only [hex_mem_bounds, Prod.fst_add, Prod.snd_add, abs_le] at h0 h1 hx hy hz ⊢
  omega

/-- The threefold version allows a rounding error of at most 2/3. -/
theorem fits_third {r : ℕ} {A : Patch} {t u : Site} (hA : A ⊆ hex r)
    (ht : fits r A t) (hu : fits r A u) (w : Site)
    (hx : |3 * w.1 - t.1 - u.1| ≤ 2) (hy : |3 * w.2 - t.2 - u.2| ≤ 2)
    (hz : |3 * (w.1 + w.2) - (t.1 + t.2) - (u.1 + u.2)| ≤ 2) : fits r A w := by
  rw [fits_iff] at ht hu ⊢
  intro x h
  have h0 := hA h
  have h1 := ht x h
  have h2 := hu x h
  simp only [hex_mem_bounds, Prod.fst_add, Prod.snd_add, abs_le] at h0 h1 h2 hx hy hz ⊢
  omega

/-- An admissible shift that advances both `x` and `x+y` admits the unit east step. -/
theorem fits_E {r : ℕ} {A : Patch} {v : Site} (hA : A ⊆ hex r)
    (hv : fits r A v) (hx : 0 < v.1) (hz : 0 < v.1 + v.2) : fits r A stepE := by
  rw [fits_iff] at hv ⊢
  intro x h
  have h0 := hA h
  have h1 := hv x h
  simp only [stepE, hex_mem_bounds, Prod.fst_add, Prod.snd_add] at h0 h1 ⊢
  omega

theorem fits_F {r : ℕ} {A : Patch} {v : Site} (hA : A ⊆ hex r)
    (hv : fits r A v) (hy : 0 < v.2) (hz : 0 < v.1 + v.2) : fits r A stepF := by
  rw [fits_iff] at hv ⊢
  intro x h
  have h0 := hA h
  have h1 := hv x h
  simp only [stepF, hex_mem_bounds, Prod.fst_add, Prod.snd_add] at h0 h1 ⊢
  omega

theorem fits_FE {r : ℕ} {A : Patch} {v : Site} (hA : A ⊆ hex r)
    (hv : fits r A v) (hx : v.1 < 0) (hy : 0 < v.2) : fits r A (stepF - stepE) := by
  rw [fits_iff] at hv ⊢
  intro x h
  have h0 := hA h
  have h1 := hv x h
  simp only [stepE, stepF, hex_mem_bounds, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at h0 h1 ⊢
  omega

end LEL.Placement
