import LEL.ExponentBasic
import LEL.FreeAnchor

/-!
# Full growth without a distinguished central site

One nonzero translation with a vanishing relative boundary suffices.
In particular the conclusion holds on arbitrary Følner families with a
fixed finite symmetry group. No nesting or connectivity is required.
-/

noncomputable section
namespace LEL
open Filter Topology Finset RateBounds

variable {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym}

private theorem deficit_ratio {z m : ι → ℕ}
    (hz : Tendsto z l atTop) (hle : ∀ i, m i ≤ z i)
    (hm : Tendsto (fun i => (m i : ℝ) / z i) l (𝓝 1)) :
    Tendsto (fun i => ((z i - m i : ℕ) : ℝ) / z i) l (𝓝 0) := by
  have h := (card_ratio_one hz).sub hm
  rw [sub_self] at h
  refine h.congr ?_
  intro i
  rw [Nat.cast_sub (hle i), sub_div]

private theorem retained_ratio {z b : ι → ℕ} (g : ℕ)
    (hz : Tendsto z l atTop)
    (hb : Tendsto (fun i => (b i : ℝ) / z i) l (𝓝 0)) :
    Tendsto (fun i => ((z i - g * b i : ℕ) : ℝ) / z i) l (𝓝 1) := by
  have hr := card_ratio_one hz
  have hl := hr.sub (hb.const_mul (g : ℝ))
  rw [mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · apply Eventually.of_forall
    intro i
    rw [← mul_div_assoc, ← sub_div, ← Nat.cast_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show z i ≤ z i - g * b i + g * b i by omega)
  · apply Eventually.of_forall
    intro i
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)

/-- The overlap approaches the entire patch. Neither endpoint of the
    translation has to be a site of the patch, and the direction can vary. -/
theorem free_overlap_log_rate {v : ι → Site}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ v i ≠ 0)
    (hv : Tendsto (fun i => ((overlap (S i) (v i)).card : ℝ) / (S i).card) l (𝓝 1)) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (Real.log 2)) := by
  have hmiss := deficit_ratio hz (fun _ => card_filter_le _ _) hv
  have hkeep := retained_ratio G.card hz hmiss
  rw [← one_mul (Real.log 2)]
  refine log_rate_squeeze (c := G.card + 1) hz hkeep (card_ratio_one hz) ?_ ?_
  · filter_upwards [h] with i hi
    exact ⟨card_pos.mpr ⟨_, hi.1.one⟩, free_anchor_bound hi.1 _ hi.2⟩
  · exact Eventually.of_forall (fun i => dimD_le_overlap _ _ _ (fun _ _ => card_filter_le _ _))

/-- The part of a translate outside the patch is the deficit of its overlap. -/
theorem overlap_miss_card (A : Patch) (v : Site) :
    (shift A v \ A).card = A.card - (overlap A v).card := by
  have hcard (B : Patch) : (shift B v).card = B.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hinter : shift A v ∩ A = shift (overlap A v) v := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, h2⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_image_of_mem _ h1, h2⟩
  have h := card_sdiff_add_card_inter (shift A v) A
  rw [hinter, hcard, hcard] at h
  omega

theorem boundary_log_rate {v : ι → Site}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ v i ≠ 0)
    (hv : Tendsto (fun i => ((shift (S i) (v i) \ S i).card : ℝ) / (S i).card) l (𝓝 0)) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (Real.log 2)) := by
  refine free_overlap_log_rate hz h ?_
  have hlim := (card_ratio_one hz).sub hv
  rw [sub_zero] at hlim
  refine hlim.congr ?_
  intro i
  have hm : (overlap (S i) (v i)).card ≤ (S i).card := card_filter_le _ _
  rw [overlap_miss_card, Nat.cast_sub hm, ← sub_div, sub_sub_cancel]

/-- Any nonempty finite patch loses the rightmost point after a unit
    translation. A vanishing relative boundary therefore forces growth. -/
theorem foelner_card_tendsto
    (hne : ∀ᶠ i in l, (S i).Nonempty)
    (hb : Tendsto (fun i => ((shift (S i) (1, 0) \ S i).card : ℝ) / (S i).card)
      l (𝓝 0)) :
    Tendsto (fun i => (S i).card) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hpos : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
  filter_upwards [hne, hb.eventually_lt_const hpos] with i hi hh
  have hz := card_pos.mpr hi
  have hl : 1 ≤ (shift (S i) (1, 0) \ S i).card := by
    obtain ⟨x, hx, hm⟩ := exists_max_image (S i) Prod.fst hi
    refine card_pos.mpr ⟨x + (1, 0), mem_sdiff.mpr ⟨mem_image_of_mem _ hx, ?_⟩⟩
    intro hx'
    have h := hm _ hx'
    rw [Prod.fst_add] at h
    omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hh
  have hnat : (shift (S i) (1, 0) \ S i).card * (b + 1) < (S i).card := by
    exact_mod_cast hh
  have hlow := Nat.mul_le_mul_right (b + 1) hl
  rw [one_mul] at hlow
  omega

/-- Standard one-sided Følner condition for all fixed translations.
    The size divergence follows from the condition itself. -/
theorem foelner_log_rate
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ (S i).Nonempty)
    (hb : ∀ v : Site, Tendsto (fun i => ((shift (S i) v \ S i).card : ℝ) / (S i).card)
      l (𝓝 0)) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (Real.log 2)) := by
  have hz := foelner_card_tendsto (h.mono fun _ hi => hi.2) (hb (1, 0))
  exact boundary_log_rate (v := fun _ => (1, 0)) hz
    (h.mono fun _ hi => ⟨hi.1, (by decide : ((1, 0) : Site) ≠ 0)⟩) (hb (1, 0))

end LEL
