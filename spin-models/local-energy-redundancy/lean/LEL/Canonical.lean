import LEL.CanonRotation

/-!
# Canonical supports for the identity and the two reflections

Together with the three rotations these account for all conjugacy
classes of the point group. A forward step resolves any freedom to
slide an integral placement along a reflection axis.
-/

namespace LEL

open Finset Placement

/-- The lexicographically last placement can be recognized by only
    three local tests, in the directions east, north and northwest. -/
theorem canonical_id (r : ℕ) : Canonical r (AddEquiv.refl Site) (canonId r) := by
  apply canonical_from_forward
  · intro A ha hA _ _
    obtain ⟨w, hw, _, hmax⟩ := maximal (r := r) ha (fun _ => True)
      ⟨0, by rwa [fits, shift_zero], trivial⟩
    exact ⟨w, hw, fun he => hmax _ forwardE he trivial,
      fun hf => hmax _ forwardF hf trivial, fun hd => hmax _ forwardFE hd trivial⟩
  · intro B _ hB hq v hv _ hf
    unfold Forward at hf
    by_cases hy : v.2 = 0
    · exact hq.1 (fits_E hB hv (by omega) (by omega))
    by_cases hx : v.1 < 0
    · exact hq.2.2 (fits_FE hB hv hx (by omega))
    exact hq.2.1 (fits_F hB hv (by omega) (by omega))

private theorem axisApply (x : Site) :
    (rot60.trans axisSwap) x = (x.1 + x.2, -x.2) := rfl

/-- For reflection in a bond axis there is a centered placement.
    Select the last such placement along the axis. -/
theorem canonical_axis (r : ℕ) :
    Canonical r (rot60.trans axisSwap) (canonAxis r) := by
  apply canonical_from_forward
  · intro A ha hA t ht
    have hg : rot60.trans axisSwap ∈ dSix :=
      mem_dSix.mpr (Or.inr ⟨rot60, rotN_mem_cSix 1, rfl⟩)
    have hf := offset_fits hA hg ht
    have hi := offset_involution ha ht (by
      intro x
      simp only [axisApply, Prod.ext_iff]
      omega)
    change t + (rot60.trans axisSwap) t = (0, 0) at hi
    simp only [axisApply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hi
    have hseed : ∃ w : Site, fits r A w ∧ (shift A w).image (rot60.trans axisSwap) =
        shift A w := by
      let w : Site := (t.1 / 2, -t.1)
      refine ⟨w, fits_half hA hf w ?_ ?_ ?_, (shift_fixed_iff ha ht w).mpr ?_⟩
      all_goals
        simp only [w, axisApply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, abs_le]
        omega
    obtain ⟨u, hu, hfix, hmax⟩ :=
      maximal ha (fun B => B.image (rot60.trans axisSwap) = B) hseed
    refine ⟨u, hu, hfix, fun he => hmax _ forwardE he ?_⟩
    rw [image_shift, hfix]
    rfl
  · intro B hb hB hq v hv hq' hf
    have ht := hq.1.trans (shift_zero B).symm
    have he := (shift_fixed_iff hb ht v).mp hq'.1
    simp only [zero_add, axisApply, Prod.ext_iff] at he
    unfold Forward at hf
    exact hq.2 (fits_E hB hv (by omega) (by omega))

private theorem mirrorFits {A : Patch} {r : ℕ} (hA : A.image axisSwap = A)
    (v : Site) (hf : fits r A v) : fits r A (axisSwap v) := by
  intro y hy
  have hmem : y ∈ (shift A v).image axisSwap := by rwa [image_shift, hA]
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
  have h := hf hx
  simp only [hex_mem, axisSwap_apply, add_comm x.2 x.1] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2⟩

private theorem placedSwap {A : Patch} {t : Site} (ha : A.Nonempty)
    (ht : A.image axisSwap = shift A t) (w : Site) :
    ((shift A w).image axisSwap = shift A w ∨
      (shift A w).image axisSwap = shift (shift A w) (stepE - stepF)) ↔
    (t + axisSwap w = w ∨ t + axisSwap w = w + (stepE - stepF)) := by
  rw [shift_fixed_iff ha ht, shift_image_iff ha ht]

/-- For reflection in the bisector, the representatives alternate between
    offsets `0` and `stepE - stepF`. At offset zero either forward unit step
    is feasible exactly when the other is. -/
theorem canonical_swap (r : ℕ) : Canonical r axisSwap (canonSwap r) := by
  apply canonical_from_forward
  · intro A ha hA t ht
    have hg : axisSwap ∈ dSix := mem_dSix.mpr (Or.inr ⟨_, cSix_id, rfl⟩)
    have hf := offset_fits hA hg ht
    have hi := offset_involution ha ht (fun _ => rfl)
    change t + axisSwap t = (0, 0) at hi
    simp only [axisSwap_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hi
    let P := fun B : Patch => B.image axisSwap = B ∨
      B.image axisSwap = shift B (stepE - stepF)
    have hseed : ∃ w : Site, fits r A w ∧ P (shift A w) := by
      let w : Site := (t.1 / 2, -(t.1 / 2))
      refine ⟨w, fits_half hA hf w ?_ ?_ ?_, (placedSwap ha ht w).mpr ?_⟩
      all_goals
        simp only [w, axisSwap_apply, stepE, stepF, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub, abs_le]
        omega
    obtain ⟨u, hu, hfix, hmax⟩ := maximal ha P hseed
    refine ⟨u, hu, hfix, ?_⟩
    intro he
    rcases hfix with hfix | hfix
    · have hf' : fits r (shift A u) stepF := mirrorFits hfix stepE he
      apply hmax _ forwardF hf'
      right
      rw [image_shift, hfix, shift_add (shift A u) stepF (stepE - stepF)]
      exact congrArg _ (by decide : axisSwap stepF = stepF + (stepE - stepF))
    · apply hmax _ forwardE he
      left
      rw [image_shift, hfix, shift_add]
      exact congrArg _ (by decide : stepE - stepF + axisSwap stepE = stepE)
  · intro B hb hB hq v hv hq' hf
    have hh := hq'.1
    unfold Forward at hf
    rcases hq.1 with hfix | hfix
    · rw [placedSwap hb (hfix.trans (shift_zero B).symm)] at hh
      simp only [zero_add, axisSwap_apply, stepE, stepF, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hh
      exact hq.2 (mirrorFits hfix stepF (fits_F hB hv (by omega) (by omega)))
    · rw [placedSwap hb hfix] at hh
      simp only [axisSwap_apply, stepE, stepF, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hh
      exact hq.2 (fits_E hB hv (by omega) (by omega))

end LEL
