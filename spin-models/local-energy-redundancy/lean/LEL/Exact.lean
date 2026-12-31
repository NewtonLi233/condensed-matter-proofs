import LEL.Reduction
import LEL.Growth
import LEL.Formula
import Mathlib.Tactic.Ring

/-!
# Exact binary-spin displacement dimensions on every full hexagon

All character computations take place in the integers, so differences of
fixed counts can be negative. The resulting identities include radius zero.
-/
noncomputable section
namespace LEL

theorem same_placement {A B : Patch} (h : B = A) : Translates B A :=
  ⟨0, (shift_zero B).trans h⟩

theorem offset_placement {A B : Patch} {v : Site} (h : B = shift A v) :
    Translates B A := Translates.symm ⟨v,h.symm⟩

theorem char_id (r : ℕ) :
    character (hex r) (AddEquiv.refl Site) =
      3*(2^(3*r*r+r)-1) - 2*(2^(3*r*r)-1) := by
  refine (char_canonical r _ _ (canonical_id r) ?_).trans (diff_id r)
  intro A _
  exact same_placement (by simp)

theorem char_60 (r : ℕ) : character (hex r) rot60 = 0 :=
  (char_canonical r _ _ (canonical_60 r) (fun _ h => same_placement h)).trans (diff_60 r)

theorem char_120 (r : ℕ) :
    character (hex r) (rotN 2) = -2*(2^(r*r)-1) := by
  refine (char_canonical r _ _ (canonical_120 r) ?_).trans (diff_120 r)
  intro A h
  rcases h with h|h|h
  · exact same_placement h
  · exact offset_placement h
  · exact offset_placement h

theorem char_180 (r : ℕ) :
    character (hex r) (rotN 3) = -3*(2^((3*r*r+r)/2)-1) := by
  refine (char_canonical r _ _ (canonical_180 r) ?_).trans (diff_180 r)
  intro A h
  rcases h with h|h|h|h
  · exact same_placement h
  · exact offset_placement h
  · exact offset_placement h
  · exact offset_placement h

theorem char_axis (r : ℕ) :
    character (hex r) (rot60.trans axisSwap) = 2^((3*r*r+r+2*r)/2)-1 :=
  (char_canonical r _ _ (canonical_axis r) (fun _ h => same_placement h.1)).trans (diff_axis r)

theorem char_swap (r : ℕ) :
    character (hex r) axisSwap =
      2*(2^((3*r*r+r)/2)-1) - (2^((3*r*r+r+2*((r+1)/2))/2)-1) := by
  refine (char_canonical r _ _ (canonical_swap r) ?_).trans (diff_swap r)
  intro A h
  rcases h.1 with e|e
  · exact same_placement e
  · exact offset_placement e

/-- Chiral convention. The group has six elements. -/
theorem exact_C6 (r : ℕ) : 6 * (dimD (hex r) cSix : ℤ) = closedC r := by
  have h := dimension_sum (hexC r)
  rw [cSix_card,groupSumC _ (character_inverse _),char_id,char_60,char_120,char_180] at h
  refine Eq.trans (show 6 * (dimD (hex r) cSix : ℤ) = _ from h) ?_
  simp only [closedC,nsmul_eq_mul]
  ring

/-- Achiral convention. Rotations and reflections give twelve elements. -/
theorem exact_D6 (r : ℕ) : 12 * (dimD (hex r) dSix : ℤ) = closedD r := by
  have h := dimension_sum (hexD r)
  rw [dSix_card,groupSumD _ (character_inverse _) (hex_character_conj r),char_id,char_60,
    char_120,char_180,char_swap,char_axis] at h
  refine Eq.trans (show 12 * (dimD (hex r) dSix : ℤ) = _ from h) ?_
  simp only [closedD,nsmul_eq_mul]
  ring

theorem C6_integer (r : ℕ) : (dimD (hex r) cSix : ℤ) = closedC r / 6 := by
  rw [← exact_C6]
  omega

theorem D6_integer (r : ℕ) : (dimD (hex r) dSix : ℤ) = closedD r / 12 := by
  rw [← exact_D6]
  omega

end LEL
