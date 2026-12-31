import LEL.Fixed
import LEL.Hexagon

/-!
# Overlaps attached to an edge and an elementary triangle

For a unit lattice edge or an elementary triangle with one vertex at
the origin, the patch consists of all translates contained in the ball.
Affine maps permuting the chosen vertices act on these translate vectors.
The formulas here count fixed binary subsets, including the empty one.
-/

namespace LEL
open Finset

/-- Starts of copies of the horizontal edge in the radius-r ball. -/
def edgePatch (r : ℕ) : Patch :=
  (hex r).filter (fun x => x + ((1, 0) : Site) ∈ hex r)

/-- Starts of copies of the triangle with corners (0,0), (1,0), (0,1). -/
def trianglePatch (r : ℕ) : Patch :=
  (edgePatch r).filter (fun x => x + ((0, 1) : Site) ∈ hex r)

theorem edgePatch_mem (r : ℕ) (x : Site) :
    x ∈ edgePatch r ↔ x ∈ hex r ∧ x + ((1, 0) : Site) ∈ hex r := mem_filter

theorem trianglePatch_mem (r : ℕ) (x : Site) :
    x ∈ trianglePatch r ↔ x ∈ hex r ∧ x + ((1, 0) : Site) ∈ hex r ∧
      x + ((0, 1) : Site) ∈ hex r := by
  simp only [trianglePatch, mem_filter, edgePatch_mem, and_assoc]

theorem edgePatch_bounds (r : ℕ) (x : Site) :
    x ∈ edgePatch r ↔ -(r : ℤ) ≤ x.1 ∧ x.1 < (r : ℤ) ∧
      -(r : ℤ) ≤ x.2 ∧ x.2 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ x.1 + x.2 ∧ x.1 + x.2 < (r : ℤ) := by
  simp only [edgePatch_mem, hex_mem_bounds, Prod.fst_add, Prod.snd_add]
  omega

theorem trianglePatch_bounds (r : ℕ) (x : Site) :
    x ∈ trianglePatch r ↔ -(r : ℤ) ≤ x.1 ∧ x.1 < (r : ℤ) ∧
      -(r : ℤ) ≤ x.2 ∧ x.2 < (r : ℤ) ∧
      -(r : ℤ) ≤ x.1 + x.2 ∧ x.1 + x.2 < (r : ℤ) := by
  simp only [trianglePatch_mem, hex_mem_bounds, Prod.fst_add, Prod.snd_add]
  omega

theorem edgePatch_card (r : ℕ) : (edgePatch r).card = 3*r*r + r := hex_shift_card r

/-- The extra vertex removes exactly the top row of r potential starting points. -/
theorem trianglePatch_card (r : ℕ) : (trianglePatch r).card = 3*r*r := by
  have hsub : trianglePatch r ⊆ edgePatch r := filter_subset _ _
  have hrow : (edgePatch r \ trianglePatch r).card = (Icc (-(r : ℤ)) (-1)).card := by
    refine card_nbij' Prod.fst (fun a => (a, (r : ℤ))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sdiff, edgePatch_bounds, trianglePatch_bounds] at hx
      rw [mem_Icc]
      omega
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_sdiff, edgePatch_bounds, trianglePatch_bounds]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_sdiff, edgePatch_bounds, trianglePatch_bounds] at h
      apply Prod.ext
      · rfl
      · change (r : ℤ) = b
        omega
    · intro x _
      rfl
  have h := card_sdiff_add_card_eq_card hsub
  rw [hrow, Int.card_Icc, edgePatch_card] at h
  omega

/-- Half-turn interchanging the two endpoints of the reference edge. -/
def edgeHalf (x : Site) : Site := (-x.1 - 1, -x.2)

/-- Reflection along the axis of the edge. -/
def edgeAxis (x : Site) : Site := (x.1 + x.2, -x.2)

/-- Reflection along the perpendicular bisector of the edge. -/
def edgeNormal (x : Site) : Site := (-x.1 - x.2 - 1, x.2)

/-- A third of a turn on the triangle's translate vectors. -/
def triTurn (x : Site) : Site := (-x.1 - x.2 - 1, x.1)

/-- Reflection interchanging the triangle's two nonzero corners. -/
def triMirror (x : Site) : Site := (x.2, x.1)

theorem edgeHalf_preserves (r : ℕ) (x : Site) :
    edgeHalf x ∈ edgePatch r ↔ x ∈ edgePatch r := by
  simp only [edgePatch_bounds, edgeHalf]
  omega

theorem edgeAxis_preserves (r : ℕ) (x : Site) :
    edgeAxis x ∈ edgePatch r ↔ x ∈ edgePatch r := by
  simp only [edgePatch_bounds, edgeAxis]
  omega

theorem edgeNormal_preserves (r : ℕ) (x : Site) :
    edgeNormal x ∈ edgePatch r ↔ x ∈ edgePatch r := by
  simp only [edgePatch_bounds, edgeNormal]
  omega

theorem triTurn_preserves (r : ℕ) (x : Site) :
    triTurn x ∈ trianglePatch r ↔ x ∈ trianglePatch r := by
  simp only [trianglePatch_bounds, triTurn]
  omega

theorem triMirror_preserves (r : ℕ) (x : Site) :
    triMirror x ∈ trianglePatch r ↔ x ∈ trianglePatch r := by
  simp only [trianglePatch_bounds, triMirror]
  omega

theorem edgeHalf_sq (x : Site) : edgeHalf (edgeHalf x) = x := by
  simp only [edgeHalf, Prod.ext_iff]
  omega

theorem edgeAxis_sq (x : Site) : edgeAxis (edgeAxis x) = x := by
  simp only [edgeAxis, Prod.ext_iff]
  omega

theorem edgeNormal_sq (x : Site) : edgeNormal (edgeNormal x) = x := by
  simp only [edgeNormal, Prod.ext_iff, and_true]
  omega

theorem triTurn_cube (x : Site) : triTurn (triTurn (triTurn x)) = x := by
  simp only [triTurn, Prod.ext_iff]
  omega

theorem triMirror_sq (x : Site) : triMirror (triMirror x) = x := rfl

theorem edgeHalf_free (x : Site) : edgeHalf x ≠ x := by
  simp only [Ne, edgeHalf, Prod.ext_iff]
  omega

theorem triTurn_free (x : Site) : triTurn x ≠ x := by
  simp only [Ne, triTurn, Prod.ext_iff]
  omega

theorem edgeHalf_fixedSites (r : ℕ) :
    ((edgePatch r).filter (fun x => edgeHalf x = x)).card = 0 := by
  rw [filter_eq_empty_iff.mpr (fun x _ => edgeHalf_free x), card_empty]

theorem triTurn_fixedSites (r : ℕ) :
    ((trianglePatch r).filter (fun x => triTurn x = x)).card = 0 := by
  rw [filter_eq_empty_iff.mpr (fun x _ => triTurn_free x), card_empty]

theorem edgeAxis_fixedSites (r : ℕ) :
    ((edgePatch r).filter (fun x => edgeAxis x = x)).card = 2*r := by
  trans (Icc (-(r : ℤ)) ((r : ℤ) - 1)).card
  · refine card_nbij' Prod.fst (fun a => (a, 0)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, edgePatch_bounds, edgeAxis, Prod.ext_iff] at hx
      rw [mem_Icc]
      omega
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_filter, edgePatch_bounds, edgeAxis, Prod.ext_iff]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, edgePatch_bounds, edgeAxis, Prod.ext_iff] at h
      apply Prod.ext
      · rfl
      · change (0 : ℤ) = b
        omega
    · intro a _
      rfl
  · rw [Int.card_Icc]
    omega

theorem edgeNormal_fixedSites (r : ℕ) :
    ((edgePatch r).filter (fun x => edgeNormal x = x)).card = 2*((r+1)/2) := by
  trans (Icc (-(((r : ℤ) + 1)/2)) (((r : ℤ) + 1)/2 - 1)).card
  · refine card_nbij' Prod.fst (fun a => (a, -2*a - 1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, edgePatch_bounds, edgeNormal, Prod.ext_iff] at hx
      rw [mem_Icc]
      omega
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_filter, edgePatch_bounds, edgeNormal, Prod.ext_iff, and_true]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, edgePatch_bounds, edgeNormal, Prod.ext_iff] at h
      apply Prod.ext
      · rfl
      · change -2*a - 1 = b
        omega
    · intro a _
      rfl
  · rw [Int.card_Icc]
    omega

theorem triMirror_fixedSites (r : ℕ) :
    ((trianglePatch r).filter (fun x => triMirror x = x)).card = r := by
  trans (Icc (-((r : ℤ)/2)) (((r : ℤ) - 1)/2)).card
  · refine card_nbij' Prod.fst (fun a => (a, a)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, trianglePatch_bounds, triMirror, Prod.ext_iff] at hx
      rw [mem_Icc]
      omega
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_filter, trianglePatch_bounds, triMirror, Prod.ext_iff, and_true]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, trianglePatch_bounds, triMirror, Prod.ext_iff] at h
      apply Prod.ext
      · rfl
      · change a = b
        omega
    · intro a _
      rfl
  · rw [Int.card_Icc]
    omega

theorem fixedCount_edgeHalf (r : ℕ) :
    fixedCount (edgePatch r) edgeHalf = 2 ^ ((3*r*r+r)/2) := by
  rw [fixedCount_involution _ _ (fun x => (edgeHalf_preserves r x).mpr)
    (fun x _ => edgeHalf_sq x), edgeHalf_fixedSites, edgePatch_card, Nat.add_zero]

theorem fixedCount_edgeAxis (r : ℕ) :
    fixedCount (edgePatch r) edgeAxis = 2 ^ ((3*r*r+r + 2*r)/2) := by
  rw [fixedCount_involution _ _ (fun x => (edgeAxis_preserves r x).mpr)
    (fun x _ => edgeAxis_sq x), edgeAxis_fixedSites, edgePatch_card]

theorem fixedCount_edgeNormal (r : ℕ) :
    fixedCount (edgePatch r) edgeNormal = 2 ^ ((3*r*r+r + 2*((r+1)/2))/2) := by
  rw [fixedCount_involution _ _ (fun x => (edgeNormal_preserves r x).mpr)
    (fun x _ => edgeNormal_sq x), edgeNormal_fixedSites, edgePatch_card]

theorem fixedCount_triTurn (r : ℕ) :
    fixedCount (trianglePatch r) triTurn = 2 ^ (r*r) := by
  rw [fixedCount_third _ _ (fun x => (triTurn_preserves r x).mpr)
    (fun x _ => triTurn_cube x) (fun x _ => triTurn_free x), trianglePatch_card,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem fixedCount_triMirror (r : ℕ) :
    fixedCount (trianglePatch r) triMirror = 2 ^ ((3*r*r+r)/2) := by
  rw [fixedCount_involution _ _ (fun x => (triMirror_preserves r x).mpr)
    (fun x _ => triMirror_sq x), triMirror_fixedSites, trianglePatch_card]

end LEL
