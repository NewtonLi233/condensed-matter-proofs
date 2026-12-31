import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Regular hexagons in the triangular lattice

In axial coordinates the three strip coordinates are `x`, `y` and `x + y`.
We count the sites and establish that translation by a nearest neighbour
maximizes the overlap over all nonzero lattice translations.
-/

namespace LEL

open Finset

/-- The closed graph ball of radius `r` about the origin. -/
def hex (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(r : ℤ)) r) ×ˢ (Icc (-(r : ℤ)) r)).filter
    fun p => |p.1 + p.2| ≤ (r : ℤ)

@[simp] theorem hex_mem (r : ℕ) (x : ℤ × ℤ) :
    x ∈ hex r ↔ |x.1| ≤ (r : ℤ) ∧ |x.2| ≤ (r : ℤ) ∧ |x.1 + x.2| ≤ (r : ℤ) := by
  simp only [hex, mem_filter, mem_product, mem_Icc, abs_le, and_assoc]

theorem hex_mem_bounds (r : ℕ) (x : ℤ × ℤ) :
    x ∈ hex r ↔ -(r : ℤ) ≤ x.1 ∧ x.1 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ x.2 ∧ x.2 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ (r : ℤ) := by
  simp only [hex_mem, abs_le, and_assoc]

private theorem segment_card (r : ℕ) : (Icc (-(r : ℤ)) r).card = 2*r + 1 := by
  rw [Int.card_Icc]
  omega

/-- The discarded upper and lower corners of the square correspond to
    the two strict orderings of two distinct elements of `[0,r]`. -/
private theorem corner_card (r : ℕ) :
    (((Icc (-(r : ℤ)) r) ×ˢ (Icc (-(r : ℤ)) r)) \ hex r).card =
      (Icc 0 (r : ℤ)).offDiag.card := by
  refine card_nbij'
    (fun p => if (r : ℤ) < p.1 + p.2 then ((r : ℤ) - p.2, p.1)
              else (-p.1, (r : ℤ) + p.2))
    (fun q => if q.1 < q.2 then (q.2, (r : ℤ) - q.1)
              else (-q.1, q.2 - (r : ℤ))) ?_ ?_ ?_ ?_
  all_goals dsimp only
  · rintro ⟨a, b⟩ h
    simp only [mem_sdiff, mem_product, mem_Icc, hex_mem_bounds] at h
    split <;> simp only [mem_offDiag, mem_Icc] <;> omega
  · rintro ⟨a, b⟩ h
    simp only [mem_offDiag, mem_Icc] at h
    split <;> simp only [mem_sdiff, mem_product, mem_Icc, hex_mem_bounds] <;> omega
  · rintro ⟨a, b⟩ h
    simp only [mem_sdiff, mem_product, mem_Icc, hex_mem_bounds] at h
    split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega
  · rintro ⟨a, b⟩ h
    simp only [mem_offDiag, mem_Icc] at h
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega

/-- The centered hexagonal numbers. -/
theorem hex_card (r : ℕ) : (hex r).card = 3*r*(r+1)+1 := by
  have hsub : hex r ⊆ (Icc (-(r : ℤ)) r) ×ˢ (Icc (-(r : ℤ)) r) :=
    filter_subset _ _
  have h := card_sdiff_add_card_eq_card hsub
  have hc : (Icc 0 (r : ℤ)).card = r + 1 := by rw [Int.card_Icc]; omega
  rw [corner_card, offDiag_card, hc, card_product, segment_card,
      show (r+1)*(r+1)-(r+1) = r*(r+1) by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]] at h
  exact Nat.add_left_cancel
    (h.trans (show (2*r+1)*(2*r+1) = r*(r+1) + (3*r*(r+1)+1) by ring))

/-- Translation by `(1,0)` loses exactly the rightmost point in each row. -/
theorem hex_shift_card (r : ℕ) :
    ((hex r).filter (fun x => x + ((1,0) : ℤ × ℤ) ∈ hex r)).card = 3*r*r + r := by
  have hsub := filter_subset (fun x => x + ((1,0) : ℤ × ℤ) ∈ hex r) (hex r)
  have h := card_sdiff_add_card_eq_card hsub
  have hrow : (hex r \ ((hex r).filter (fun x => x + ((1,0) : ℤ × ℤ) ∈ hex r))).card =
      (Icc (-(r : ℤ)) r).card := by
    refine card_nbij' Prod.snd
      (fun y => (if y ≤ 0 then (r : ℤ) else (r : ℤ) - y, y)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sdiff, mem_filter, hex_mem_bounds, Prod.fst_add, Prod.snd_add] at hx
      rw [mem_Icc]
      omega
    · intro y hy
      rw [mem_Icc] at hy
      simp only [mem_sdiff, mem_filter, hex_mem_bounds, Prod.fst_add, Prod.snd_add]
      split <;> omega
    · rintro ⟨a, b⟩ hx
      simp only [mem_sdiff, mem_filter, hex_mem_bounds, Prod.fst_add, Prod.snd_add] at hx
      rw [Prod.mk.injEq]
      split <;> omega
    · intro y _
      rfl
  rw [hrow, segment_card, hex_card] at h
  exact Nat.add_left_cancel
    (h.trans (show 3*r*(r+1)+1 = 2*r+1 + (3*r*r+r) by ring))

/-- Any nonzero translation crosses at least two of the boundary strips.
    The six coordinate changes below put these strips in the `x` and
    `x+y` positions. The surviving sites then inject into the unit overlap. -/
theorem hex_shift_le (r : ℕ) (v : ℤ × ℤ) (hv : v ≠ 0) :
    ((hex r).filter (fun x => x + v ∈ hex r)).card ≤ 3*r*r+r := by
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    exact hv (Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega))
  let f : ℤ × ℤ → ℤ × ℤ := fun p =>
    if 0 < v.1 ∧ 0 < v.1 + v.2 then (p.1, p.2)
    else if 0 < v.2 ∧ 0 < v.1 + v.2 then (p.2, p.1)
    else if v.1 < 0 ∧ v.1 + v.2 < 0 then (-p.1, -p.2)
    else if v.2 < 0 ∧ v.1 + v.2 < 0 then (-p.2, -p.1)
    else if 0 < v.1 ∧ v.2 < 0 then (p.1, -(p.1+p.2))
    else (-p.1, p.1+p.2)
  rw [← hex_shift_card]
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    simp only [mem_filter, hex_mem_bounds, Prod.fst_add, Prod.snd_add] at hp
    unfold f
    split_ifs <;> simp only [mem_filter, hex_mem_bounds, Prod.fst_add, Prod.snd_add] <;> omega
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ heq
    unfold f at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq ⊢ <;> omega

end LEL
