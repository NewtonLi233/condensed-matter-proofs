import LEL.StarDefs

/-!
# Line intersections for six-armed patches

In any of the three lattice directions a line cuts at most `2r+1`
sites from the radius-`r` core. Two distinct directions intersect
at most once. These bounds are uniform in the translation.
-/

namespace LEL
open Finset

private theorem strip_coords {r : ℕ} {x : Site} (h : x ∈ hex r) :
    x.1 ∈ Icc (-(r : ℤ)) r ∧ x.2 ∈ Icc (-(r : ℤ)) r := by
  simp only [hex_mem_bounds, mem_Icc] at h ⊢
  omega

private theorem strip_size (r : ℕ) : (Icc (-(r : ℤ)) r).card = 2*r+1 := by
  rw [Int.card_Icc]
  omega

private theorem hex_line_union (r : ℕ) (a b c : ℤ) :
    ((hex r).filter (fun x => x.1 = a ∨ x.2 = b ∨ x.1 + x.2 = c)).card ≤ 3*(2*r+1) := by
  let X := (hex r).filter (fun x => x.1 = a)
  let Y := (hex r).filter (fun x => x.2 = b)
  let Z := (hex r).filter (fun x => x.1 + x.2 = c)
  have hX : X.card ≤ 2*r+1 := by
    rw [← strip_size]
    refine card_le_card_of_injOn Prod.snd (fun _ hx => (strip_coords (mem_filter.mp hx).1).2) ?_
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hY : Y.card ≤ 2*r+1 := by
    rw [← strip_size]
    refine card_le_card_of_injOn Prod.fst (fun _ hx => (strip_coords (mem_filter.mp hx).1).1) ?_
    intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hZ : Z.card ≤ 2*r+1 := by
    rw [← strip_size]
    refine card_le_card_of_injOn Prod.fst (fun _ hx => (strip_coords (mem_filter.mp hx).1).1) ?_
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact Prod.ext he (by omega)
  rw [filter_or, filter_or]
  refine (card_union_le X (Y ∪ Z)).trans ?_
  have hh := card_union_le Y Z
  omega

theorem hex_star_cross (r R : ℕ) (v : Site) :
    ((hex r).filter (fun x => x + v ∈ star R)).card ≤ 3*(2*r+1) := by
  refine le_trans (card_le_card ?_) (hex_line_union r (-v.1) (-v.2) (-v.1 - v.2))
  intro x hx
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  have h := ((star_mem _ _).mp h2).2
  simp only [Prod.fst_add, Prod.snd_add] at h
  exact mem_filter.mpr ⟨h1, by omega⟩

theorem star_hex_cross (R r : ℕ) (v : Site) :
    ((star R).filter (fun x => x + v ∈ hex r)).card ≤ 3*(2*r+1) := by
  refine le_trans (card_le_card_of_injOn (fun x => x + v) ?_ ?_) (hex_star_cross r R (-v))
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h2, by simpa only [add_neg_cancel_right] using h1⟩
  · exact fun _ _ _ _ h => add_right_cancel h

/-- Separate both endpoints according to the two pieces of a union. -/
theorem overlap_union_four (A B : Patch) (v : Site) :
    (overlap (A ∪ B) v).card ≤ (overlap A v).card + (overlap B v).card +
      (A.filter (fun x => x + v ∈ B)).card + (B.filter (fun x => x + v ∈ A)).card := by
  let X := A.filter (fun x => x + v ∈ B)
  let Y := B.filter (fun x => x + v ∈ A)
  have hsub : overlap (A ∪ B) v ⊆ ((overlap A v ∪ overlap B v) ∪ X) ∪ Y := by
    intro x hx
    simp only [overlap, X, Y, mem_filter, mem_union] at hx ⊢
    rcases hx with ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _

/-- At most one axis can coincide with its nonzero translate.
    Each ordered pair of distinct axes contributes at most one site. -/
theorem star_upper (r : ℕ) (v : Site) (hv : v ≠ 0) :
    (overlap (star r) v).card ≤ 2*r+7 := by
  let same := (star r).filter (fun x =>
    (x.1 = 0 ∧ v.1 = 0) ∨ (x.2 = 0 ∧ v.2 = 0) ∨ (x.1 + x.2 = 0 ∧ v.1 + v.2 = 0))
  let mixed : Patch := {(0, -v.2), (0, -v.1 - v.2), (-v.1, 0), (-v.1 - v.2, 0),
    (-v.1, v.1), (v.2, -v.2)}
  have hsame : same.card ≤ 2*r+1 := by
    rw [← strip_size]
    refine card_le_card_of_injOn (fun x => if v.1 = 0 then x.2 else x.1) ?_ ?_
    · intro x hx
      have h := strip_coords (star_subset_hex _ (mem_filter.mp hx).1)
      split
      · exact h.2
      · exact h.1
    · intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change v ≠ (0, 0) at hv
      simp only [Ne, Prod.ext_iff] at hv ⊢
      split_ifs at he <;> dsimp only at he <;> omega
  have hmixed : mixed.card ≤ 6 := card_le_six
  have hsub : overlap (star r) v ⊆ same ∪ mixed := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    have ha := ((star_mem _ _).mp h1).2
    have hb := ((star_mem _ _).mp h2).2
    simp only [Prod.fst_add, Prod.snd_add] at hb
    simp only [same, mixed, mem_union, mem_filter, h1, true_and, mem_insert,
      mem_singleton, Prod.ext_iff]
    rcases ha with h | h | h <;> rcases hb with k | k | k <;> omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  omega

end LEL
