import SingleCell.Basic

namespace SingleCell

open Finset

variable {n : ℕ} {A : Adj n} {x : ℝ} {v : Fin n → ℝ}

noncomputable def positiveIndices (v : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i => 0 < v i

theorem mem_positiveIndices {i : Fin n} : i ∈ positiveIndices v ↔ 0 < v i := by
  simp [positiveIndices]

theorem reverse_eigen (hv : Eigen A x v) : Eigen A x (-v) := by
  obtain ⟨i, hi⟩ := hv.1
  refine ⟨⟨i, by simpa using hi⟩, ?_⟩
  intro j
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hv.2 j]

/-- Keep the positive part of a row, dropping all nonpositive contributions. -/
theorem row_positive_bound (hA : Simple A) (hv : Eigen A x v) (i : Fin n)
    (s : Finset (Fin n)) (hpos : s ⊆ positiveIndices v)
    (hs : ∀ j, 0 < v j → A i j = 1 → j ∈ s) :
    x * v i ≤ ∑ j ∈ s, v j := by
  rw [← hv.2 i]
  calc
    _ ≤ ∑ j, (if j ∈ s then v j else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j ∈ s
      · rw [if_pos hj]
        rcases hA.binary i j with h | h
        · rw [h, zero_mul]
          exact (mem_positiveIndices.mp (hpos hj)).le
        · rw [h, one_mul]
      · rw [if_neg hj]
        rcases hA.binary i j with h | h
        · rw [h, zero_mul]
        · rw [h, one_mul]
          exact le_of_not_gt fun hp => hj (hs j hp h)
    _ = _ := by rw [← sum_filter]; simp

/-- Every positive coordinate is at most two fifths of the positive mass. -/
theorem positive_mass_bound (hA : Simple A) (hx : 3/2 < x) (hv : Eigen A x v)
    (i : Fin n) (hi : i ∈ positiveIndices v) :
    (5/2 : ℝ) * v i ≤ ∑ j ∈ positiveIndices v, v j := by
  have h := row_positive_bound hA hv i ((positiveIndices v).erase i)
    (erase_subset _ _) (by
      intro j hj hij
      refine mem_erase.mpr ⟨?_, mem_positiveIndices.mpr hj⟩
      rintro rfl
      rw [hA.diag] at hij
      exact zero_ne_one hij)
  have he := add_sum_erase (positiveIndices v) v hi
  have ht := mul_lt_mul_of_pos_right hx (mem_positiveIndices.mp hi)
  linarith

/-- If a positive coordinate exists, at least three coordinates are positive. -/
theorem three_positive (hA : Simple A) (hx : 3/2 < x) (hv : Eigen A x v)
    (hp : ∃ i, 0 < v i) : 3 ≤ (positiveIndices v).card := by
  obtain ⟨i, hi⟩ := hp
  have hsum : 0 < ∑ j ∈ positiveIndices v, v j :=
    sum_pos (fun _ hj => mem_positiveIndices.mp hj) ⟨i, mem_positiveIndices.mpr hi⟩
  have bound := sum_le_card_nsmul (positiveIndices v) (fun j => (5/2 : ℝ) * v j)
    (∑ j ∈ positiveIndices v, v j) (positive_mass_bound hA hx hv)
  rw [← mul_sum, nsmul_eq_mul] at bound
  by_contra h
  have hc : ((positiveIndices v).card : ℝ) ≤ 2 := by
    exact_mod_cast (show (positiveIndices v).card ≤ 2 by omega)
  linarith [mul_le_mul_of_nonneg_right hc hsum.le]

/-- A missing edge between positive coordinates limits each endpoint to
the sum of the remaining positive amplitudes divided by the eigenvalue. -/
theorem nonedge_bound (hA : Simple A) (hx : 3/2 < x) (hv : Eigen A x v)
    {i j : Fin n} (hi : 0 < v i) (hj : 0 < v j) (hij : i ≠ j) (he : A i j = 0) :
    (3/2 : ℝ) * v i < (∑ k ∈ positiveIndices v, v k) - v i - v j := by
  have h := row_positive_bound hA hv i (((positiveIndices v).erase i).erase j)
    ((erase_subset _ _).trans (erase_subset _ _)) (by
      intro k hk hik
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_positiveIndices.mpr hk⟩⟩
      · rintro rfl
        rw [he] at hik
        exact zero_ne_one hik
      · rintro rfl
        rw [hA.diag] at hik
        exact zero_ne_one hik)
  have si := add_sum_erase (positiveIndices v) v (mem_positiveIndices.mpr hi)
  have sj := add_sum_erase ((positiveIndices v).erase i) v (mem_erase.mpr
    ⟨Ne.symm hij, mem_positiveIndices.mpr hj⟩)
  linarith [mul_lt_mul_of_pos_right hx hi]

/-- Three positive sites must form a triangle. -/
theorem positive_triangle (hA : Simple A) (hx : 3/2 < x) (hv : Eigen A x v)
    (hc : (positiveIndices v).card = 3) {i j : Fin n} (hi : 0 < v i) (hj : 0 < v j)
    (hij : i ≠ j) : A i j = 1 := by
  rcases hA.binary i j with he | he
  · have h₁ := nonedge_bound hA hx hv hi hj hij he
    have h₂ := nonedge_bound hA hx hv hj hi hij.symm ((hA.symm j i).trans he)
    let s := (positiveIndices v).erase i
    have him := mem_positiveIndices.mpr hi
    have hjm : j ∈ s := mem_erase.mpr ⟨Ne.symm hij, mem_positiveIndices.mpr hj⟩
    have si : v i + ∑ k ∈ s, v k = ∑ k ∈ positiveIndices v, v k :=
      add_sum_erase _ v him
    have sj := add_sum_erase s v hjm
    have ht : (s.erase j).card = 1 := by
      rw [card_erase_of_mem hjm, show s.card = 2 by
        rw [show s = (positiveIndices v).erase i from rfl, card_erase_of_mem him, hc]]
    have bound := sum_le_card_nsmul (s.erase j) (fun k => (5/2 : ℝ) * v k)
      (∑ k ∈ positiveIndices v, v k)
      (fun k hk => positive_mass_bound hA hx hv k (mem_of_mem_erase (mem_of_mem_erase hk)))
    rw [← mul_sum, ht, one_smul] at bound
    linarith
  · exact he

/-- On six vertices a sign-changing eigenvector above 3/2 has three sites
of each sign and no zero entries. -/
theorem sign_partition {A : Adj 6} (hA : Simple A) {x : ℝ} (hx : 3/2 < x)
    {v : Fin 6 → ℝ} (hv : Eigen A x v) (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0) :
    (positiveIndices v).card = 3 ∧ (positiveIndices (-v)).card = 3 ∧
      ∀ i, 0 < v i ∨ v i < 0 := by
  have h₁ := three_positive hA hx hv hp
  have hn' : ∃ i, 0 < (-v) i := by simpa using hn
  have h₂ := three_positive hA hx (reverse_eigen hv) hn'
  have hd : Disjoint (positiveIndices v) (positiveIndices (-v)) := by
    rw [disjoint_left]
    intro i hi hi'
    have hg := mem_positiveIndices.mp hi
    have hl : v i < 0 := by simpa using mem_positiveIndices.mp hi'
    exact (lt_asymm hg hl)
  have hsum := card_union_of_disjoint hd
  have hlu := card_le_univ (positiveIndices v ∪ positiveIndices (-v))
  rw [Fintype.card_fin] at hlu
  have hu := eq_univ_of_card (positiveIndices v ∪ positiveIndices (-v))
    (by rw [Fintype.card_fin]; omega)
  refine ⟨by omega, by omega, ?_⟩
  intro i
  have hi : i ∈ positiveIndices v ∪ positiveIndices (-v) := hu.symm ▸ mem_univ i
  simpa [mem_positiveIndices] using hi

/-- Every pair of distinct vertices in a common sign class is adjacent. -/
theorem two_cliques {A : Adj 6} (hA : Simple A) {x : ℝ} (hx : 3/2 < x)
    {v : Fin 6 → ℝ} (hv : Eigen A x v) (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0) :
    ∀ i j, i ≠ j → (0 < v i ↔ 0 < v j) → A i j = 1 := by
  obtain ⟨hc, hc', hs⟩ := sign_partition hA hx hv hp hn
  intro i j hij hsign
  by_cases hi : 0 < v i
  · exact positive_triangle hA hx hv hc hi (hsign.mp hi) hij
  · have hni := (hs i).resolve_left hi
    have hnj := (hs j).resolve_left (mt hsign.mpr hi)
    exact positive_triangle hA hx (reverse_eigen hv) hc' (by simpa using hni)
      (by simpa using hnj) hij

end SingleCell
