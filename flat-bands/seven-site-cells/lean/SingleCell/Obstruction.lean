import SingleCell.Bounds
import SingleCell.Cliques
import SingleCell.Conjugate

namespace SingleCell

open Finset

variable {G : Adj 6} {x y : ℝ} {w : Fin 6 → ℝ}

noncomputable def side (v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if 0 < v i then 1 else -1

/-- Complete edges within two parts permit a sharper bound on each pair.
The signed products below sum to squares, including for unequal parts. -/
theorem strengthened_pair (hG : Simple G) (v w : Fin 6 → ℝ)
    (hc : ∀ i j, i ≠ j → (0 < v i ↔ 0 < v j) → G i j = 1) (i j : Fin 6) :
    3 * (w i * w j) + ((side v i * w i) * (side v j * w j))
      + ((side v i * |w i|) * (side v j * |w j|)) ≤
    4 * (w i * (G i j * w j)) + (if i = j then 4 * (w i)^2 else 0)
      + |w i| * |w j| := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, hG.diag]
    unfold side
    split <;> apply le_of_eq <;> ring
  rw [if_neg hij]
  have he := edge_bound hG w i j
  by_cases hi : 0 < v i <;> by_cases hj : 0 < v j
  · rw [hc i j hij (iff_of_true hi hj)]
    simp only [side, if_pos hi, if_pos hj]
    exact le_of_eq (by ring)
  · simp only [side, if_pos hi, if_neg hj]
    linarith
  · simp only [side, if_neg hi, if_pos hj]
    linarith
  · rw [hc i j hij (iff_of_false hi hj)]
    simp only [side, if_neg hi, if_neg hj]
    exact le_of_eq (by ring)

/-- If the vertices can be partitioned into two cliques, every
adjacency eigenvalue is at least -5/2. -/
theorem clique_bound (hG : Simple G) (v : Fin 6 → ℝ)
    (hc : ∀ i j, i ≠ j → (0 < v i ↔ 0 < v j) → G i j = 1)
    (hw : Eigen G y w) : -(5:ℝ)/2 ≤ y := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => strengthened_pair hG v w hc i j))
  have diag : (∑ i, ∑ j, if i = j then 4 * (w i)^2 else 0) = 4 * ∑ i, w i^2 := by
    simp [mul_sum]
  simp only [sum_add_distrib] at h
  rw [diag] at h
  have times (a : ℝ) (f : Fin 6 → Fin 6 → ℝ) :
      (∑ i, ∑ j, a * f i j) = a * ∑ i, ∑ j, f i j := by
    simp only [mul_sum]
  rw [times 3 (fun i j => w i * w j), times 4 (fun i j => w i * (G i j * w j)),
    eigen_form hw, sum_pair w, sum_pair (fun i => side v i * w i),
    sum_pair (fun i => side v i * |w i|), sum_pair (fun i => |w i|)] at h
  have hcauchy := cauchy_count univ w
  norm_num at hcauchy
  by_contra! hy
  nlinarith [mul_lt_mul_of_pos_right hy (sqmass_pos hw), sq_nonneg (∑ i, w i),
    sq_nonneg (∑ i, side v i * w i), sq_nonneg (∑ i, side v i * |w i|)]

/-- A joint spectral exclusion with no connectedness assumption. -/
theorem no_pair (hG : Simple G) (hx : 3/2 < x) (hy : y < -(5:ℝ)/2)
    (hxy : x < |y|) {v : Fin 6 → ℝ} (hv : Eigen G x v) (hw : Eigen G y w) : False := by
  obtain ⟨hp,hn⟩ := both_signs hG hv hw (full_support hG hy hw) hxy
  exact (not_le.mpr hy) (clique_bound hG v (two_cliques hG hx hv hp hn) hw)

theorem exclude_high_root (hG : Simple G) (hx : x^2+x=4) (h : 3/2 < x)
    {v : Fin 6 → ℝ} (hv : Eigen G x v) : False := by
  obtain ⟨u,hu⟩ := conjugate_eigen hG hx hv
  exact no_pair hG h (by linarith : -1-x < -(5:ℝ)/2)
    (by linarith [neg_le_abs (-1-x)]) hv hu

/-- Neither of the two conjugates can occur even in an arbitrary
disconnected six-vertex simple graph. -/
theorem exclude_six (hG : Simple G) (hx : x^2+x=4)
    {v : Fin 6 → ℝ} (hv : Eigen G x v) : False := by
  by_cases h : 3/2 < x
  · exact exclude_high_root hG hx h hv
  obtain ⟨u,hu⟩ := conjugate_eigen hG hx hv
  have hl : 3/2 < -1-x := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (sub_nonneg.mpr h')]
  exact exclude_high_root hG (by nlinarith : (-1-x)^2+(-1-x)=4) hl hu

end SingleCell
