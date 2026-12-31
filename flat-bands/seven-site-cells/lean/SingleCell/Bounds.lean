import SingleCell.Basic

namespace SingleCell

open Finset

variable {n : ℕ} {A : Adj n} {x y : ℝ} {v w : Fin n → ℝ}

/-- Twice a single adjacency contribution lies above the signed product
minus its magnitude. This uses only the allowed values 0,1. -/
theorem edge_bound (hA : Simple A) (u : Fin n → ℝ) (i j : Fin n) :
    u i * u j ≤ 2 * (u i * (A i j * u j)) + |u i| * |u j| := by
  rw [← abs_mul]
  rcases hA.binary i j with h|h
  · simpa only [h, zero_mul, mul_zero, zero_add] using le_abs_self (u i * u j)
  · rw [h, one_mul]
    linarith [neg_le_abs (u i * u j)]

theorem sum_pair (u : Fin n → ℝ) : (∑ i, ∑ j, u i * u j) = (∑ i, u i)^2 := by
  rw [sq, sum_mul_sum]

theorem eigen_form (hw : Eigen A y w) :
    (∑ i, ∑ j, w i * (A i j * w j)) = y * ∑ i, w i ^ 2 := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, hw.2]
  ring

theorem sqmass_pos (hw : Eigen A y w) : 0 < ∑ i, w i ^ 2 := by
  obtain ⟨i,hi⟩ := hw.1
  exact sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, mem_univ i,sq_pos_of_ne_zero hi⟩

theorem cauchy_count (S : Finset (Fin n)) (u : Fin n → ℝ) :
    (∑ i ∈ S, |u i|)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |u i|)

/-- The negative root is below -5/2. No eigenvector there can vanish
at even one vertex of a six-vertex simple graph. -/
theorem full_support {G : Adj 6} (hG : Simple G) {u : Fin 6 → ℝ}
    (hy : y < -(5:ℝ)/2) (hu : Eigen G y u) : ∀ i, u i ≠ 0 := by
  intro k hk
  have hc := cauchy_count (univ.erase k) u
  rw [sum_erase_eq_sub (mem_univ k),sum_erase_eq_sub (mem_univ k),
    card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin,hk] at hc
  norm_num at hc
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => edge_bound hG u i j))
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [← sum_mul, ← sq, hu.2] at h
  have he : (∑ i, u i * (y * u i)) = y * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at h
  nlinarith [mul_lt_mul_of_pos_right hy (sqmass_pos hu), sq_nonneg (∑ i, u i)]

/-- An everywhere nonzero lower eigenmode forces a higher mode with
smaller absolute energy to have both signs. -/
theorem no_nonnegative (hA : Simple A) (hv : Eigen A x v) (hw : Eigen A y w)
    (hn : ∀ i, w i ≠ 0) (hxy : x < |y|) (h : ∀ i, 0 ≤ v i) : False := by
  have row (i : Fin n) : |y| * |w i| ≤ ∑ j, A i j * |w j| := by
    rw [← abs_mul, ← hw.2 i]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ A i j by rcases hA.binary i j with a|a <;> simp [a])]
  obtain ⟨r,hr⟩ := hv.1
  have hp : 0 < ∑ i, v i * |w i| :=
    sum_pos' (fun i _ => mul_nonneg (h i) (abs_nonneg _))
      ⟨r, mem_univ r, mul_pos (lt_of_le_of_ne (h r) hr.symm) (abs_pos.mpr (hn r))⟩
  apply (not_le.mpr (mul_lt_mul_of_pos_right hxy hp))
  calc
    _ = ∑ i, v i * (|y| * |w i|) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, v i * (∑ j, A i j * |w j|) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (h i)
    _ = ∑ j, |w j| * (∑ i, A j i * v i) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [hA.symm i j]
      ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hv.2]
      ring

theorem both_signs (hA : Simple A) (hv : Eigen A x v) (hw : Eigen A y w)
    (hn : ∀ i, w i ≠ 0) (hxy : x < |y|) :
    (∃ i, 0 < v i) ∧ (∃ i, v i < 0) := by
  have negv : Eigen A x (fun i => -v i) := by
    obtain ⟨i,hi⟩ := hv.1
    refine ⟨⟨i,neg_ne_zero.mpr hi⟩,fun j => ?_⟩
    simp only [mul_neg,sum_neg_distrib,hv.2]
  constructor
  · by_contra! h
    exact no_nonnegative hA negv hw hn hxy fun i => neg_nonneg.mpr (h i)
  · by_contra! h
    exact no_nonnegative hA hv hw hn hxy h

end SingleCell
