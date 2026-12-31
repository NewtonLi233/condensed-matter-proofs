import SingleCell.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Lemmas

namespace SingleCell

/-- Neither root of X²+X−4 is rational. If r were such a root, the
numerator of 2r+1 would be an integer whose square is 17. -/
theorem root_not_rat {x : ℝ} (hx : x ^ 2 + x = 4) (r : ℚ) : (r : ℝ) ≠ x := by
  intro hr
  let q : ℚ := 2 * r + 1
  have hq : q * q = 17 := by
    apply Rat.cast_injective (α := ℝ)
    simp only [q, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, hr]
    nlinarith
  have hn : q.num * q.num = 17 := by
    rw [← Rat.mul_self_num, hq]
    rfl
  by_cases h : q.num ≤ -5
  · nlinarith
  by_cases h' : 5 ≤ q.num
  · nlinarith
  have hlo : -4 ≤ q.num := by omega
  have hhi : q.num ≤ 4 := by omega
  nlinarith

/-- A rational coordinate of a nonzero real number detects it. -/
theorem detecting_coord {y : ℝ} (hy : y ≠ 0) : ∃ F : ℝ →ₗ[ℚ] ℚ, F y ≠ 0 := by
  let B := Basis.ofVectorSpace ℚ ℝ
  have h : ¬ ∀ i, B.coord i y = 0 := mt B.forall_coord_eq_zero_iff.mp hy
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact ⟨B.coord i, hi⟩

variable {n : ℕ}

/-- Taking a rational coordinate commutes with a binary matrix. -/
theorem coord_action {A : Adj n} (hA : Simple A) (F : ℝ →ₗ[ℚ] ℚ)
    (v : Fin n → ℝ) (i : Fin n) :
    (∑ j, A i j * (F (v j) : ℝ)) = (F (∑ j, A i j * v j) : ℝ) := by
  rw [map_sum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases hA.binary i j with h | h <;> simp [h]

/-- For a rational coordinate F put a=F(v), b=F(xv). Then Aa=b,
Ab=4a−b. Thus b−xa is a nonzero eigenvector for the other root. -/
theorem conjugate_eigen_general {A : Adj n} (hA : Simple A) {x : ℝ} (hx : x ^ 2 + x = 4)
    {v : Fin n → ℝ} (hv : Eigen A x v) : ∃ w, Eigen A (-1-x) w := by
  obtain ⟨k, hk⟩ := hv.1
  obtain ⟨F, hF⟩ := detecting_coord hk
  let a : Fin n → ℝ := fun i => (F (v i) : ℝ)
  let b : Fin n → ℝ := fun i => (F (x * v i) : ℝ)
  have ha (i : Fin n) : (∑ j, A i j * a j) = b i := by
    unfold a b
    rw [coord_action hA, hv.2]
  have hb (i : Fin n) : (∑ j, A i j * b j) = 4 * a i - b i := by
    have h : (∑ j, A i j * (x * v j)) = (4 : ℕ) • v i - x * v i := by
      calc
        _ = x * ∑ j, A i j * v j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [hv.2, nsmul_eq_mul]
          norm_num
          linear_combination v i * hx
    unfold a b
    rw [coord_action hA F (fun j => x * v j), h, map_sub, map_nsmul, nsmul_eq_mul]
    norm_num
  refine ⟨fun i => b i - x * a i, ⟨k, ?_⟩, ?_⟩
  · intro hz
    apply root_not_rat hx (F (x * v k) / F (v k))
    rw [Rat.cast_div, div_eq_iff (Rat.cast_ne_zero.mpr hF)]
    exact sub_eq_zero.mp hz
  · intro i
    calc
      _ = (∑ j, A i j * b j) - x * ∑ j, A i j * a j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [ha, hb]
        linear_combination -a i * hx

/-- Specialization to the six-vertex obstruction. -/
theorem conjugate_eigen {A : Adj 6} (hA : Simple A) {x : ℝ} (hx : x ^ 2 + x = 4)
    {v : Fin 6 → ℝ} (hv : Eigen A x v) : ∃ w, Eigen A (-1-x) w :=
  conjugate_eigen_general hA hx hv

end SingleCell
