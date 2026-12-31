import SingleCell.Model

namespace SingleCell

variable {T : Type} [AddCommGroup T] [DecidableEq T] {n : ℕ}

/-- A complex eigenstate supported in the origin cell, with the
eigen-equation imposed at every site, including all exterior sites. -/
def ComplexLocalized (G : Hops T n) (x : ℝ) (u : Fin n → ℂ) : Prop :=
  (∃ i, u i ≠ 0) ∧ ∀ (t : T) (i : Fin n),
    (∑ j, ∑ k ∈ G i j, if t + k = 0 then u j else 0) =
      (x : ℂ) * (if t = 0 then u i else 0)

theorem complex_of_real {G : Hops T n} {x : ℝ} {u : Fin n → ℝ}
    (hu : Localized G x u) : ComplexLocalized G x (fun i => (u i : ℂ)) := by
  obtain ⟨i, hi⟩ := hu.1
  refine ⟨⟨i, by simpa using hi⟩, ?_⟩
  intro t j
  simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal (hu.2 t j)

/-- One of the real or imaginary parts is nonzero. Each part obeys the
same real equations since all hopping amplitudes and the energy are real. -/
theorem real_of_complex {G : Hops T n} {x : ℝ} {u : Fin n → ℂ}
    (hu : ComplexLocalized G x u) : ∃ v, Localized G x v := by
  obtain ⟨i, hi⟩ := hu.1
  by_cases hre : (u i).re = 0
  · have him : (u i).im ≠ 0 := by
      intro hz
      exact hi (Complex.ext hre hz)
    refine ⟨fun j => (u j).im, ⟨i, him⟩, ?_⟩
    intro t j
    simpa [apply_ite Complex.im] using congrArg Complex.im (hu.2 t j)
  · refine ⟨fun j => (u j).re, ⟨i, hre⟩, ?_⟩
    intro t j
    simpa [apply_ite Complex.re] using congrArg Complex.re (hu.2 t j)

/-- Adjacency of the graph induced on one cell. -/
noncomputable def cellAdj (G : Hops T n) : Adj n :=
  fun i j => if (0 : T) ∈ G i j then 1 else 0

theorem cellAdj_simple {G : Hops T n} (hg : Valid G) : Simple (cellAdj G) := by
  constructor
  · intro i j
    unfold cellAdj
    split <;> simp
  · intro i j
    have h : (0 : T) ∈ G i j ↔ (0 : T) ∈ G j i := by
      simpa using hg.undirected i j 0
    simp only [cellAdj, h]
  · intro i
    simp [cellAdj, hg.loopless i]

theorem cellAdj_eigen {G : Hops T n} {x : ℝ} {v : Fin n → ℝ}
    (hv : Localized G x v) : Eigen (cellAdj G) x v := by
  refine ⟨hv.1, ?_⟩
  intro i
  simpa [cellAdj, ite_mul, Finset.sum_ite_eq'] using hv.2 0 i

/-- Restriction is necessary for a single-cell eigenstate. Exterior equations
are retained in ComplexLocalized and are not assumed to follow from restriction. -/
theorem restrict_cell {G : Hops T n} (hg : Valid G) {x : ℝ} {u : Fin n → ℂ}
    (hu : ComplexLocalized G x u) :
    ∃ (A : Adj n) (v : Fin n → ℝ), Simple A ∧ Eigen A x v := by
  obtain ⟨v, hv⟩ := real_of_complex hu
  exact ⟨cellAdj G, v, cellAdj_simple hg, cellAdj_eigen hv⟩

end SingleCell
