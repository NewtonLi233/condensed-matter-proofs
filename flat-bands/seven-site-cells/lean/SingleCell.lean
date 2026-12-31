import SingleCell.Obstruction
import SingleCell.Restriction
import SingleCell.Witness

namespace SingleCell

open Finset

/-- Pad a smaller motif with isolated vertices. This step concerns finite
simple graphs only, before any periodic extension is considered. -/
theorem pad_six {n : ℕ} (hn : n ≤ 6) {A : Adj n} (hA : Simple A)
    {x : ℝ} {v : Fin n → ℝ} (hv : Eigen A x v) :
    ∃ (G : Adj 6) (u : Fin 6 → ℝ), Simple G ∧ Eigen G x u := by
  let e : Fin n → Fin 6 := Fin.castLE hn
  let u (i : Fin 6) : ℝ := if hi : i.val < n then v ⟨i.val,hi⟩ else 0
  let G : Adj 6 := fun i j => if hi : i.val < n then
    if hj : j.val < n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0
  have he (i : Fin n) : u (e i) = v i := by simp [e,u]
  have hg (i j : Fin n) : G (e i) (e j) = A i j := by simp [e,G]
  obtain ⟨k,hk⟩ := hv.1
  refine ⟨G,u,⟨?_,?_,?_⟩,⟨e k,by rw [he]; exact hk⟩,?_⟩
  · intro i j
    unfold G
    split_ifs <;> first | exact hA.binary _ _ | exact Or.inl rfl
  · intro i j
    unfold G
    split_ifs <;> first | exact hA.symm _ _ | rfl
  · intro i
    unfold G
    split_ifs <;> first | exact hA.diag _ | rfl
  · intro i
    by_cases hi : i.val < n
    · let a : Fin n := ⟨i.val,hi⟩
      have ie : i = e a := rfl
      rw [ie, he, ← hv.2 a]
      have inj : Function.Injective e := fun b c h => Fin.ext (congrArg (fun r : Fin 6 => r.val) h)
      rw [← sum_subset (subset_univ (univ.image e)) (f := fun j => G (e a) j * u j) (by
        intro j _ hj
        have hj' : ¬ j.val < n := fun ht =>
          hj (mem_image.mpr ⟨⟨j.val,ht⟩,mem_univ _,rfl⟩)
        simp [u,hj'])]
      rw [sum_image (fun b _ c _ h => inj h)]
      exact sum_congr rfl fun j _ => by rw [hg,he]
    · simp [G,u,hi]

/-- The exclusion applies to arbitrary dimension, hopping distances and
intercell bonds. Even the cell graph need not be connected. -/
theorem no_small_cell {T : Type} [AddCommGroup T] [DecidableEq T] {n : ℕ} (hn : n ≤ 6)
    {x : ℝ} (hx : x^2+x=4) {G : Hops T n} (hg : Valid G) {u : Fin n → ℂ}
    (hu : ComplexLocalized G x u) : False := by
  obtain ⟨A,v,ha,hv⟩ := restrict_cell hg hu
  obtain ⟨B,w,hb,hw⟩ := pad_six hn ha hv
  exact exclude_six hb hx hw

/-- The single-cell energy set. T can be any coordinates for a nonzero
finite-dimensional integer translation lattice. -/
def energies (n : ℕ) : Set ℝ :=
  {x | ∃ (T : Type) (_ : AddCommGroup T) (_ : DecidableEq T),
      (∃ d : ℕ, 0 < d ∧ Nonempty (T ≃+ (Fin d → ℤ))) ∧
      ∃ (G : Hops T n) (u : Fin n → ℂ), Valid G ∧ ComplexLocalized G x u}

def oneAxis : ℤ ≃+ (Fin 1 → ℤ) where
  toFun m := fun _ => m
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
  map_add' _ _ := rfl

/-- Each root needs exactly seven vertices for single-cell localization. -/
theorem minimal_seven {x : ℝ} (hx : x^2+x=4) :
    x ∈ energies 7 ∧ ∀ n : ℕ, n ≤ 6 → x ∉ energies n := by
  obtain ⟨u,hu⟩ := seven_flat hx
  constructor
  · exact ⟨ℤ,inferInstance,inferInstance,⟨1,by decide,⟨oneAxis⟩⟩,seven,_,
      seven_valid,complex_of_real hu⟩
  · rintro n hn ⟨T,hT,hD,_,G,w,hg,hw⟩
    exact no_small_cell hn hx hg hw

noncomputable def high : ℝ := (-1+Real.sqrt 17)/2
noncomputable def low : ℝ := (-1-Real.sqrt 17)/2

theorem root_pair : high^2+high=4 ∧ low^2+low=4 ∧ 3/2 < high ∧ low < -5/2 := by
  have he : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have h : 4 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4)).mpr (by norm_num)
  unfold high low
  constructor
  · nlinarith
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- The same connected chain realizes both new energies, with full
complex-valued single-cell states satisfying the equations everywhere. -/
theorem two_new_energies :
    Valid seven ∧ high ≠ low ∧
    ∀ x : ℝ, x = high ∨ x = low →
      (∃ u, ComplexLocalized seven x u) ∧ x ∈ energies 7 ∧
      ∀ n : ℕ, n ≤ 6 → x ∉ energies n := by
  obtain ⟨hh,hl,ha,hb⟩ := root_pair
  refine ⟨seven_valid, by linarith, ?_⟩
  intro x hx
  have he : x^2+x=4 := by rcases hx with rfl|rfl <;> assumption
  obtain ⟨u,hu⟩ := seven_flat he
  exact ⟨⟨_,complex_of_real hu⟩,minimal_seven he⟩

/-- Negative answer to the question immediately after (4.4). -/
theorem parity_false : ¬ (∀ k : ℕ, 0 < k → energies (2*k+1) = energies (2*k)) := by
  intro h
  have h7 : energies 7 = energies 6 := h 3 (by decide)
  obtain ⟨ha,hb⟩ := minimal_seven root_pair.1
  exact hb 6 le_rfl (h7 ▸ ha)

end SingleCell
