import FlatBand
import Mathlib.Data.Real.Sqrt

namespace FlatBand

def shiftedP (i : Fin 3) : ℤ := if i.val = 2 then 5 else i.val
def fixedQ (i : Fin 3) : ℤ := if i.val = 2 then 10 else 2 * (i.val : ℤ)

def controlFour : Marks 3 where
  p := sampleP
  q := fixedQ
  hp := exampleThree.hp
  hq := by unfold Ruler Function.Injective; decide
  hc := by unfold Mixed; decide
  step := exampleThree.step
  bridge := by rw [mem_between]; exact ⟨0,0,by decide⟩

def controlFive : Marks 3 where
  p := shiftedP
  q := fixedQ
  hp := by unfold Ruler Function.Injective; decide
  hq := controlFour.hq
  hc := by unfold Mixed; decide
  step := by rw [mem_inside]; exact ⟨1,0,by decide,by decide⟩
  bridge := by rw [mem_between]; exact ⟨0,0,by decide⟩

def Matched (G : Cell) : Prop :=
  Valid G ∧ G.FlatAt (-3) ∧ G.CompactAt (-3) ∧ G.degreeA = 15 ∧ G.degreeB = 15 ∧
  10 ∈ G.b ∧ (∀ k ∈ G.a ∪ G.b ∪ G.c, k.natAbs ≤ 10)

theorem matched_controls : Matched controlFour.cell ∧ Matched controlFive.cell := by
  have aux (M : Marks 3) (h : 10 ∈ M.cell.b)
      (r : ∀ k ∈ M.cell.a ∪ M.cell.b ∪ M.cell.c, k.natAbs ≤ 10) : Matched M.cell := by
    obtain ⟨ha,hb⟩ := degrees M
    exact ⟨valid_cell M, by simpa using bloch_flat M, by simpa using compact_flat M (by decide),
      by omega, by omega, h,r⟩
  exact ⟨aux controlFour (by decide) (by decide), aux controlFive (by decide) (by decide)⟩

noncomputable def splitAt (M : Marks 3) (z : ℂ) : ℝ :=
  Complex.normSq (poly M.p z) + Complex.normSq (poly M.q z)

theorem control_spectrum (M : Marks 3) {z : ℂ} (hz : z * star z = 1) (E : ℂ) :
    M.cell.AtPhase z E ↔ E = -3 ∨ E = (splitAt M z : ℂ) - 3 := by
  have ha : symb M.cell.a z + 3 = (Complex.normSq (poly M.p z) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      (symb_inside M.hp (unit_ne_zero hz)).trans (square_on_circle M.p hz)
  have hb : symb M.cell.b z + 3 = (Complex.normSq (poly M.q z) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      (symb_inside M.hq (unit_ne_zero hz)).trans (square_on_circle M.q hz)
  have hd : (symb M.cell.a z + 3) * (symb M.cell.b z + 3) =
      symb M.cell.c z * symb M.cell.c (z⁻¹) := by
    simpa only [Nat.cast_ofNat] using determinant M (unit_ne_zero hz)
  have ht : (splitAt M z : ℂ) = symb M.cell.a z + 3 + (symb M.cell.b z + 3) := by
    rw [ha,hb,splitAt,Complex.ofReal_add]
  unfold Cell.AtPhase
  rw [two_by_two, ← hd, ← sub_eq_zero, show
    (symb M.cell.a z - E) * (symb M.cell.b z - E) - (symb M.cell.a z + 3) * (symb M.cell.b z + 3) =
    (E - (-3)) * (E - ((splitAt M z : ℂ) - 3)) by rw [ht]; ring]
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem control_poly (z : ℂ) :
    poly controlFour.p z = 1+z+z^4 ∧ poly controlFive.p z = 1+z+z^5 ∧
    poly fixedQ z = 1+z^2+z^10 := by
  refine ⟨(example_polys z).1, ?_⟩
  unfold poly
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change z ^ (0 : ℤ) + z ^ (1 : ℤ) + z ^ (5 : ℤ) = _ ∧
    z ^ (0 : ℤ) + z ^ (2 : ℤ) + z ^ (10 : ℤ) = _
  norm_num [zpow_ofNat]

theorem four_isolated {z : ℂ} (hz : z * star z = 1) : 0 < splitAt controlFour z := by
  have ne : poly controlFour.p z ≠ 0 := by
    rw [(control_poly z).1]
    intro h
    have hc := congrArg star h
    simp only [star_add,star_pow,star_one,star_zero] at hc
    have h4 : z^4 * (star z)^4 = 1 := by rw [← mul_pow,hz,one_pow]
    have hd : z^3 = z := by
      linear_combination z^4 * hc - h - z^3 * hz - h4
    have h2 : z^2 = 1 := by
      apply mul_left_cancel₀ (unit_ne_zero hz)
      linear_combination hd
    rcases sq_eq_one_iff.mp h2 with he|he <;> norm_num [he] at h
  exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (Complex.normSq_nonneg _)
    (Ne.symm (mt Complex.normSq_eq_zero.mp ne))) (Complex.normSq_nonneg _)

theorem cube_root_contrast {z : ℂ} (hu : z * star z = 1) (h : 1+z+z^2 = 0) :
    splitAt controlFour z = 3 ∧ splitAt controlFive z = 0 := by
  have hc : z^3 = 1 := by linear_combination (z-1) * h
  have h4 : z^4 = z := by linear_combination z * hc
  have h5 : z^5 = z^2 := by linear_combination z^2 * hc
  have h10 : z^10 = z := by rw [show (10 : ℕ) = 5*2 by decide, pow_mul, h5, ← pow_mul]; exact h4
  have hz : star z = z^2 := by
    apply mul_left_cancel₀ (unit_ne_zero hu)
    rw [hu,← pow_succ',hc]
  have q : poly fixedQ z = 0 := by rw [(control_poly z).2.2, h10]; linear_combination h
  have p : poly controlFive.p z = 0 := by rw [(control_poly z).2.1, h5, h]
  have w : Complex.normSq (poly controlFour.p z) = 3 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, starRingEnd_apply, (control_poly z).1, h4, Complex.ofReal_ofNat]
    simp only [star_add, star_one, hz]
    linear_combination 2*h + 4*hc
  change Complex.normSq (poly controlFour.p z) + Complex.normSq (poly fixedQ z) = 3 ∧
    Complex.normSq (poly controlFive.p z) + Complex.normSq (poly fixedQ z) = 0
  simp [q,p,w]

theorem touching_witness : ∃ z : ℂ, z * star z = 1 ∧ 1 + z + z^2 = 0 ∧
    splitAt controlFour z = 3 ∧ splitAt controlFive z = 0 := by
  let z : ℂ := ⟨-1/2,Real.sqrt 3 / 2⟩
  have ht : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj,
        Complex.normSq_apply]
    change (-1/2 : ℝ)*(-1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2)=1
    nlinarith
  have h : 1+z+z^2 = 0 := by
    apply Complex.ext
    · simp [z,pow_two,Complex.mul_re]
      nlinarith
    · simp [z,pow_two,Complex.mul_im]
      ring
  exact ⟨z,hu,h,cube_root_contrast hu h⟩

end FlatBand
