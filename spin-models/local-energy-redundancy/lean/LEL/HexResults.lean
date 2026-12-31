import LEL.Numbers
import LEL.AsymptoticsLocal

/-!
# Consequences for full hexagons

The asymptotic statements below apply to the dimensions of the original
Hamiltonian kernel and the actual number of local structure labels.
-/
noncomputable section
namespace LEL
open Filter Topology

theorem C6_limit :
    Tendsto (fun r : ℕ => (dimD (hex r) cSix : ℝ) / 2^(3*r*r+r)) atTop (𝓝 (1/2)) :=
  closedC_ratio _ exact_C6

theorem D6_limit :
    Tendsto (fun r : ℕ => (dimD (hex r) dSix : ℝ) / 2^(3*r*r+r)) atTop (𝓝 (1/4)) :=
  closedD_ratio _ exact_D6

theorem C6_correction :
    Tendsto (fun r : ℕ => ((dimD (hex r) cSix : ℝ) - 3/6 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2/6)) := closedC_second _ exact_C6

theorem D6_correction :
    Tendsto (fun r : ℕ => ((dimD (hex r) dSix : ℝ) - 3/12 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2/12)) := closedD_second _ exact_D6

theorem C6_exponent :
    Tendsto (fun r : ℕ => Real.log (dimD (hex r) cSix : ℝ) / ((hex r).card : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  simp only [hex_card]
  exact closedC_log _ exact_C6

theorem D6_exponent :
    Tendsto (fun r : ℕ => Real.log (dimD (hex r) dSix : ℝ) / ((hex r).card : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  simp only [hex_card]
  exact closedD_log _ exact_D6

theorem C6_scaled_fraction :
    Tendsto (fun r : ℕ => (2:ℝ)^(2*r+1) * (dimD (hex r) cSix : ℝ) /
      (nLocal (hex r) cSix : ℝ)) atTop (𝓝 3) :=
  localC_share _ _ exact_C6 structures_C6

theorem D6_scaled_fraction :
    Tendsto (fun r : ℕ => (2:ℝ)^(2*r+1) * (dimD (hex r) dSix : ℝ) /
      (nLocal (hex r) dSix : ℝ)) atTop (𝓝 3) :=
  localD_share _ _ exact_D6 structures_D6

theorem C6_fraction :
    Tendsto (fun r : ℕ => (dimD (hex r) cSix : ℝ) /
      (nLocal (hex r) cSix : ℝ)) atTop (𝓝 0) :=
  localC_fraction _ _ exact_C6 structures_C6

theorem D6_fraction :
    Tendsto (fun r : ℕ => (dimD (hex r) dSix : ℝ) /
      (nLocal (hex r) dSix : ℝ)) atTop (𝓝 0) :=
  localD_fraction _ _ exact_D6 structures_D6

/-- A row lists z, the two local structure counts, then the two displacement counts. -/
def row (r : ℕ) : ℕ × ℕ × ℕ × ℤ × ℤ :=
  ((hex r).card,nLocal (hex r) cSix,nLocal (hex r) dSix,
    (dimD (hex r) cSix : ℤ),(dimD (hex r) dSix : ℤ))

theorem row_formula (r : ℕ) :
    row r = (3*r*(r+1)+1,localC r / 6,localD r / 12,closedC r / 6,closedD r / 12) := by
  rw [row,hex_card,C6_local_integer,D6_local_integer,C6_integer,D6_integer]

theorem row_zero : row 0 = (1,2,2,0,0) := by rw [row_formula]; decide
theorem row_seven : row 1 = (7,28,26,3,3) := by rw [row_formula]; decide
theorem row_nineteen : row 2 = (19,87600,45336,6753,3504) := by rw [row_formula]; decide
theorem dim_thirty_seven :
    dimD (hex 3) cSix = 492114945 ∧ dimD (hex 3) dSix = 246106624 := by
  have hc := C6_integer 3
  have hd := D6_integer 3
  rw [show closedC 3 / 6 = (492114945 : ℤ) by decide] at hc
  rw [show closedD 3 / 12 = (246106624 : ℤ) by decide] at hd
  omega

end LEL
