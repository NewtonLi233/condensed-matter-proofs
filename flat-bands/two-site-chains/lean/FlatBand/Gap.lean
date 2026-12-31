import FlatBand.Bloch
import Mathlib.Analysis.Complex.Basic

namespace FlatBand

/-- The two polynomials of the short example are 1+z+z^4 and 1+z^2+z^7. -/
theorem example_polys (z : ℂ) :
    poly exampleThree.p z = 1 + z + z^4 ∧ poly exampleThree.q z = 1 + z^2 + z^7 := by
  unfold poly
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change z ^ (0 : ℤ) + z ^ (1 : ℤ) + z ^ (4 : ℤ) = _ ∧
    z ^ (0 : ℤ) + z ^ (2 : ℤ) + z ^ (7 : ℤ) = _
  norm_num [zpow_ofNat]

theorem example_edges :
    exampleThree.cell.a = {-4,-3,-1,1,3,4} ∧
    exampleThree.cell.b = {-7,-5,-2,2,5,7} ∧
    exampleThree.cell.c = {-7,-6,-3,-2,-1,0,1,2,4} := by
  decide

noncomputable def separation (z : ℂ) : ℝ :=
  Complex.normSq (poly exampleThree.p z) + Complex.normSq (poly exampleThree.q z)

theorem square_on_circle {n : ℕ} (p : Fin n → ℤ) {z : ℂ} (hz : z * star z = 1) :
    poly p z * poly p (z⁻¹) = (Complex.normSq (poly p z) : ℂ) := by
  rw [← Complex.mul_conj, starRingEnd_apply, inv_eq_of_mul_eq_one_right hz]
  simp only [poly, star_sum, star_zpow₀]

/-- This predicate spells out the two eigenvalue equations at a single phase. -/
def Cell.AtPhase (G : Cell) (z E : ℂ) : Prop :=
  ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
    symb G.a z * u + symb G.c z * v = E * u ∧
    symb G.c (z⁻¹) * u + symb G.b z * v = E * v

theorem two_energies {z : ℂ} (hz : z * star z = 1) (E : ℂ) :
    exampleThree.cell.AtPhase z E ↔ E = -3 ∨ E = (separation z : ℂ) - 3 := by
  let G := exampleThree.cell
  have ha : symb G.a z + 3 = (Complex.normSq (poly exampleThree.p z) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      (symb_inside exampleThree.hp (unit_ne_zero hz)).trans (square_on_circle exampleThree.p hz)
  have hb : symb G.b z + 3 = (Complex.normSq (poly exampleThree.q z) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      (symb_inside exampleThree.hq (unit_ne_zero hz)).trans (square_on_circle exampleThree.q hz)
  have hd : (symb G.a z + 3) * (symb G.b z + 3) = symb G.c z * symb G.c (z⁻¹) := by
    simpa only [Nat.cast_ofNat] using determinant exampleThree (unit_ne_zero hz)
  have ht : (separation z : ℂ) = symb G.a z + 3 + (symb G.b z + 3) := by
    rw [ha,hb,separation,Complex.ofReal_add]
  unfold Cell.AtPhase
  rw [two_by_two, ← hd, ← sub_eq_zero, show
    (symb G.a z - E) * (symb G.b z - E) - (symb G.a z + 3) * (symb G.b z + 3) =
    (E - (-3)) * (E - ((separation z : ℂ) - 3)) by rw [ht]; ring]
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- An auxiliary ruler whose nonzero differences partition into the AA and BB
displacements. It certifies a positive gap by a single squared modulus. -/
def gapRuler (i : Fin 4) : ℤ :=
  if i.val = 0 then 0 else if i.val = 3 then 7 else i.val + 3

theorem gap_ruler : Ruler gapRuler := by
  unfold Ruler Function.Injective
  decide

theorem gap_poly (z : ℂ) : poly gapRuler z = 1 + z^4 + z^5 + z^7 := by
  unfold poly
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change z ^ (0 : ℤ) + (z ^ (4 : ℤ) + z ^ (5 : ℤ) + z ^ (7 : ℤ)) = _
  norm_num [zpow_ofNat]
  ring

theorem gap_identity {z : ℂ} (hz : z * star z = 1) :
    separation z = 2 + Complex.normSq (1 + z^4 + z^5 + z^7) := by
  have hset : inside gapRuler = inside exampleThree.p ∪ inside exampleThree.q := by decide
  have hd : Disjoint (inside exampleThree.p) (inside exampleThree.q) := by decide
  have hsum : symb (inside gapRuler) z =
      symb (inside exampleThree.p) z + symb (inside exampleThree.q) z := by
    rw [hset]
    exact Finset.sum_union hd
  apply Complex.ofReal_injective
  rw [separation, ← gap_poly, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_ofNat,
    ← square_on_circle _ hz, ← square_on_circle _ hz, ← square_on_circle _ hz,
    ← symb_inside exampleThree.hp (unit_ne_zero hz),
    ← symb_inside exampleThree.hq (unit_ne_zero hz),
    ← symb_inside gap_ruler (unit_ne_zero hz), hsum]
  norm_num
  ring

theorem gap_lower {z : ℂ} (hz : z * star z = 1) : 2 ≤ separation z := by
  rw [gap_identity hz]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

/-- The minimum separation is attained at the zone boundary. -/
theorem exact_gap :
    (∀ z : ℂ, z * star z = 1 → 2 ≤ separation z) ∧
    (-1 : ℂ) * star (-1 : ℂ) = 1 ∧ separation (-1) = 2 ∧ separation 1 = 18 := by
  refine ⟨fun _ hz => gap_lower hz, by simp, ?_, ?_⟩
  · rw [gap_identity (by simp)]
    norm_num
  · rw [gap_identity (by simp)]
    norm_num [Complex.normSq_apply]

end FlatBand
