import FlatBand.Compact
import FlatBand.Rulers
import FlatBand.Lower

namespace FlatBand

variable {n : ℕ} {p q : Fin n → ℤ}

noncomputable def poly (p : Fin n → ℤ) (z : ℂ) : ℂ := ∑ i, z ^ p i

/-- Flatness means that for every point on the circle there is a nonzero
two-component eigenvector of the actual Bloch matrix of the displacement sets. -/
def Cell.FlatAt (G : Cell) (E : ℂ) : Prop :=
  ∀ z : ℂ, z * star z = 1 → ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
    symb G.a z * u + symb G.c z * v = E * u ∧
    symb G.c (z⁻¹) * u + symb G.b z * v = E * v

/-- A direct two-row proof, including a completely degenerate fiber. -/
theorem two_by_two (a b c d e : ℂ) :
    (∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + c * v = e * u ∧ d * u + b * v = e * v)
      ↔ (a - e) * (b - e) = c * d := by
  constructor
  · rintro ⟨u,v,h,h₁,h₂⟩
    rcases h with hu | hv
    · apply mul_right_cancel₀ hu
      linear_combination (b-e) * h₁ - c * h₂
    · apply mul_right_cancel₀ hv
      linear_combination (a-e) * h₂ - d * h₁
  · intro h
    by_cases hc : c = 0
    · by_cases ha : a = e
      · by_cases hd : d = 0
        · exact ⟨1,0,.inl one_ne_zero,by simp [ha],by simp [hd]⟩
        · exact ⟨e-b,d,.inr hd,by simp [hc,ha],by ring⟩
      · have hb : b = e := sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [hc] using h)).resolve_left
          (sub_ne_zero.mpr ha))
        exact ⟨0,1,.inr one_ne_zero,by simp [hc],by simp [hb]⟩
    · exact ⟨c,e-a,.inl hc,by ring,by linear_combination -h⟩

theorem flat_iff (G : Cell) (m : ℕ) :
    G.FlatAt (-(m : ℂ)) ↔ ∀ z : ℂ, z * star z = 1 →
     (symb G.a z + m) * (symb G.b z + m) = symb G.c z * symb G.c (z⁻¹) := by
  simp only [Cell.FlatAt, two_by_two, sub_neg_eq_add]

theorem poly_product (p q : Fin n → ℤ) {z : ℂ} (hz : z ≠ 0) :
    (∑ i, ∑ j, z ^ (p i - q j)) = poly p z * poly q (z⁻¹) := by
  simp only [poly, Finset.sum_mul_sum, zpow_sub₀ hz, div_eq_mul_inv, inv_zpow]

theorem symb_inside (hp : Ruler p) {z : ℂ} (hz : z ≠ 0) :
    symb (inside p) z + n = poly p z * poly p (z⁻¹) := by
  simpa only [symb, zpow_zero, mul_one, poly_product p p hz] using
    compact_expand_inside hp (fun k => z ^ k)

theorem symb_between (hc : Mixed p q) {z : ℂ} (hz : z ≠ 0) :
    symb (between p q) z = poly p z * poly q (z⁻¹) := by
  exact (compact_expand_cross hc (fun k => z ^ k)).trans (poly_product p q hz)

/-- The Laurent determinant vanishes on the entire punctured complex plane. -/
theorem determinant (M : Marks n) {z : ℂ} (hz : z ≠ 0) :
    (symb M.cell.a z + n) * (symb M.cell.b z + n) =
      symb M.cell.c z * symb M.cell.c (z⁻¹) := by
  simp only [Marks.cell, symb_inside M.hp hz, symb_inside M.hq hz,
    symb_between M.hc hz, symb_between M.hc (inv_ne_zero hz), inv_inv]
  ring

theorem unit_ne_zero {z : ℂ} (hz : z * star z = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem bloch_flat (M : Marks n) : M.cell.FlatAt (-(n : ℂ)) :=
  (flat_iff _ _).mpr fun _ hz => determinant M (unit_ne_zero hz)

theorem size_inside (hp : Ruler p) : (inside p).card + n = n ^ 2 := by
  have h := symb_inside hp (show (1 : ℂ) ≠ 0 from one_ne_zero)
  simp [poly, symb, ← sq] at h
  exact_mod_cast h

theorem size_between (hc : Mixed p q) : (between p q).card = n ^ 2 := by
  have h := symb_between hc (show (1 : ℂ) ≠ 0 from one_ne_zero)
  simp [poly, symb, ← sq] at h
  exact_mod_cast h

def Cell.degreeA (G : Cell) := G.a.card + G.c.card
def Cell.degreeB (G : Cell) := G.b.card + G.c.card

theorem degrees (M : Marks n) :
    M.cell.degreeA + n = 2*n^2 ∧ M.cell.degreeB + n = 2*n^2 := by
  have hp := size_inside M.hp
  have hq := size_inside M.hq
  simp only [Cell.degreeA, Cell.degreeB, Marks.cell, size_between M.hc]
  omega

theorem min_degree_sum (G : Cell) (hg : Valid G) (h : G.FlatAt (-(n : ℂ))) :
    4*n^2 ≤ G.degreeA + G.degreeB + 2*n := by
  have := sharp_lower G.a G.b G.c n hg.zeroA hg.zeroB hg.revB ((flat_iff G n).mp h)
  unfold Cell.degreeA Cell.degreeB
  omega

/-- One family works for every n ≥ 2. Optimality compares against all valid
one-dimensional two-site cells, with no range bound on competing cells. -/
theorem optimal_family (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : Cell, Valid G ∧ G.FlatAt (-(n : ℂ)) ∧ G.CompactAt (-(n : ℂ)) ∧
      G.degreeA + n = 2*n^2 ∧ G.degreeB + n = 2*n^2 ∧
      ∀ H : Cell, Valid H → H.FlatAt (-(n : ℂ)) →
        G.degreeA + G.degreeB ≤ H.degreeA + H.degreeB := by
  let M := family n hn
  obtain ⟨ha,hb⟩ := degrees M
  refine ⟨M.cell, valid_cell M, bloch_flat M, compact_flat M hn, ha, hb, ?_⟩
  intro H hH hf
  have := min_degree_sum H hH hf
  omega

/-- An affirmative answer to the existence question after Fig. 11 of
Sabri and Youssef, with the extra property of minimum degree sum. -/
theorem beyond_three_values :
    ∃ (G : Cell) (E : ℂ), Valid G ∧ E ≠ 0 ∧ E ≠ -1 ∧ E ≠ -2 ∧
      E = -3 ∧ G.FlatAt E ∧ G.CompactAt E ∧ G.degreeA = 15 ∧ G.degreeB = 15 ∧
      ∀ H : Cell, Valid H → H.FlatAt E → 30 ≤ H.degreeA + H.degreeB := by
  refine ⟨exampleThree.cell,-3,valid_cell exampleThree,by norm_num,by norm_num,
    by norm_num,rfl,?_,?_,?_,?_,?_⟩
  · simpa using bloch_flat exampleThree
  · simpa using compact_flat exampleThree (by decide)
  · have := (degrees exampleThree).1
    omega
  · have := (degrees exampleThree).2
    omega
  · intro H hH hf
    have := min_degree_sum (n := 3) H hH (by simpa using hf)
    omega

end FlatBand
