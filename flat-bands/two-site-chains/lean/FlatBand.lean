import FlatBand.Gap
import FlatBand.Radius

namespace FlatBand

/-- A single two-site model attains the minimum possible degree sum and the
minimum hopping radius at energy -3, with a nonzero compact eigenfunction and
an isolated flat band. Energies use the adjacency sign convention. -/
theorem short_optimal_model :
    let G := exampleThree.cell
    Valid G ∧ G.FlatAt (-3) ∧ G.CompactAt (-3) ∧
    G.degreeA = 15 ∧ G.degreeB = 15 ∧
    (∀ k ∈ G.a ∪ G.b ∪ G.c, k.natAbs ≤ 7) ∧
    (∀ H : Cell, Valid H → H.FlatAt (-3) →
      30 ≤ H.degreeA + H.degreeB ∧ ∃ k ∈ H.a ∪ H.b, 7 ≤ k.natAbs) ∧
    (∀ z : ℂ, z * star z = 1 → 2 ≤ separation z ∧
      ∀ E : ℂ, G.AtPhase z E ↔ E = -3 ∨ E = (separation z : ℂ) - 3) ∧
    separation (-1) = 2 ∧ separation 1 = 18 := by
  have ha := (degrees exampleThree).1
  have hb := (degrees exampleThree).2
  refine ⟨valid_cell exampleThree, by simpa using bloch_flat exampleThree,
    by simpa using compact_flat exampleThree (by decide), ?_, ?_, radius_attained, ?_,
    fun _ h => ⟨gap_lower h, two_energies h⟩, exact_gap.2.2⟩
  · change exampleThree.cell.degreeA = 15
    omega
  · change exampleThree.cell.degreeB = 15
    omega
  · intro H hv hf
    have := min_degree_sum (n := 3) H hv (by simpa using hf)
    exact ⟨by omega, radius_lower H hv hf⟩

end FlatBand
