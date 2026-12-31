import LEL.Period
import LEL.Infinite
import LEL.Spectrum
import LEL.MirrorExample

/-!
# Energy displacements in binary lattice spin systems

* Physical definition and thermodynamic equivalences: Model, Kernel, Thermo,
  Infinite, Covariance, Period.
* Finite point-group trace and exact hexagonal counts: Character, Exact,
  Numbers, HexResults.
* Arbitrary shapes: PairWitnessCriterion, Growth, Exponent, MirrorExample.
* Sharp growth intervals: Spectrum, Realization and Dilute.

The public statements below tie the two-site criterion and the exact counts
to the same finite hexagon. All cited lemmas are in namespace LEL.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

theorem hex_pair_max {G : Finset Sym} {r : ℕ} (H : PointGroup (hex r) G) (hr : 1 ≤ r) :
    pairMaxOverlap (hex r) G = 3*r*r+r := by
  rw [pairMaxOverlap_eq H]
  apply le_antisymm
  · apply Finset.sup_le
    intro v hv
    exact hex_shift_le r v (mem_erase.mp (mem_filter.mp hv).1).1
  · have h0 : (0 : Site) ∈ hex r := by simp
    have he : ((1,0) : Site) ∈ hex r := by rw [hex_mem]; simp; omega
    have hd : ((1,0) : Site) ∈ goodDirs (hex r) G := by
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,?_⟩,?_⟩
      · exact mem_image.mpr ⟨((1,0),0),mem_product.mpr ⟨he,h0⟩,sub_zero _⟩
      · refine ⟨{0},singleton_subset_iff.mpr (mem_filter.mpr ⟨h0,by rw [zero_add]; exact he⟩),?_⟩
        intro g _ e
        simp only [image_singleton,map_zero,shift,zero_add,singleton_inj] at e
        exact (by decide : (0 : Site) ≠ (1,0)) e
    exact le_trans (hex_shift_card r).symm.le
      (le_sup (f := fun v => (overlap (hex r) v).card) hd)

theorem row_thirty_seven : row 3 = (37,22906582400,11454601920,492114945,246106624) := by
  rw [row_formula]
  decide

theorem row_sixty_one :
    row 4 = (61,384307168560896000,192153595017866240,2157974787850241,1078987628806144) := by
  rw [row_formula]
  decide

end LEL
