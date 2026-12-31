import LEL.Exact
import LEL.Covariance
import LEL.LocalSize

/-!
# Counting the local structures in the same coordinates

A label is used once per point-group orbit. Taking the trace of the
unnormalised symmetry average gives the local count with no free constant lost.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

abbrev nLocal (S : Patch) (G : Finset Sym) := (structureLabels S G).card

variable {S : Patch} {G : Finset Sym}

def liftLabels (S : Patch) (G : Finset Sym) : (↥(structureLabels S G) → ℝ) →ₗ[ℝ] Land S where
  toFun f := f ∘ structureLabel S G
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sampleLabels (H : PointGroup S G) : Land S →ₗ[ℝ] (↥(structureLabels S G) → ℝ) where
  toFun f := f ∘ (Function.surjInv (structureLabel_orbits H).onto)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_lift (H : PointGroup S G) (f : ↥(structureLabels S G) → ℝ) :
    sampleLabels H (liftLabels S G f) = f := by
  funext i
  exact congrArg f (Function.rightInverse_surjInv (structureLabel_orbits H).onto i)

theorem invariant_lift (H : PointGroup S G) (f : ↥(structureLabels S G) → ℝ) :
    Invariant G (liftLabels S G f) := by
  intro g hg A B h
  exact congrArg f (((structureLabel_orbits H).fibers A B).mpr ⟨g,hg,h⟩)

theorem lift_sample (H : PointGroup S G) {f : Land S} (hf : Invariant G f) :
    liftLabels S G (sampleLabels H f) = f := by
  funext A
  let p := structureLabel S G
  let j := Function.surjInv (structureLabel_orbits H).onto
  have he : p (j (p A)) = p A := Function.rightInverse_surjInv (structureLabel_orbits H).onto _
  obtain ⟨g,hg,e⟩ := ((structureLabel_orbits H).fibers _ _).mp he
  exact hf g hg _ _ e

theorem local_average_trace (H : PointGroup S G) :
    LinearMap.trace ℝ (Land S) (symSum H.stable) = (G.card : ℝ) * (nLocal S G : ℝ) := by
  let f := (sampleLabels H).comp (symSum H.stable)
  let k := liftLabels S G
  have he : k.comp f = symSum H.stable := by
    apply LinearMap.ext
    intro c
    exact lift_sample H (invariant_symSum H c)
  have hk : f.comp k = (G.card : ℝ) • LinearMap.id := by
    apply LinearMap.ext
    intro c
    change sampleLabels H (symSum H.stable (liftLabels S G c)) = (G.card : ℝ) • c
    rw [symSum_eq H.stable (invariant_lift H c),map_smul,sample_lift]
  rw [← he,LinearMap.trace_comp_comm',hk,map_smul,LinearMap.trace_id,Module.finrank_pi,
    Fintype.card_coe,smul_eq_mul]

theorem local_burnside (H : PointGroup S G) :
    G.card * nLocal S G = ∑ g ∈ G, (localFixed S g).card := by
  have ht := (local_average_trace H).symm
  unfold symSum at ht
  rw [map_sum] at ht
  simp only [pull_trace] at ht
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_sum,ht]
  exact sum_coe_sort G (fun g => ((localFixed S g).card : ℝ))

theorem structures_C6 (r : ℕ) : 6 * nLocal (hex r) cSix = localC r := by
  simpa only [cSix_card,loc_count,localSumC] using local_burnside (hexC r)

theorem structures_D6 (r : ℕ) : 12 * nLocal (hex r) dSix = localD r := by
  simpa only [dSix_card,loc_count,localSumD] using local_burnside (hexD r)

theorem C6_local_integer (r : ℕ) : nLocal (hex r) cSix = localC r / 6 := by
  rw [← structures_C6]
  omega

theorem D6_local_integer (r : ℕ) : nLocal (hex r) dSix = localD r / 12 := by
  rw [← structures_D6]
  omega

end LEL
