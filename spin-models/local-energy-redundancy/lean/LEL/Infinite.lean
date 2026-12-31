import LEL.Projector
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Boundary cancellation for arbitrary infinite spin configurations

An infinite configuration is its set of up spins. The patch S of a local
interaction stays fixed while the finite sampling region T can vary. A
displacement need not sum to zero exactly in T. Each translated monomial
differs from its class representative only by a boundary contribution.
The resulting estimate is independent of the spin configuration.
-/

noncomputable section
namespace LEL
open Finset Filter Topology
open scoped Classical

variable {S : Patch}

/-- Pattern seen from x in an unrestricted infinite configuration. -/
def infiniteWindow (S : Patch) (σ : Set Site) (x : Site) : Pattern S :=
  ⟨S.filter (fun a => x+a ∈ σ), mem_powerset.mpr (filter_subset _ _)⟩

/-- Average of the local energy over centers in T, with no wrap-around.
    Sites outside T retain their spins from the same infinite configuration. -/
def infiniteDensity (f : Land S) (T : Patch) (σ : Set Site) : ℝ :=
  (∑ x ∈ T, f (infiniteWindow S σ x)) / (T.card : ℝ)

/-- Boolean support observable at a translated position. -/
def spinMonomial (A : Patch) (σ : Set Site) (x : Site) : ℝ :=
  if (↑(shift A x) : Set Site) ⊆ σ then 1 else 0

def monomialDensity (A T : Patch) (σ : Set Site) : ℝ :=
  (∑ x ∈ T, spinMonomial A σ x) / (T.card : ℝ)

theorem subset_infiniteWindow (A : Pattern S) (σ : Set Site) (x : Site) :
    A.val ⊆ (infiniteWindow S σ x).val ↔ (↑(shift A.val x) : Set Site) ⊆ σ := by
  constructor
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    rw [add_comm]
    exact (mem_filter.mp (h ha)).2
  · intro h a ha
    refine mem_filter.mpr ⟨inside A ha, ?_⟩
    rw [add_comm]
    exact h (mem_image_of_mem _ ha)

theorem infiniteDensity_expand (c : Land S) (T : Patch) (σ : Set Site) :
    infiniteDensity (expand S c) T σ =
      ∑ A : Pattern S, c A * monomialDensity A.val T σ := by
  unfold infiniteDensity
  simp only [expand_apply, subset_infiniteWindow]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro A _
  unfold monomialDensity spinMonomial
  rw [div_eq_mul_inv, ← mul_assoc, mul_sum]
  simp only [mul_ite, mul_one, mul_zero]

private theorem shift_sum_monomial (A T : Patch) (σ : Set Site) (v : Site) :
    (∑ x ∈ T, spinMonomial (shift A v) σ x) = ∑ x ∈ shift T v, spinMonomial A σ x := by
  have hi : ∀ x ∈ T, ∀ y ∈ T, x + v = y + v → x = y :=
    fun _ _ _ _ h => add_right_cancel h
  change _ = ∑ x ∈ T.image (fun y => y + v), spinMonomial A σ x
  rw [sum_image hi]
  apply sum_congr rfl
  intro x _
  rw [spinMonomial, spinMonomial, shift_add, add_comm v]

/-- For a function valued in [0,1], comparing equal-sized sets costs only
    the one-sided boundary. The two discarded sets have the same size. -/
private theorem finite_sum_difference (U V : Patch) (hc : U.card = V.card)
    (F : Site → ℝ) (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    |(∑ x ∈ U, F x) - (∑ x ∈ V, F x)| ≤ ((U \ V).card : ℝ) := by
  have lo (A : Patch) : 0 ≤ ∑ x ∈ A, F x := sum_nonneg (fun x _ => (hf x).1)
  have hi (A : Patch) : (∑ x ∈ A, F x) ≤ (A.card : ℝ) := by
    simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul A F 1 (fun x _ => (hf x).2)
  have decomp (A B : Patch) :
      (∑ x ∈ A, F x) = (∑ x ∈ A \ B, F x) + ∑ x ∈ A ∩ B, F x := by
    have h := sum_sdiff (f := F) (show A ∩ B ⊆ A from inter_subset_left)
    rwa [sdiff_inter_self_left, eq_comm] at h
  rw [decomp U V, decomp V U, inter_comm V U, add_sub_add_right_eq_sub]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (lo _)).trans (hi _),
    (sub_le_self _ (lo _)).trans ((hi _).trans_eq (congrArg Nat.cast (card_sdiff_comm hc.symm)))⟩

/-- Uniform bound for a single translated monomial. -/
theorem monomial_boundary (A T : Patch) (σ : Set Site) (v : Site) :
    |monomialDensity (shift A v) T σ - monomialDensity A T σ| ≤
      ((shift T v \ T).card : ℝ) / (T.card : ℝ) := by
  have hc : (shift T v).card = T.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  rw [monomialDensity, monomialDensity, shift_sum_monomial, ← sub_div,
    abs_div, abs_of_nonneg (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply finite_sum_difference _ _ hc
  intro x
  unfold spinMonomial
  split <;> simp

private theorem anchor_average_zero {c : Land S} (hc : balanced c) (F : Pattern S → ℝ) :
    (∑ A : Pattern S, c A * F (anchor A)) = 0 := by
  have hz (A : Pattern S) : (∑ B : Pattern S, if anchor B = A then c B else 0) = 0 := by
    have e := congrFun (removeTotals_id hc) A
    rw [removeTotals_apply] at e
    exact sub_eq_self.mp e
  calc
    _ = ∑ A : Pattern S, (∑ B : Pattern S, if anchor B = A then c B else 0) * F A := by
      symm
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, if_true]
    _ = 0 := by simp only [hz, zero_mul, sum_const_zero]

/-- Offset from the chosen representative within a support's translation class. -/
def anchorOffset (A : Pattern S) : Site := Classical.choose (anchor_trans A)

theorem anchorOffset_spec (A : Pattern S) : shift (anchor A).val (anchorOffset A) = A.val :=
  Classical.choose_spec (anchor_trans A)

/-- A finite sum of relative boundary sizes with fixed nonnegative weights.
    It depends only on the energy and sampling region. -/
def displacementBoundary (f : Land S) (T : Patch) : ℝ :=
  ∑ A : Pattern S, |(expansion S).symm f A| *
    (((shift T (anchorOffset A) \ T).card : ℝ) / (T.card : ℝ))

/-- A configuration-independent estimate, valid already in finite regions. -/
theorem NullEnergy.infinite_bound {f : Land S} (hf : NullEnergy f)
    (T : Patch) (σ : Set Site) : |infiniteDensity f T σ| ≤ displacementBoundary f T := by
  let c := (expansion S).symm f
  let F := fun A : Pattern S => monomialDensity A.val T σ
  have he : expand S c = f := expand_coeff f
  have hc : balanced c := (null_iff_balanced _).mp (by rwa [he])
  have hrepr : infiniteDensity f T σ = ∑ A : Pattern S, c A * (F A - F (anchor A)) := by
    simp only [mul_sub, sum_sub_distrib, anchor_average_zero hc F, sub_zero]
    exact (congrArg (fun q => infiniteDensity q T σ) he.symm).trans
      (infiniteDensity_expand c T σ)
  rw [hrepr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro A _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hb := monomial_boundary (anchor A).val T σ (anchorOffset A)
  rw [anchorOffset_spec] at hb
  exact hb

section Foelner

variable {ι : Type*} {l : Filter ι} {T : ι → Patch}

theorem displacementBoundary_tendsto (f : Land S)
    (hb : ∀ v : Site, Tendsto (fun i => ((shift (T i) v \ T i).card : ℝ) / (T i).card)
      l (𝓝 0)) :
    Tendsto (fun i => displacementBoundary f (T i)) l (𝓝 0) := by
  let w := fun A : Pattern S => |(expansion S).symm f A|
  let b := fun (A : Pattern S) (i : ι) =>
    w A * (((shift (T i) (anchorOffset A) \ T i).card : ℝ) / (T i).card)
  have ha (A : Pattern S) : Tendsto (b A) l (𝓝 0) := by
    have h := (hb (anchorOffset A)).const_mul (w A)
    rw [mul_zero] at h
    exact h
  have h := tendsto_finset_sum (f := b) (a := fun _ => (0 : ℝ)) univ (fun A _ => ha A)
  rw [sum_const_zero] at h
  exact h

/-- The same threshold works simultaneously for every infinite configuration. -/
theorem NullEnergy.foelner_uniform {f : Land S} (hf : NullEnergy f)
    (hb : ∀ v : Site, Tendsto (fun i => ((shift (T i) v \ T i).card : ℝ) / (T i).card)
      l (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ σ : Set Site, |infiniteDensity f (T i) σ| < ε := by
  exact ((displacementBoundary_tendsto f hb).eventually_lt_const hε).mono
    (fun i hi σ => (hf.infinite_bound (T i) σ).trans_lt hi)

/-- The infinite configuration may change arbitrarily with the sampling region.
    Empty regions may be discarded. The displayed ratios are also defined as
    zero at an empty region by the real division convention. -/
theorem NullEnergy.foelner_density {f : Land S} (hf : NullEnergy f)
    (hb : ∀ v : Site, Tendsto (fun i => ((shift (T i) v \ T i).card : ℝ) / (T i).card)
      l (𝓝 0)) (σ : ι → Set Site) :
    Tendsto (fun i => (∑ x ∈ T i, f (infiniteWindow S (σ i) x)) / ((T i).card : ℝ))
      l (𝓝 0) := by
  apply squeeze_zero_norm _ (displacementBoundary_tendsto f hb)
  intro i
  rw [Real.norm_eq_abs]
  exact hf.infinite_bound (T i) (σ i)

end Foelner
end LEL
