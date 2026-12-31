import LEL.Lower
import Mathlib.Data.Finset.SymmDiff

/-!
# The structural covariance criterion

At infinite temperature every spin configuration on a finite torus has
the same positive probability. The kernel of the covariance of structure
counts consists of linear combinations constant over all configurations.
The mean condition sets this constant to zero. This gives Eq. (11) of
Ronceray and Le Floch directly for a separating torus.

The label map p is arbitrary. It may retain the whole spin pattern,
identify rotations only, also identify reflections, or coarsen further.
-/

noncomputable section
namespace LEL
open Finset

namespace Samples

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

/-- Mean count under the uniform law on the sample space. -/
def mean (N : Ω → ι → ℝ) (i : ι) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, N ω i

def centered (N : Ω → ι → ℝ) (ω : Ω) (i : ι) : ℝ := N ω i - mean N i

/-- Mean count divided by volume. -/
def density (N : Ω → ι → ℝ) (V : ℝ) (i : ι) : ℝ := V⁻¹ * mean N i

/-- Covariance of counts divided by volume, using the population normalization. -/
def cov (N : Ω → ι → ℝ) (V : ℝ) (i j : ι) : ℝ :=
  (V * (Fintype.card Ω : ℝ))⁻¹ * ∑ ω, centered N ω i * centered N ω j

private theorem exchange (N : Ω → ι → ℝ) (w : Ω → ℝ) (f : ι → ℝ) :
    (∑ i, (∑ ω, w ω * N ω i) * f i) = ∑ ω, w ω * ∑ i, N ω i * f i := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)

theorem mean_dot (N : Ω → ι → ℝ) (f : ι → ℝ) :
    (∑ i, mean N i * f i) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ∑ i, N ω i * f i := by
  simp only [mean, mul_assoc, ← mul_sum]
  congr 1
  simpa only [one_mul] using exchange N (fun _ => 1) f

theorem density_dot (N : Ω → ι → ℝ) (V : ℝ) (f : ι → ℝ) :
    (∑ i, density N V i * f i) = V⁻¹ * ∑ i, mean N i * f i := by
  simp only [density, mul_assoc, ← mul_sum]

theorem cov_dot (N : Ω → ι → ℝ) (V : ℝ) (i : ι) (f : ι → ℝ) :
    (∑ j, cov N V i j * f j) =
      (V * (Fintype.card Ω : ℝ))⁻¹ *
        ∑ ω, centered N ω i * ∑ j, centered N ω j * f j := by
  simp only [cov, mul_assoc, ← mul_sum]
  exact congrArg ((V * (Fintype.card Ω : ℝ))⁻¹ * ·)
    (exchange (centered N) (fun ω => centered N ω i) f)

private theorem gram_zero (D : Ω → ι → ℝ) (f : ι → ℝ)
    (h : ∀ i, (∑ ω, D ω i * ∑ j, D ω j * f j) = 0) :
    ∀ ω, (∑ i, D ω i * f i) = 0 := by
  let F := fun ω => ∑ i, D ω i * f i
  have hz (i : ι) : (∑ ω, F ω * D ω i) = 0 := by
    rw [← h i]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hs : (∑ ω, (F ω)^2) = 0 := by
    simp only [pow_two]
    rw [show (∑ ω, F ω * F ω) = (∑ i, (∑ ω, F ω * D ω i) * f i)
      from (exchange D F f).symm]
    exact sum_eq_zero (fun i _ => by rw [hz i, zero_mul])
  intro ω
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (F x))).mp hs ω (mem_univ _))

/-- A zero covariance action is equivalent to a deterministic total. -/
theorem cov_kernel_iff [Nonempty Ω] (N : Ω → ι → ℝ) (V : ℝ) (hV : V ≠ 0) (f : ι → ℝ) :
    (∀ i, (∑ j, cov N V i j * f j) = 0) ↔
      ∀ ω, (∑ i, N ω i * f i) = ∑ i, mean N i * f i := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn := inv_ne_zero (mul_ne_zero hV hcard)
  have hc (ω : Ω) :
      (∑ i, centered N ω i * f i) = 0 ↔
        (∑ i, N ω i * f i) = ∑ i, mean N i * f i := by
    simp only [centered, sub_mul, sum_sub_distrib, sub_eq_zero]
  constructor
  · intro h ω
    apply (hc ω).mp
    apply gram_zero (centered N) f _ ω
    intro i
    have e := h i
    rw [cov_dot] at e
    exact (mul_eq_zero.mp e).resolve_left hn
  · intro h i
    rw [cov_dot]
    have hz := fun ω => (hc ω).mpr (h ω)
    simp only [hz, mul_zero, sum_const_zero]

/-- The mean constraint distinguishes zero total from an arbitrary constant. -/
theorem zero_iff [Nonempty Ω] (N : Ω → ι → ℝ) (V : ℝ) (hV : V ≠ 0) (f : ι → ℝ) :
    (∀ ω, (∑ i, N ω i * f i) = 0) ↔
      (∀ i, (∑ j, cov N V i j * f j) = 0) ∧ (∑ i, density N V i * f i) = 0 := by
  rw [cov_kernel_iff N V hV f, density_dot]
  constructor
  · intro h
    have hz : (∑ i, mean N i * f i) = 0 := by
      rw [mean_dot]
      simp only [h, sum_const_zero, mul_zero]
    exact ⟨fun ω => (h ω).trans hz.symm, by rw [hz, mul_zero]⟩
  · rintro ⟨h, hμ⟩ ω
    exact (h ω).trans ((mul_eq_zero.mp hμ).resolve_left (inv_ne_zero hV))

end Samples

variable {S : Patch} {ι : Type} [DecidableEq ι]

/-- N_i on one configuration, grouped by the chosen local structure labels. -/
def structureCount (n : ℕ) (p : Pattern S → ι) (σ : Finset (Torus n)) (i : ι) : ℝ :=
  ∑ x : Torus n, if p (window S n σ x) = i then 1 else 0

/-- Uniform mean fraction of sites carrying label i. -/
def structureMean (n : ℕ) (p : Pattern S → ι) (i : ι) : ℝ :=
  Samples.density (structureCount n p) (Fintype.card (Torus n) : ℝ) i

/-- Structural covariance from Eq. (10). The volume is the number of lattice sites. -/
def structureCov (n : ℕ) (p : Pattern S → ι) (i j : ι) : ℝ :=
  Samples.cov (structureCount n p) (Fintype.card (Torus n) : ℝ) i j

theorem total_structures [Fintype ι] (n : ℕ) (p : Pattern S → ι) (f : ι → ℝ)
    (σ : Finset (Torus n)) :
    total (S := S) (f ∘ p) n σ = ∑ i, structureCount n p σ i * f i := by
  simp only [structureCount, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, total, Function.comp_apply]

/-- Eq. (11) for any finite labelling, including orbits of either point group. -/
theorem null_iff_covariance [Fintype ι] {n : ℕ} (hs : Separates S n)
    (p : Pattern S → ι) (f : ι → ℝ) :
    NullEnergy (S := S) (f ∘ p) ↔
      (∀ i, (∑ j, structureCov n p i j * f j) = 0) ∧
        (∑ i, structureMean n p i * f i) = 0 := by
  rw [single_torus_test _ hs]
  simp only [total_structures]
  exact Samples.zero_iff (structureCount n p) _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) f

/-- The same criterion for the full, unmerged spin pattern basis. -/
theorem null_iff_pattern_covariance {n : ℕ} (hs : Separates S n) (f : Land S) :
    NullEnergy f ↔
      (∀ A : Pattern S, (∑ B : Pattern S, structureCov n id A B * f B) = 0) ∧
        (∑ A : Pattern S, structureMean n id A * f A) = 0 :=
  null_iff_covariance hs id f

/-- Any labelling constant on orbits produces invariant energies automatically. -/
theorem mem_delta_iff_covariance [Fintype ι] {G : Finset Sym} {n : ℕ} (hs : Separates S n)
    (p : Pattern S → ι)
    (hp : ∀ g ∈ G, ∀ A B : Pattern S, A.val.image g = B.val → p A = p B)
    (f : ι → ℝ) :
    f ∘ p ∈ delta S G ↔
      (∀ i, (∑ j, structureCov n p i j * f j) = 0) ∧
        (∑ i, structureMean n p i * f i) = 0 := by
  rw [← null_iff_covariance hs p f]
  exact ⟨fun h => h.2, fun h => ⟨fun g hg A B e => congrArg f (hp g hg A B e), h⟩⟩

/-! The mean composition of an orbit is its degeneracy divided by 2^|S|. -/

open scoped symmDiff

private theorem flip_window {n : ℕ} (hs : Separates S n)
    (A : Patch) (ha : A ⊆ S) (σ : Finset (Torus n)) (x : Torus n) :
    (window S n (σ ∆ place n A x) x).val = (window S n σ x).val ∆ A := by
  ext a
  by_cases h : a ∈ S
  · have hmem : x + proj n a ∈ place n A x ↔ a ∈ A := by
      refine ⟨fun hp => ?_, fun hp => mem_image_of_mem _ hp⟩
      obtain ⟨b, hb, he⟩ := mem_image.mp hp
      have hu := add_left_cancel he
      have hd := hs b (ha hb) a h a h a h (by rw [map_sub, map_sub, hu])
      rw [sub_self, sub_eq_zero] at hd
      exact hd ▸ hb
    simp only [window, mem_filter, mem_symmDiff, hmem, h, true_and]
  · have hn : a ∉ A := fun h' => h (ha h')
    simp only [window, mem_filter, mem_symmDiff, h, hn, false_and, or_self]

/-- Flipping the sites on which two patterns differ is a bijection of the torus ensemble. -/
theorem window_equiprobable {n : ℕ} (hs : Separates S n)
    (A B : Pattern S) (x : Torus n) :
    (∑ σ : Finset (Torus n), if window S n σ x = A then (1 : ℝ) else 0) =
      ∑ σ : Finset (Torus n), if window S n σ x = B then (1 : ℝ) else 0 := by
  let D := A.val ∆ B.val
  have hd : D ⊆ S := by
    intro a ha
    exact (mem_symmDiff.mp ha).elim (fun h => inside A h.1) (fun h => inside B h.1)
  let e := (symmDiff_left_involutive (place n D x)).toPerm _
  apply Fintype.sum_equiv e
  intro σ
  have he : window S n (e σ) x = B ↔ window S n σ x = A := by
    change window S n (σ ∆ place n D x) x = B ↔ _
    rw [Subtype.ext_iff, Subtype.ext_iff, flip_window hs D hd]
    have hab : A.val ∆ D = B.val := symmDiff_symmDiff_cancel_left _ _
    exact ⟨fun h => symmDiff_left_injective D (h.trans hab.symm), fun h => by rw [h, hab]⟩
  simp only [he]

theorem structureMean_sum [Fintype ι] (n : ℕ) (p : Pattern S → ι) :
    (∑ i, structureMean n p i) = 1 := by
  have hraw (σ : Finset (Torus n)) :
      (∑ i, structureCount n p σ i * (1 : ℝ)) = (Fintype.card (Torus n) : ℝ) := by
    rw [← total_structures n p (fun _ => 1) σ]
    simp [total]
  have hv : (Fintype.card (Torus n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (Fintype.card (Finset (Torus n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = ∑ i, structureMean n p i * (1 : ℝ) := by simp only [mul_one]
    _ = _ := by
      unfold structureMean
      rw [Samples.density_dot _ _ (fun _ => 1), Samples.mean_dot]
      simp only [hraw, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc (Fintype.card (Finset (Torus n)) : ℝ)⁻¹,
        inv_mul_cancel₀ hc, one_mul, inv_mul_cancel₀ hv]

theorem structureMean_pattern {n : ℕ} (hs : Separates S n) (A : Pattern S) :
    structureMean n id A = ((2 : ℝ)^S.card)⁻¹ := by
  have he (B : Pattern S) : structureMean n id B = structureMean n id A := by
    unfold structureMean Samples.density Samples.mean structureCount
    congr 1
    congr 1
    exact (sum_comm.trans ((sum_congr rfl
      (fun x _ => window_equiprobable hs B A x)).trans sum_comm))
  have h := structureMean_sum n (id : Pattern S → Pattern S)
  rw [sum_congr rfl (fun B _ => he B), sum_const, card_univ, nsmul_eq_mul, pattern_count,
    Nat.cast_pow, Nat.cast_ofNat] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The exact infinite-temperature concentration, including the case of unused labels. -/
theorem structureMean_eq_fiber {n : ℕ} (hs : Separates S n)
    (p : Pattern S → ι) (i : ι) :
    structureMean n p i =
      (((univ : Finset (Pattern S)).filter (fun A => p A = i)).card : ℝ) / 2^S.card := by
  let g : Pattern S → ℝ := fun A => if p A = i then 1 else 0
  have hraw (σ : Finset (Torus n)) :
      structureCount n p σ i = ∑ A, structureCount n id σ A * g A :=
    total_structures n id g σ
  have he : structureMean n p i = ∑ A, structureMean n id A * g A := by
    unfold structureMean
    rw [Samples.density_dot, Samples.mean_dot]
    simp only [Samples.density, Samples.mean, hraw]
  rw [he]
  simp only [structureMean_pattern hs, ← mul_sum, g]
  rw [sum_boole, div_eq_mul_inv, mul_comm]

/-! Passing to orbit coordinates and removing the single constant mode. -/

open Module

section LabelSpace

variable [Fintype ι]

/-- The structure-count covariance acting on an energy vector. -/
def covarianceMap (n : ℕ) (p : Pattern S → ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := ∑ j, structureCov n p i j * f j
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The average energy density as a functional on the label coordinates. -/
def meanMap (n : ℕ) (p : Pattern S → ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, structureMean n p i * f i
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The intersection of the covariance kernel with the zero-mean hyperplane. -/
def labelGauge (n : ℕ) (p : Pattern S → ι) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (covarianceMap n p) ⊓ LinearMap.ker (meanMap n p)

theorem mem_labelGauge_iff {n : ℕ} (hs : Separates S n)
    (p : Pattern S → ι) (f : ι → ℝ) :
    f ∈ labelGauge n p ↔ NullEnergy (S := S) (f ∘ p) := by
  rw [null_iff_covariance hs, labelGauge, Submodule.mem_inf,
    LinearMap.mem_ker, LinearMap.mem_ker]
  exact and_congr funext_iff Iff.rfl

theorem constant_mem_covariance_kernel (n : ℕ) (p : Pattern S → ι) :
    (fun _ : ι => (1 : ℝ)) ∈ LinearMap.ker (covarianceMap n p) := by
  have hraw (σ : Finset (Torus n)) :
      (∑ i, structureCount n p σ i * (1 : ℝ)) = (Fintype.card (Torus n) : ℝ) := by
    rw [← total_structures n p (fun _ => 1) σ]
    simp [total]
  rw [LinearMap.mem_ker]
  apply funext
  apply (Samples.cov_kernel_iff (structureCount n p) (Fintype.card (Torus n) : ℝ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (fun _ => 1)).mpr
  intro ω
  have hc : (Fintype.card (Finset (Torus n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Samples.mean_dot]
  simp only [hraw, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Exactly one extra dimension occurs before imposing zero mean. -/
theorem covariance_nullity (n : ℕ) (p : Pattern S → ι) :
    finrank ℝ (LinearMap.ker (covarianceMap n p)) = finrank ℝ (labelGauge n p) + 1 := by
  let K := LinearMap.ker (covarianceMap n p)
  let m := (meanMap n p).domRestrict K
  let u : ↥K := ⟨fun _ => 1, constant_mem_covariance_kernel n p⟩
  have hu : m u = 1 := by
    change (∑ i, structureMean n p i * 1) = 1
    simp only [mul_one, structureMean_sum]
  have hsurj : Function.Surjective m := by
    intro t
    exact ⟨t • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩
  have hk : finrank ℝ (LinearMap.ker m) = finrank ℝ (labelGauge n p) := by
    have h := (Submodule.equivSubtypeMap K (LinearMap.ker m)).finrank_eq
    dsimp only [m] at h
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at h
    exact h
  have h := m.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, hk, Nat.add_comm] at h
  exact h.symm

end LabelSpace

/-- A labelling has one used label for each local orbit. -/
structure OrbitLabelling (G : Finset Sym) (p : Pattern S → ι) : Prop where
  onto : Function.Surjective p
  fibers : ∀ A B, p A = p B ↔ ∃ g ∈ G, A.val.image g = B.val

variable {G : Finset Sym}

section OrbitSpace

variable [Fintype ι] {p : Pattern S → ι} {n : ℕ}

/-- Pull a label energy back to the full pattern space. -/
def OrbitLabelling.pull (h : OrbitLabelling G p) (hs : Separates S n) :
    labelGauge n p →ₗ[ℝ] delta S G where
  toFun f := ⟨f.val ∘ p, fun g hg A B e => congrArg f.val ((h.fibers A B).mpr ⟨g,hg,e⟩),
    (mem_labelGauge_iff hs p f.val).mp f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OrbitLabelling.pull_bijective (h : OrbitLabelling G p) (hs : Separates S n) :
    Function.Bijective (h.pull hs) := by
  constructor
  · intro a b he
    apply Subtype.ext
    funext i
    obtain ⟨A, rfl⟩ := h.onto i
    exact congrFun (congrArg Subtype.val he) A
  · intro f
    let rep := Function.surjInv h.onto
    let k := f.val ∘ rep
    have he : k ∘ p = f.val := by
      funext A
      have hp : p (rep (p A)) = p A := Function.rightInverse_surjInv h.onto _
      obtain ⟨g,hg,eg⟩ := (h.fibers _ _).mp hp
      exact f.property.1 g hg _ _ eg
    have hk : k ∈ labelGauge n p := by
      rw [mem_labelGauge_iff hs, he]
      exact f.property.2
    exact ⟨⟨k,hk⟩, Subtype.ext he⟩

/-- The two coordinate descriptions give isomorphic displacement spaces. -/
def OrbitLabelling.equivDelta (h : OrbitLabelling G p) (hs : Separates S n) :
    labelGauge n p ≃ₗ[ℝ] delta S G :=
  LinearEquiv.ofBijective (h.pull hs) (h.pull_bijective hs)

theorem OrbitLabelling.nullity (h : OrbitLabelling G p) (hs : Separates S n) :
    finrank ℝ (LinearMap.ker (covarianceMap n p)) = dimD S G + 1 := by
  rw [covariance_nullity, (h.equivDelta hs).finrank_eq]

end OrbitSpace

/-- The finite set of actual local structure labels. Each label is a whole orbit. -/
def structureLabels (S : Patch) (G : Finset Sym) : Finset (Finset Patch) :=
  (univ : Finset (Pattern S)).image (fun A => orbitOf G A.val)

def structureLabel (S : Patch) (G : Finset Sym) (A : Pattern S) : ↥(structureLabels S G) :=
  ⟨orbitOf G A.val, mem_image_of_mem _ (mem_univ A)⟩

theorem structureLabels_nonempty (S : Patch) (G : Finset Sym) :
    (structureLabels S G).Nonempty := by
  let i := structureLabel S G ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  exact ⟨i.val, i.property⟩

theorem structureLabel_orbits (h : PointGroup S G) :
    OrbitLabelling G (structureLabel S G) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨A, _, he⟩ := mem_image.mp hi
    exact ⟨A, Subtype.ext he⟩
  · intro A B
    change structureLabel S G A = structureLabel S G B ↔ _
    constructor
    · intro he
      have e : orbitOf G A.val = orbitOf G B.val := congrArg Subtype.val he
      have hb : B.val ∈ orbitOf G A.val := e.symm ▸ h.self_mem B.val
      exact mem_image.mp hb
    · rintro ⟨g,hg,he⟩
      apply Subtype.ext
      change orbitOf G A.val = orbitOf G B.val
      rw [← he]
      exact (h.orbit_eq ⟨g,hg⟩ A.val).symm

/-- In an actual orbit, the number of rotational or reflected variants
    is exactly the numerator in the uniform concentration formula. -/
theorem structureMean_orbit {n : ℕ} (h : PointGroup S G) (hs : Separates S n)
    (i : ↥(structureLabels S G)) :
    structureMean n (structureLabel S G) i = (i.val.card : ℝ) / 2^S.card := by
  obtain ⟨A, rfl⟩ := (structureLabel_orbits h).onto i
  let F := (univ : Finset (Pattern S)).filter
    (fun B => structureLabel S G B = structureLabel S G A)
  have he : F.image Subtype.val = orbitOf G A.val := by
    ext B
    constructor
    · intro hb
      obtain ⟨C, hc, rfl⟩ := mem_image.mp hb
      have e : orbitOf G C.val = orbitOf G A.val := congrArg Subtype.val (mem_filter.mp hc).2
      rw [← e]
      exact h.self_mem C.val
    · intro hb
      obtain ⟨g, hg, he⟩ := mem_image.mp hb
      let C := h.stable.transform ⟨g,hg⟩ A
      have eq : structureLabel S G A = structureLabel S G C :=
        ((structureLabel_orbits h).fibers A C).mpr ⟨g,hg,rfl⟩
      exact mem_image.mpr ⟨C, mem_filter.mpr ⟨mem_univ _,eq.symm⟩, he⟩
  have hc : F.card = (orbitOf G A.val).card :=
    (card_image_of_injective F Subtype.val_injective).symm.trans (congrArg card he)
  rw [structureMean_eq_fiber hs]
  change (F.card : ℝ) / 2^S.card = ((orbitOf G A.val).card : ℝ) / 2^S.card
  rw [hc]

/-- Eq. (11) in the actual orbit coordinates, with dimension unchanged. -/
theorem orbit_labelGauge_dim {n : ℕ} (h : PointGroup S G) (hs : Separates S n) :
    finrank ℝ (labelGauge n (structureLabel S G)) = dimD S G :=
  ((structureLabel_orbits h).equivDelta hs).finrank_eq

/-- The covariance on local structures has exactly one additional zero mode. -/
theorem orbit_covariance_nullity {n : ℕ} (h : PointGroup S G) (hs : Separates S n) :
    finrank ℝ (LinearMap.ker (covarianceMap n (structureLabel S G))) = dimD S G + 1 :=
  (structureLabel_orbits h).nullity hs

end LEL
