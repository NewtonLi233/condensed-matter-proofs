import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Binary local energy landscapes on a Bravais lattice

A spin pattern is the subset of sites with spin up.  All down is included.
We use the *total* Hamiltonian on every positive square period in axial
coordinates.  In particular even a nonzero constant is not a displacement.
-/

noncomputable section
namespace LEL
open Finset Module

abbrev Site := ℤ × ℤ
abbrev Patch := Finset Site
abbrev Sym := Site ≃+ Site
abbrev Pattern (S : Patch) := ↥(S.powerset)
abbrev Land (S : Patch) := Pattern S → ℝ
abbrev Torus (n : ℕ) := ZMod (n+1) × ZMod (n+1)

theorem inside {S : Patch} (A : Pattern S) : A.val ⊆ S :=
  mem_powerset.mp A.property

theorem pattern_count (S : Patch) : Fintype.card (Pattern S) = 2 ^ S.card := by
  rw [Fintype.card_coe, card_powerset]

def proj (n : ℕ) : Site →+ Torus n where
  toFun a := (a.1, a.2)
  map_zero' := by simp
  map_add' a b := by simp

def window (S : Patch) (n : ℕ) (σ : Finset (Torus n)) (x : Torus n) : Pattern S :=
  ⟨S.filter (fun a => x + proj n a ∈ σ), mem_powerset.mpr (filter_subset _ _)⟩

def total {S : Patch} (f : Land S) (n : ℕ) (σ : Finset (Torus n)) : ℝ :=
  ∑ x : Torus n, f (window S n σ x)

def Stable (S : Patch) (G : Finset Sym) : Prop :=
  ∀ g ∈ G, ∀ x : Site, g x ∈ S ↔ x ∈ S

structure PointGroup (S : Patch) (G : Finset Sym) : Prop where
  one : AddEquiv.refl Site ∈ G
  mul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G
  stable : Stable S G

def Invariant {S : Patch} (G : Finset Sym) (f : Land S) : Prop :=
  ∀ g ∈ G, ∀ A B : Pattern S, A.val.image g = B.val → f A = f B

def NullEnergy {S : Patch} (f : Land S) : Prop :=
  ∀ (n : ℕ) (σ : Finset (Torus n)), total f n σ = 0

/-- The physical displacement space. Its definition does not use a basis or counting formula. -/
def delta (S : Patch) (G : Finset Sym) : Submodule ℝ (Land S) where
  carrier := {f | Invariant G f ∧ NullEnergy f}
  zero_mem' := by
    constructor
    · exact fun _ _ _ _ _ => rfl
    · intro n σ
      simp [total]
  add_mem' := by
    rintro f k ⟨hf, h⟩ ⟨hk, h'⟩
    constructor
    · intro g hg A B e
      simp only [Pi.add_apply, hf g hg A B e, hk g hg A B e]
    · intro n σ
      unfold total
      simp only [Pi.add_apply, sum_add_distrib]
      exact (congrArg₂ (· + ·) (h n σ) (h' n σ)).trans (zero_add _)
  smul_mem' := by
    rintro t f ⟨hf, h⟩
    constructor
    · intro g hg A B e
      simp only [Pi.smul_apply, hf g hg A B e]
    · intro n σ
      unfold total
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact (congrArg (t * ·) (h n σ)).trans (mul_zero _)

abbrev dimD (S : Patch) (G : Finset Sym) : ℕ := finrank ℝ (delta S G)

theorem dimD_le (S : Patch) (G : Finset Sym) : dimD S G ≤ 2 ^ S.card := by
  have h := (delta S G).finrank_le
  rw [show finrank ℝ (Land S) = 2 ^ S.card by exact (finrank_pi ℝ (ι := Pattern S)).trans (pattern_count S)] at h
  exact h

/-! The Boolean monomials form a basis. This proof uses triangularity, not a numerical rank. -/

theorem subset_sums_injective {ι α : Type} [Fintype ι] [DecidableEq α]
    (u : ι → Finset α) (hu : Function.Injective u) {a b : ι → ℝ}
    (h : ∀ A, (∑ B, if u B ⊆ u A then a B else 0) =
              (∑ B, if u B ⊆ u A then b B else 0)) : a = b := by
  funext A
  suffices aux : ∀ k : ℕ, ∀ X, (u X).card = k → a X = b X from aux _ A rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X hx
    have hz := sub_eq_zero.mpr (h X)
    rw [← sum_sub_distrib, sum_eq_single X] at hz
    · simpa only [if_pos (Subset.refl _), sub_eq_zero] using hz
    · intro Y _ hne
      by_cases e : u Y ⊆ u X
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e, fun he => hne (hu he)⟩)
        rw [hx] at hlt
        rw [ih _ hlt Y rfl, sub_self]
      · simp [e]
    · simp

/-- `expand c X` is the sum of the coefficients whose supports are subsets of X. -/
def expand (S : Patch) : Land S →ₗ[ℝ] Land S where
  toFun c X := ∑ A : Pattern S, if A.val ⊆ X.val then c A else 0
  map_add' a b := by
    funext X
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    split <;> simp
  map_smul' t a := by
    funext X
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro A _
    split <;> simp

theorem expand_apply (S : Patch) (c : Land S) (X : Pattern S) :
    expand S c X = ∑ A : Pattern S, if A.val ⊆ X.val then c A else 0 := rfl

theorem expand_injective (S : Patch) : Function.Injective (expand S) := by
  intro a b e
  exact subset_sums_injective (fun X : Pattern S => X.val) Subtype.val_injective
    (fun X => congrFun e X)

def expansion (S : Patch) : Land S ≃ₗ[ℝ] Land S :=
  LinearEquiv.ofBijective (expand S)
    ⟨expand_injective S, LinearMap.surjective_of_injective (expand_injective S)⟩

theorem expand_coeff {S : Patch} (f : Land S) :
    expand S ((expansion S).symm f) = f := (expansion S).apply_symm_apply f

end LEL
