import Stripe.SmearOrbitals
import Stripe.SmearPositive
import Stripe.Charge

/-!
# Finite-width in-plane Gaussian charge profiles between two gates

The plateaux use physical unordered-pair energies with the on-site
subtraction. The gate separation d and the two Cartesian charge radii
are in lattice units. A relative density of parameter h has the form
exp(-|z|²/h)/(πh). Individual density parameters add under convolution.
-/
noncomputable section
namespace Stripe
open MeasureTheory Real Smear

/-- Simultaneous physical chemical-potential intervals for the five fillings.
The same positive coefficients work for all stationary binary laws. -/
def PhysicalPlateaux (V : Site → ℝ) : Prop :=
  ∃ a b k : ℝ, 0 < a ∧ 0 < b ∧ 0 < k ∧ Supports V a b ∧ KSupports V k ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Site → ℝ}, StationaryBinary μ F →
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u : ℝ,
      |u - physicalCenter V (gapSlope V a b m)| < gapDelta a b →
      physicalSite V (refDensity m) (refEnergy V m) - u * refDensity m ≤
        physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F ∧
      (physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F =
        physicalSite V (refDensity m) (refEnergy V m) - u * refDensity m ↔ LawCrystals μ F m)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ u : ℝ,
      |u - physicalCenter V (kSlope V k m)| < 3*k/2 →
      physicalSite V (kDensity m) (kEnergy V m) - u * kDensity m ≤
        physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F ∧
      (physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F =
        physicalSite V (kDensity m) (kEnergy V m) - u * kDensity m ↔ KLawCrystals μ F m))

theorem BothBounds.physical_plateaux {V : Site → ℝ} (h : BothBounds V) :
    PhysicalPlateaux V := by
  obtain ⟨⟨hs,hm,a,b,ha,hb,hc⟩,_,k,hk,hK⟩ := h
  refine ⟨a,b,k,ha,hb,hk,hc,hK,?_⟩
  intro Ω _ μ _ F hf
  constructor
  · intro m h1 h3 u hu
    refine ⟨?_,hf.physical_four_eq hs hm ha hb hc h1 h3 hu⟩
    have hp := hf.physical_four_lower hs ha hb hc h1 h3 u
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hu).le (abs_nonneg _)))
      (le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (lawDefect_nonneg μ F))) hp)
  · intro m _ _ u hu
    refine ⟨?_,hf.physical_three_eq hs hk hK hu⟩
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hu).le (abs_nonneg _)))
      (hf.physical_three_lower hs hk.le hK m u)

variable {d ξ h : ℝ}

theorem smearedGate_five (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    FiveOrders (smearedGate d ξ h) :=
  (smearedGate_both hd h0 h1 hh).five

theorem smearedGate_plateaux (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    PhysicalPlateaux (smearedGate d ξ h) :=
  (smearedGate_both hd h0 h1 hh).physical_plateaux

theorem smearedGate_off_orders (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    FiveOrders (off (smearedGate d ξ h)) ∧ PhysicalPlateaux (off (smearedGate d ξ h)) :=
  let hV := smearedGate_off_both hd h0 h1 hh
  ⟨hV.five,hV.physical_plateaux⟩

/-- Projection by two isotropic Gaussian charge profiles. For identical
orbitals, each individual density parameter is one half of the relative one. -/
theorem smearedGate_two_densities (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (w : Site) :
    smearedGate d ξ (g₁+g₂) w =
      ∫ z : ℝ × ℝ, (∫ y : ℝ × ℝ, relativeDensity g₁ y * relativeDensity g₂ (z-y)) *
        bare d ξ (cartesian w - z) := by
  simp_rw [density_convolution hg₁ hg₂]
  exact smearedGate_projection hd h0 h1 (add_pos hg₁ hg₂) w

theorem smearedGate_flip (d ξ h : ℝ) : smearedGate d (1-ξ) h = smearedGate d ξ h := by
  funext w
  simp only [smearedGate,integrand,weight,offsetWeight_flip]

/-- Bottom and top distances from the sheet, and relative displacement parameter. -/
def smearedSheet (u v h : ℝ) := smearedGate (u+v) (u/(u+v)) h

theorem smearedSheet_both {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : 0 < h) :
    BothBounds (smearedSheet u v h) :=
  smearedGate_both (add_pos hu hv) (div_pos hu (add_pos hu hv))
    ((div_lt_one (add_pos hu hv)).mpr (by linarith)) hh

theorem smearedSheet_exchange {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : ℝ) :
    smearedSheet u v h = smearedSheet v u h := by
  rw [smearedSheet,smearedSheet,add_comm v u,←smearedGate_flip (u+v) (u/(u+v)) h,
    show 1-u/(u+v) = v/(u+v) by field_simp]

end Stripe
