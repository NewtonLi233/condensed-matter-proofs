import Stripe.AtomicLawExamples
import Stripe.TripleResults
import Stripe.SmearPositive

/-!
# Five stationary atomic orders for full Gaussian mixtures

The reference values in AtomicLawOrders count ordered interactions,
including the diagonal. The windows in AtomicLawWindows are expressed
in the physical convention. The on-site mixture assumption is essential
for the five-fold statement. At two thirds the separate two-flavour
classification covers any independently assigned on-site interaction.
-/
noncomputable section
namespace Stripe
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {R : ℕ}
variable {κ : Measure ℝ} {W : ℝ → ℝ} {d ξ h : ℝ}

def AtomicLawFive (V : Site → ℝ) : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Site → ℝ}, IntegerStationary μ F → AtomicLawOrders μ F V) ∧
  AtomicLawWindows V

theorem AtomicFiveGaps.laws (ha : AtomicFiveGaps V) (hV : BothBounds V) : AtomicLawFive V :=
  ⟨fun h => h.five hV ha,ha.windows hV⟩

theorem Widths.integer_law_orders (r : Widths V κ W)
    (h₀ : Integrable W κ ∧ V 0 = ∫ t, W t ∂κ) (hf : IntegerStationary μ F) :
    AtomicLawOrders μ F V :=
  hf.five r.both (r.integer_gaps h₀)

theorem Widths.occupation_law_orders (r : Widths V κ W)
    (h₀ : Integrable W κ ∧ V 0 = ∫ t, W t ∂κ) (hf : OccupationLaw μ F R) :
    AtomicLawOrders μ F V :=
  r.integer_law_orders h₀ hf.integer

theorem Widths.atomic_laws (r : Widths V κ W)
    (h₀ : Integrable W κ ∧ V 0 = ∫ t, W t ∂κ) : AtomicLawFive V :=
  (r.integer_gaps h₀).laws r.both

theorem gaussian_atomic_laws {t : ℝ} (ht : 0 < t) : AtomicLawFive (gauss t) :=
  (gaussian_integer_gaps ht).laws (gaussian_both ht)

theorem measure_atomic_laws (κ : Measure ℝ) (hpos : ∀ᵐ t ∂κ, 0 < t)
    (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) κ ∧ V w = ∫ t, gauss t w ∂κ) :
    AtomicLawFive V :=
  (measure_integer_gaps κ hpos hs hne hv).laws
    (measure_both κ hpos hs hne (fun w _ => hv w))

theorem projected_atomic_laws (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) :
    AtomicLawFive (smearedGate d ξ h) :=
  (projected_integer_gaps hd h0 h1 hh).laws (smearedGate_both hd h0 h1 hh)

theorem projected_two_flavor_laws (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hv : ∀ w : Site, w ≠ 0 → V w = smearedGate d ξ h w)
    (hf : OccupationLaw μ F 2) (hρ : lawDensity μ F = 2/3) :
    twoFlavorEnergy V 2 ≤ lawEnergy μ F V ∧
    (lawEnergy μ F V = twoFlavorEnergy V 2 ↔ TwoFlavorLawCrystals μ F V) ∧
    (twoFlavorPatterns V (dvd_refl 3)).card =
      (if V 0 = Smear.threshold d ξ h then 6 else 3) ∧
    (Smear.threshold d ξ h < V 0 → twoFlavorPatterns V (dvd_refl 3) = kCandidates (dvd_refl 3) 2) ∧
    (V 0 < Smear.threshold d ξ h → twoFlavorPatterns V (dvd_refl 3) = doubleCandidates (dvd_refl 3)) ∧
    (V 0 = Smear.threshold d ξ h → twoFlavorPatterns V (dvd_refl 3) =
      kCandidates (dvd_refl 3) 2 ∪ doubleCandidates (dvd_refl 3)) := by
  have hV := (smearedGate_onsite_both hd h0 h1 hh hv).2
  have he := Smear.threshold_shift hd h0 h1 hh hv
  have hs := hf.two_thirds hV (by simpa only [kDensity,Nat.cast_ofNat] using hρ)
  refine ⟨hs.1,hs.2,?_,?_,?_,?_⟩
  · simp only [twoFlavorPatterns_card,he,sub_eq_zero]
  · exact fun hu => twoFlavorPatterns_high _ (by linarith only [he,hu])
  · exact fun hu => twoFlavorPatterns_low _ (by linarith only [he,hu])
  · exact fun hu => twoFlavorPatterns_critical _ (by linarith only [he,hu])

end Stripe
