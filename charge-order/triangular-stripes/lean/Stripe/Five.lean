import Stripe.Ising
import Stripe.KLaw
import Stripe.Offset
import Stripe.LocalGrand

/-!
# A single theorem for five commensurate fillings

All five classifications hold for the same interaction. The tori may
be arbitrarily large. For a density-only infinite-volume statement there
can also be interfaces of vanishing density, so uniqueness is asserted
for stationary laws, separately from minimization in open boxes.
-/
noncomputable section
namespace Stripe
open MeasureTheory Real
open scoped Classical

def FiniteOrders (V : Site → ℝ) : Prop :=
  (∀ (L : ℕ) [NeZero L] (h : 2 ∣ L),
    classified V (1/4) h singleMotifs 4 ∧
    classified V (1/2) h stripeMotifs 6 ∧
    classified V (3/4) h tripleMotifs 4) ∧
  (∀ (L : ℕ) [NeZero L] (h : 3 ∣ L),
    kClassified V (1/3) h (kMotifs 1) 3 ∧
    kClassified V (2/3) h (kMotifs 2) 3)

def BoxOrders (V : Site → ℝ) : Prop :=
  (∀ A ∈ singleMotifs, OpenMinimizes V (1/4) (periodicLift (localOcc A))) ∧
  (∀ A ∈ kMotifs 1, OpenMinimizes V (1/3) (kOcc A)) ∧
  (∀ A ∈ stripeMotifs, OpenMinimizes V (1/2) (periodicLift (localOcc A))) ∧
  (∀ A ∈ kMotifs 2, OpenMinimizes V (2/3) (kOcc A)) ∧
  (∀ A ∈ tripleMotifs, OpenMinimizes V (3/4) (periodicLift (localOcc A)))

def StationaryOrders (V : Site → ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Site → ℝ}, StationaryBinary μ F →
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → lawDensity μ F = refDensity m →
      refEnergy V m ≤ lawEnergy μ F V ∧
      (lawEnergy μ F V = refEnergy V m ↔ LawCrystals μ F m)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 → lawDensity μ F = kDensity m →
      kEnergy V m ≤ lawEnergy μ F V ∧
      (lawEnergy μ F V = kEnergy V m ↔ KLawCrystals μ F m))

def FiveOrders (V : Site → ℝ) : Prop :=
  FiniteOrders V ∧ BoxOrders V ∧ StationaryOrders V

theorem BothBounds.five {V : Site → ℝ} (h : BothBounds V) : FiveOrders V := by
  obtain ⟨⟨hs,hm,hc⟩,hK⟩ := h
  obtain ⟨h1,h2,h3⟩ := box_ground_states hs hm hc
  obtain ⟨h4,h5⟩ := kBox_ground_states hK
  refine ⟨⟨fun _ _ hL => gas_ground_states hL hs hm hc,
    fun _ _ hL => kGas_ground_states hL hK⟩,⟨h1,h4,h2,h5,h3⟩,?_⟩
  intro Ω _ μ _ F hf
  exact ⟨fun m h1 h3 hd => ⟨hf.law_lower hs hc h1 h3 hd,
    law_ground_state_iff hf hs hm hc h1 h3 hd⟩,
    fun m _ _ hd => ⟨hf.kLaw_lower hK hd,kLaw_ground_state_iff hf hK hd⟩⟩

theorem gaussian_five {t : ℝ} (ht : 0 < t) : FiveOrders (gauss t) :=
  (gaussian_both ht).five

theorem positive_measure_five {V : Site → ℝ} (μ : Measure ℝ)
    (hpos : ∀ᵐ t ∂μ, 0 < t) (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, w ≠ 0 → Integrable (fun t => gauss t w) μ ∧
        V w = ∫ t, gauss t w ∂μ) :
    FiveOrders V := (measure_both μ hpos hs hne hv).five

theorem inverse_power_five {α : ℝ} (hα : 2 < α) : FiveOrders (powerLaw (α/2)) :=
  (inverse_power_blend hα).both.five

theorem single_gate_five {d : ℝ} (hd : 0 < d) : FiveOrders (singleGate d) :=
  (singleGate_blend hd).both.five

theorem point_dipole_pair_five {d : ℝ} (hd : 0 < d) :
    FiveOrders (fun z => 2 * singleGate d z) :=
  (image_dipole_blend hd).both.five

theorem symmetric_gates_five {d : ℝ} (hd : 0 < d) : FiveOrders (doubleGate d) :=
  (doubleGate_blend hd).both.five

theorem offset_gates_five {d ξ : ℝ} (hd : 0 < d) (h₀ : 0 < ξ) (h₁ : ξ < 1) :
    FiveOrders (offsetGate d ξ) :=
  (offsetGate_blend hd h₀ h₁).both.five

/-- Distances from each gate to the charge sheet, in moiré lattice units. -/
def sheet (bottom top : ℝ) := offsetGate (bottom+top) (bottom/(bottom+top))

theorem sheet_both {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : BothBounds (sheet u v) := by
  have h := add_pos hu hv
  exact (offsetGate_blend h (div_pos hu h) ((div_lt_one h).mpr (by linarith))).both

theorem two_gates_five {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    FiveOrders (sheet u v) := (sheet_both hu hv).five

theorem exchange_gates {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    sheet u v = sheet v u := by
  rw [sheet,sheet,add_comm v u, ← offsetGate_flip (u+v) (u/(u+v))]
  have h : 1-u/(u+v)=v/(u+v) := by field_simp
  rw [h]

end Stripe
