import Stripe.AtomicLawWindows
import Stripe.HubbardPhase

/-!
# Recovering a three-site charge pattern on the infinite lattice

Stationary triangle equality gives a single probability-one event
on which every triangle count is exact. The field descends to a
three-by-three torus and its expected energy is the exact law energy.
This works at the crossing of the two on-site branches as well.
-/
noncomputable section
namespace Stripe
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ}

def TwoFlavorLawCrystals (μ : Measure Ω) (F : Ω → Site → ℝ) (V : Site → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ f ∈ twoFlavorPatterns V (dvd_refl 3), F ω = periodicLift f

theorem restrict_periodic (n : ℕ) (f : Cell (n+1) → ℝ) :
    restrictBox n (periodicLift f) = f := by
  funext q
  simp [restrictBox,periodicLift,red_boxPoint]

theorem exact_three_periodic {η : Site → ℝ} (h : triExact η (1,0) (0,1) m) :
    η = periodicLift (restrictBox 2 η) ∧ kLoss (restrictBox 2 η) m = 0 := by
  have he : η = periodicLift (restrictBox 2 η) := by
    funext x
    apply kColor_constant h
    exact congrArg (fun p : Cell 3 => p.1-p.2) (red_boxPoint 2 (red 3 x)).symm
  refine ⟨he,?_⟩
  rw [kLoss_zero,kTri_iff_lattice,←he]
  exact h

namespace IntegerStationary
variable (h : IntegerStationary μ F)
include h

omit [IsProbabilityMeasure μ] in
theorem expected_exact (n : ℕ) (hp : ∀ᵐ ω ∂μ, F ω = periodicLift (restrictBox n (F ω)))
    (v : Site) : expected μ F n (red (n+1) v) = lawPair μ F v := by
  have he (x : Cell (n+1)) :
      lawPair μ F (boxPoint n (x+red (n+1) v)-boxPoint n x) = lawPair μ F v := by
    rw [←h.pair]
    have heq : (∫ ω, F ω (boxPoint n x)*F ω (boxPoint n (x+red (n+1) v)) ∂μ) =
        ∫ ω, F ω (boxPoint n x)*F ω (boxPoint n x+v) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with ω hw
      have hcast := congrFun hw (boxPoint n x+v)
      simp only [periodicLift,restrictBox,Function.comp_apply,red_add_box,red_boxPoint] at hcast
      rw [hcast]
    rw [heq,h.pair,add_sub_cancel_left]
  rw [h.expected_repr]
  simp only [he,Finset.sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (volume_pos _).ne'

omit [IsProbabilityMeasure μ] in
theorem periodic_energy (hs : Summable V) (n : ℕ)
    (hp : ∀ᵐ ω ∂μ, F ω = periodicLift (restrictBox n (F ω))) :
    (∫ ω, sample F V n ω ∂μ) = lawEnergy μ F V := by
  rw [h.sample_mean hs]
  simp only [h.expected_exact n hp,lawEnergy]

theorem triangle_periodic (hl : kLawLoss μ F m = 0) :
    ∀ᵐ ω ∂μ, F ω = periodicLift (restrictBox 2 (F ω)) ∧ kLoss (restrictBox 2 (F ω)) m = 0 := by
  have hall : ∀ᵐ ω ∂μ, ∀ p, triLoss (F ω) (1,0) (0,1) m p = 0 := by
    rw [ae_all_iff]
    intro p
    have he := ((h.triangle_mean m).mean p).trans hl
    exact (integral_eq_zero_iff_of_nonneg (fun _ => triLoss_nonneg _ _ _ _ _)
      ((h.triangle_mean m).integrable p)).mp he
  filter_upwards [hall] with ω hw
  exact exact_three_periodic (fun x => (triLoss_zero _ _ _ _ _).mp (hw x))

theorem of_two_flavor (hV : KAdmissible V) (hC : TwoFlavorLawCrystals μ F V) :
    lawDensity μ F = kDensity 2 ∧ lawEnergy μ F V = twoFlavorEnergy V 2 := by
  have hp : ∀ᵐ ω ∂μ, F ω = periodicLift (restrictBox 2 (F ω)) ∧
      restrictBox 2 (F ω) ∈ twoFlavorPatterns V (dvd_refl 3) := by
    filter_upwards [hC] with ω hw
    obtain ⟨f,hf,he⟩ := hw
    rw [he,restrict_periodic]
    exact ⟨rfl,hf⟩
  constructor
  · rw [← h.density_mean 2,←unit_integral μ (kDensity 2)]
    exact integral_congr_ae (hp.mono fun _ hw => (twoFlavor_attains _ hV hw.2).2.1)
  · rw [← h.periodic_energy hV.1 2 (hp.mono fun _ hw => hw.1),
      ←unit_integral μ (twoFlavorEnergy V 2)]
    refine integral_congr_ae (hp.mono fun ω hw => ?_)
    have he := (twoFlavor_attains _ hV hw.2).2.2
    exact (div_eq_iff (boxVolume_pos 2).ne').mpr (he.trans (mul_comm _ _))

end IntegerStationary
end Stripe
