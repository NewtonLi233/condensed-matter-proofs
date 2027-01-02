import Stripe.NeutralLawBound

/-!
# Neutral stationary minimizers for every inverse power

No infinite competitor energy is assigned an arbitrary finite value.
The cutoff conclusions hold even when the excess diverges to +∞.
The reference laws always have a finite neutral energy.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter Topology Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {s : ℝ} {m : ℕ}

theorem HeatLower.weaken {E : ℝ → ℝ} {c d : ℝ}
    (h : HeatLower E c) (hd : d ≤ c) : HeatLower E d := by
  refine ⟨fun ε hε => (h.eventually ε hε).mono (fun _ h' => (sub_le_sub_right hd ε).trans h'),
    fun e he => hd.trans (h.finite e he),?_⟩
  rcases h.alternative with h|⟨e,hc,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨e,hd.trans hc,he⟩

theorem neutralLawBound_ge (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    neutralFloor s (refDensity m) ≤ neutralLawBound μ F s m := by
  have hx := mul_nonneg (div_nonneg (neutralMin_pos hs).le (by norm_num : (0:ℝ) ≤ 4))
    (lawLoss_nonneg μ F m)
  have hy := mul_nonneg (div_nonneg (neutralConstant_pos hs).le (by norm_num : (0:ℝ) ≤ 2))
    (lawDefect_nonneg μ F)
  unfold neutralLawBound
  linarith only [hx,hy]

theorem kNeutralLawBound_ge (μ : Measure Ω) (F : Ω → Site → ℝ) (hs : 0 < s) (m : ℕ) :
    kNeutralFloor s m ≤ kNeutralLawBound μ F s m :=
  le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (kNeutralMargin_pos hs).le (by norm_num)) (kLawLoss_nonneg μ F m))

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem neutralLaw_floor (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) :
    HeatLower (neutralLawCut μ F s) (neutralFloor s (refDensity m)) :=
  (h.neutralLaw_lower hs h1 h3 hd).weaken (neutralLawBound_ge μ F hs m)

theorem kNeutralLaw_floor (hs : 0 < s) (hd : lawDensity μ F = kDensity m) :
    HeatLower (neutralLawCut μ F s) (kNeutralFloor s m) :=
  (h.kNeutralLaw_lower hs hd).weaken (kNeutralLawBound_ge μ F hs m)

theorem neutralLaw_crystal (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3) (hr : LawCrystals μ F m) :
    Tendsto (neutralLawCut μ F s) atTop (𝓝 (neutralFloor s (refDensity m))) := by
  have ht := heatCut_limit (neutralModeTerm_integrable hs Neutral.away_M (refDensity m))
  rw [neutralModeTerm_integral] at ht
  apply ht.congr
  intro R
  apply setIntegral_congr_fun measurableSet_Icc
  intro t hm
  have hp : 0 < t := heatWindow_subset R hm
  obtain ⟨hν,hE⟩ := h.of_crystals (gauss_summable hp) (gauss_equalM _) h1 h3 hr
  rw [neutralLawIntegrand,hν,hE]
  unfold neutralModeTerm theta refEnergy
  ring

theorem kNeutralLaw_crystal (hs : 0 < s) (hr : KLawCrystals μ F m) :
    Tendsto (neutralLawCut μ F s) atTop (𝓝 (kNeutralFloor s m)) := by
  have ht := heatCut_limit (neutralModeTerm_integrable hs KNeutral.corner_away (kDensity m))
  rw [neutralModeTerm_integral] at ht
  apply ht.congr
  intro R
  apply setIntegral_congr_fun measurableSet_Icc
  intro t hm
  have hp : 0 < t := heatWindow_subset R hm
  obtain ⟨hν,hE⟩ := h.kLaw_of_crystals (gauss_summable hp) hr
  rw [neutralLawIntegrand,hν,hE]
  unfold neutralModeTerm theta kEnergy
  ring

theorem neutralLaw_eq_iff (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) :
    Tendsto (neutralLawCut μ F s) atTop (𝓝 (neutralFloor s (refDensity m))) ↔
      LawCrystals μ F m := by
  refine ⟨?_,h.neutralLaw_crystal hs h1 h3⟩
  intro ht
  have hle := (h.neutralLaw_lower hs h1 h3 hd).finite _ ht
  have hp := div_pos (neutralMin_pos hs) (by norm_num : (0:ℝ) < 4)
  have hq := div_pos (neutralConstant_pos hs) (by norm_num : (0:ℝ) < 2)
  have hx := mul_nonneg hp.le (lawLoss_nonneg μ F m)
  have hy := mul_nonneg hq.le (lawDefect_nonneg μ F)
  unfold neutralLawBound at hle
  have h₁ := le_antisymm (show neutralMin s / 4 * lawLoss μ F m ≤ 0 by
    linarith only [hle,hy]) hx
  have h₂ := le_antisymm (show neutralConstant s / 2 * lawDefect μ F ≤ 0 by
    linarith only [hle,hx]) hy
  exact h.from_zero_loss ((mul_eq_zero.mp h₁).resolve_left hp.ne')
    ((mul_eq_zero.mp h₂).resolve_left hq.ne')

theorem kNeutralLaw_eq_iff (hs : 0 < s) (hd : lawDensity μ F = kDensity m) :
    Tendsto (neutralLawCut μ F s) atTop (𝓝 (kNeutralFloor s m)) ↔ KLawCrystals μ F m := by
  refine ⟨?_,h.kNeutralLaw_crystal hs⟩
  intro ht
  have hle := (h.kNeutralLaw_lower hs hd).finite _ ht
  have hp := div_pos (kNeutralMargin_pos hs) (by norm_num : (0:ℝ) < 4)
  unfold kNeutralLawBound at hle
  have hx := le_antisymm (show kNeutralMargin s / 4 * kLawLoss μ F m ≤ 0 by
    linarith only [hle]) (mul_nonneg hp.le (kLawLoss_nonneg μ F m))
  have hz := (mul_eq_zero.mp hx).resolve_left hp.ne'
  have hall : ∀ᵐ ω ∂μ, ∀ p, triLoss (F ω) (1,0) (0,1) m p = 0 := by
    rw [ae_all_iff]
    intro p
    have he := ((h.triLoss_average m).mean p).trans hz
    exact (integral_eq_zero_iff_of_nonneg (fun _ => triLoss_nonneg _ _ _ _ _)
      ((h.triLoss_average m).integrable p)).mp he
  filter_upwards [hall] with ω hω
  exact kField_classify (h.binary ω) (fun x => (triLoss_zero _ _ _ _ _).mp (hω x))

end StationaryBinary
end Stripe
