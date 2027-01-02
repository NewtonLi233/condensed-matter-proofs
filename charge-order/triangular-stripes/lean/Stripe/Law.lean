import Stripe.LawRigidity

/-!
# Exact stationary equality cases and the open chemical-potential intervals

Translation invariance of one- and two-point expectations is enough.
The conclusion is almost-sure membership in a finite family of global
crystals. A fully invariant law is then a mixture of uniform orbit laws.
-/
noncomputable section
namespace Stripe
open MeasureTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {a b μ₀ : ℝ}

theorem openEnergy_abs_bound (hs : Summable V) {η : Site → ℝ} (h : BinaryField η) (n : ℕ) :
    |openEnergy n V η| ≤ ∑' v, |V v| := by
  refine abs_le.mpr ⟨?_,openEnergy_le hs h n⟩
  have hn := openEnergy_le hs.neg h n
  simp only [Pi.neg_apply,abs_neg,openEnergy,neg_mul, Finset.sum_neg_distrib,neg_div] at hn
  exact neg_le.mp hn

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem energy_by_samples (hs : Summable V) {e : ℝ}
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => openEnergy n V (F ω)) atTop (𝓝 e)) :
    lawEnergy μ F V = e := by
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => openEnergy n V (F ω)) (f := fun _ => e)
    (fun _ => ∑' v, |V v|)
    (fun n => (h.open_integrable _ n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs]
      exact openEnergy_abs_bound hs (h.binary ω) n)) hl
  rw [unit_integral] at ht
  exact tendsto_nhds_unique (h.energy_limit hs) ht

theorem density_by_samples {ν : ℝ}
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => openDensity n (F ω)) atTop (𝓝 ν)) :
    lawDensity μ F = ν := by
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => openDensity n (F ω)) (f := fun _ => ν)
    (fun _ => (1:ℝ))
    (fun n => (h.density_integrable n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ (fun ω => by
      change ‖boxMean n (F ω)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg
        (boxMean_nonneg n (f := F ω) (fun p => ((h.binary ω).bounds p).1))]
      exact boxMean_le_one _ (fun p => ((h.binary ω).bounds p).2))) hl
  simp only [unit_integral,h.density_expectation] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem of_crystals (hs : Summable V) (hm : equalM V) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hr : LawCrystals μ F m) :
    lawDensity μ F = refDensity m ∧ lawEnergy μ F V = refEnergy V m := by
  constructor
  · apply h.density_by_samples
    filter_upwards [hr] with ω hω
    obtain ⟨A,hA,hF⟩ := hω
    rw [hF]
    exact (box_crystal hs hm h1 h3 hA 0).1
  · apply h.energy_by_samples hs
    filter_upwards [hr] with ω hω
    obtain ⟨A,hA,hF⟩ := hω
    rw [hF]
    have he := (box_crystal hs hm h1 h3 hA 0).2
    rw [gasFloor_commensurate _ _ (quarter_commensurate h1 h3)] at he
    exact he

theorem law_lower (hs : Summable V) (hc : Certificate V) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) : refEnergy V m ≤ lawEnergy μ F V := by
  obtain ⟨a,b,ha,hb,hsup⟩ := hc
  have he := h.law_gap hs ha.le hb.le hsup h1 h3
  rw [hd,sub_self,mul_zero,add_zero] at he
  exact le_trans (le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (div_nonneg (gapDelta_pos ha hb).le (by norm_num)) (lawLoss_nonneg _ _ _))
    (mul_nonneg (div_nonneg hb.le (by norm_num)) (lawDefect_nonneg _ _)))) he

theorem law_grand_lower (hs : Summable V) (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (μ₀ : ℝ) :
    refEnergy V m - μ₀ * refDensity m +
      (2 * gapDelta a b - |μ₀-gapSlope V a b m|) * |lawDensity μ F - refDensity m| +
      b/4 * lawDefect μ F ≤ lawEnergy μ F V - μ₀ * lawDensity μ F := by
  have he := h.law_plateau hs ha.le hb.le hc h1 h3
  have hx := le_abs_self ((μ₀-gapSlope V a b m)*(lawDensity μ F-refDensity m))
  rw [abs_mul] at hx
  linarith only [he,hx]

theorem law_grand_eq (hs : Summable V) (hm : equalM V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hμ : |μ₀-gapSlope V a b m| < 2 * gapDelta a b) :
    lawEnergy μ F V - μ₀ * lawDensity μ F = refEnergy V m - μ₀ * refDensity m ↔
      LawCrystals μ F m := by
  constructor
  · intro hE
    have he := h.law_grand_lower hs ha hb hc h1 h3 μ₀
    have hn := mul_nonneg (div_nonneg hb.le (by norm_num : (0:ℝ) ≤ 4))
      (lawDefect_nonneg μ F)
    have hd : lawDensity μ F = refDensity m := by
      by_contra hne
      have hh := mul_pos (sub_pos.mpr hμ) (abs_pos.mpr (sub_ne_zero.mpr hne))
      linarith only [he,hE,hn,hh]
    rw [hd] at hE
    exact h.equality_rigidity hs ha hb hc h1 h3 hd (by linarith only [hE])
  · intro hr
    obtain ⟨hd,he⟩ := h.of_crystals hs hm h1 h3 hr
    rw [hd,he]

end StationaryBinary

theorem law_ground_state_iff (h : StationaryBinary μ F) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) (h1 : 1 ≤ m) (h3 : m ≤ 3) (hd : lawDensity μ F = refDensity m) :
    lawEnergy μ F V = refEnergy V m ↔ LawCrystals μ F m := by
  obtain ⟨a,b,ha,hb,hsup⟩ := hc
  exact ⟨h.equality_rigidity hs ha hb hsup h1 h3 hd,
    fun hr => (h.of_crystals hs hm h1 h3 hr).2⟩

end Stripe
