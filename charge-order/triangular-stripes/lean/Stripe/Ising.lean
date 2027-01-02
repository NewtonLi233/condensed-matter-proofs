import Stripe.Law
import Stripe.KMixture
import Stripe.Gate

/-!
# The zero-field antiferromagnetic Ising problem

Write s = 2η−1. The energy in this file counts every undirected pair once
and excludes the on-site term, independently of the assigned V(0).
There is no magnetization constraint in the lower bound.
-/
noncomputable section
namespace Stripe
open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {a b : ℝ}

def spinPair (μ : Measure Ω) (F : Ω → Site → ℝ) (v : Site) :=
  ∫ ω, (2 * F ω 0 - 1) * (2 * F ω v - 1) ∂μ

def spinEnergy (μ : Measure Ω) (F : Ω → Site → ℝ) (V : Site → ℝ) :=
  ((∑' v, V v * spinPair μ F v) - V 0) / 2

def spinMag (μ : Measure Ω) (F : Ω → Site → ℝ) := ∫ ω, 2 * F ω 0 - 1 ∂μ

theorem StationaryBinary.spinMag_eq (h : StationaryBinary μ F) :
    spinMag μ F = 2 * lawDensity μ F - 1 := by
  rw [spinMag,integral_sub ((h.coord_integrable _).const_mul _) (integrable_const _),
    integral_const_mul,h.mean,unit_integral]

theorem StationaryBinary.spinPair_eq (h : StationaryBinary μ F) (v : Site) :
    spinPair μ F v = 4 * lawPair μ F v + (1-4*lawDensity μ F) := by
  have h0 := (h.pair_integrable 0 v).const_mul (4:ℝ)
  have h1 := (h.coord_integrable 0).const_mul (2:ℝ)
  have h2 := (h.coord_integrable v).const_mul (2:ℝ)
  have he (ω : Ω) : (2*F ω 0-1)*(2*F ω v-1) =
      4*(F ω 0*F ω v) - 2*F ω 0 - 2*F ω v + 1 := by ring
  unfold spinPair
  simp_rw [he]
  have h01 : Integrable (fun ω => 4*(F ω 0 * F ω v) - 2*F ω 0) μ := h0.sub h1
  have h02 : Integrable (fun ω => 4*(F ω 0 * F ω v) - 2*F ω 0 - 2*F ω v) μ := h01.sub h2
  rw [integral_add h02 (integrable_const (1 : ℝ)),integral_sub h01 h2,
    integral_sub h0 h1, integral_const_mul,integral_const_mul,integral_const_mul,
    h.mean,h.mean,unit_integral,h.pair,sub_zero]
  ring

theorem symbol_gamma (V : Site → ℝ) : symbol V 0 0 = ∑' z, V z := by
  simp [symbol,phase]

theorem StationaryBinary.spinEnergy_eq (h : StationaryBinary μ F) (hs : Summable V) :
    spinEnergy μ F V =
    (4*lawEnergy μ F V + symbol V 0 0 * (1-4*lawDensity μ F) - V 0)/2 := by
  have he (v : Site) : V v * spinPair μ F v =
      4*(V v*lawPair μ F v) + V v*(1-4*lawDensity μ F) := by
    rw [h.spinPair_eq]
    ring
  unfold spinEnergy
  simp_rw [he]
  rw [((h.pair_summable hs).mul_left 4).tsum_add (hs.mul_right _),tsum_mul_left,
    tsum_mul_right,symbol_gamma,lawEnergy]

theorem gapSlope_half (V : Site → ℝ) (a b : ℝ) :
    gapSlope V a b 2 = symbol V 0 0 := by
  simp only [gapSlope,gamma,refDensity,Nat.cast_ofNat]
  ring

/-- Quantitative unconstrained inequality, with magnetization and two-step defects. -/
theorem StationaryBinary.ising_bound (h : StationaryBinary μ F) (hs : Summable V)
    (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b) :
    (symbol V π 0 - V 0)/2 + 2*gapDelta a b*|spinMag μ F| +
        b/2 * lawDefect μ F ≤ spinEnergy μ F V := by
  have he := h.law_grand_lower hs ha hb hc (m:=2) (by decide) (by decide) (symbol V 0 0)
  rw [gapSlope_half,sub_self,abs_zero,sub_zero] at he
  simp only [refEnergy,refDensity,Nat.cast_ofNat] at he
  rw [h.spinEnergy_eq hs,h.spinMag_eq,show 2*lawDensity μ F-1 = 2*(lawDensity μ F-2/4) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [he]

theorem StationaryBinary.ising_eq (h : StationaryBinary μ F) (hv : ClassAdmissible V) :
    spinEnergy μ F V = (symbol V π 0 - V 0)/2 ↔ LawCrystals μ F 2 := by
  obtain ⟨hs,hm,a,b,ha,hb,hc⟩ := hv
  have hx : |symbol V 0 0 - gapSlope V a b 2| < 2*gapDelta a b := by
    rw [gapSlope_half,sub_self,abs_zero]
    exact mul_pos (by norm_num) (gapDelta_pos ha hb)
  rw [h.spinEnergy_eq hs,← h.law_grand_eq hs hm ha hb hc (by decide) (by decide) hx]
  simp only [refEnergy,refDensity,Nat.cast_ofNat]
  constructor <;> intro he <;> linarith only [he]

/-- The zero-field power-law result, with an infinite-volume stationary law. -/
theorem ising_power (h : StationaryBinary μ F) {α : ℝ} (hα : 2 < α) :
    let V := powerLaw (α/2)
    symbol V π 0 / 2 ≤ spinEnergy μ F V ∧
      (spinEnergy μ F V = symbol V π 0 / 2 ↔ LawCrystals μ F 2) := by
  have hv := (inverse_power_blend hα).admissible
  have he := h.ising_eq hv
  obtain ⟨hs,_,a,b,ha,hb,hc⟩ := hv
  have hg := h.ising_bound hs ha hb hc
  rw [powerLaw_zero (by linarith : 0 < α/2),sub_zero] at he hg
  refine ⟨?_,he⟩
  exact le_trans ((le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (gapDelta_pos ha hb).le) (abs_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (lawDefect_nonneg μ F)))) hg

end Stripe
