import Stripe.Five

/-!
# Physical particle–hole differences and grand potentials

The finite energy counts each ordered pair, including the origin. Removing
the on-site term and halving converts it to the pair convention. Periodic
images at nonzero displacement remain in the sum. The comparison applies to
arbitrary configurations in the two neighbouring particle-number sectors.
-/
noncomputable section
namespace Stripe
open MeasureTheory

variable {L : ℕ} [NeZero L] {fp fm : Cell L → ℝ} {V : Site → ℝ}
variable {m : ℕ} {a b k u : ℝ}

def Ephys (V : Site → ℝ) (f : Cell L → ℝ) : ℝ :=
  (energy V f - volume L * density f * V 0) / 2

def physicalSite (V : Site → ℝ) (ν e : ℝ) : ℝ := (e - ν * V 0) / 2

def physicalCenter (V : Site → ℝ) (slope : ℝ) : ℝ := (slope - V 0) / 2

private theorem charge_estimate {ν e c g r : ℝ}
    (hdp : density fp = ν + 1 / volume L) (hdm : density fm = ν - 1 / volume L)
    (hp : volume L * (e + c * (density fp - ν) + g * (density fp - ν)^2 +
      r * |density fp - ν|) ≤ energy V fp)
    (hm : volume L * (e + c * (density fm - ν) + g * (density fm - ν)^2 +
      r * |density fm - ν|) ≤ energy V fm) :
    r + g / volume L ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V ν e := by
  have hN := volume_pos L
  have hN' := one_div_pos.mpr hN
  rw [hdp,add_sub_cancel_left,abs_of_pos hN'] at hp
  rw [hdm,show ν - 1 / volume L - ν = -(1 / volume L) by ring,abs_neg,abs_of_pos hN'] at hm
  unfold Ephys physicalSite
  rw [hdp,hdm]
  calc
    _ = (volume L * (e + c * (1 / volume L) + g * (1 / volume L)^2 + r * (1 / volume L)) -
            volume L * (ν + 1 / volume L) * V 0) / 2 +
        (volume L * (e + c * -(1 / volume L) + g * (-(1 / volume L))^2 + r * (1 / volume L)) -
            volume L * (ν - 1 / volume L) * V 0) / 2 -
        2 * volume L * ((e - ν * V 0) / 2) := by field_simp; ring
    _ ≤ _ := by linarith only [hp,hm]

theorem charge_four (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hp : IsBinary fp) (hm : IsBinary fm)
    (hdp : density fp = refDensity m + 1 / volume L)
    (hdm : density fm = refDensity m - 1 / volume L) :
    2 * gapDelta a b + gamma V a / volume L ≤
      Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (refDensity m) (refEnergy V m) := by
  have he (f : Cell L → ℝ) (hf : IsBinary f) :
      volume L * plateauFloor V a b m (density f) ≤ energy V f := by
    have hn := mul_nonneg (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4)) (defects_nonneg f)
    unfold plateauFloor
    linarith only [finite_plateau hs ha hb hc hf h1 h3,hn]
  exact charge_estimate (c := gapSlope V a b m) hdp hdm (he _ hp) (he _ hm)

theorem charge_three (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hp : IsBinary fp) (hm : IsBinary fm) (hdp : density fp = kDensity m + 1 / volume L)
    (hdm : density fm = kDensity m - 1 / volume L) :
    3 * k + kGamma V k / volume L ≤
      Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (kDensity m) (kEnergy V m) :=
  charge_estimate (c := kSlope V k m) hdp hdm
    (kFinite_plateau hs hk hc hp m) (kFinite_plateau hs hk hc hm m)

/-- The canonical second difference, evaluated on three independently minimizing states. -/
theorem charge_four_min {f₀ : Cell L → ℝ} (hL : 2 ∣ L) (hs : Summable V) (hM : equalM V)
    (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hp : Minimizes V (refDensity m + 1 / volume L) fp)
    (h₀ : Minimizes V (refDensity m) f₀)
    (hm : Minimizes V (refDensity m - 1 / volume L) fm) :
    2 * gapDelta a b + gamma V a / volume L ≤ Ephys V fp + Ephys V fm - 2 * Ephys V f₀ := by
  have ht := (minimizes_iff hL hs hM ⟨a,b,ha,hb,hc⟩ h1 h3 f₀).mp h₀
  have hper := ((candidates_iff hL m f₀).mp ht).2.2
  have he : 2 * volume L * physicalSite V (refDensity m) (refEnergy V m) = 2 * Ephys V f₀ := by
    unfold Ephys physicalSite refEnergy
    rw [energy_periodTwo hs hM h₀.1 hper,h₀.2.1]
    ring
  rw [← he]
  exact charge_four hs ha.le hb.le hc h1 h3 hp.1 hm.1 hp.2.1 hm.2.1

theorem charge_three_min {f₀ : Cell L → ℝ} (hL : 3 ∣ L) (hs : Summable V)
    (hk : 0 < k) (hc : KSupports V k) (h3 : m ≤ 3)
    (hp : Minimizes V (kDensity m + 1 / volume L) fp)
    (h₀ : Minimizes V (kDensity m) f₀)
    (hm : Minimizes V (kDensity m - 1 / volume L) fm) :
    3 * k + kGamma V k / volume L ≤ Ephys V fp + Ephys V fm - 2 * Ephys V f₀ := by
  have ht := (kMinimizes_iff hL ⟨hs,k,hk,hc⟩ h3 f₀).mp h₀
  have hl := ((kCandidates_iff hL m f₀).mp ht).2
  have he : 2 * volume L * physicalSite V (kDensity m) (kEnergy V m) = 2 * Ephys V f₀ := by
    unfold Ephys physicalSite
    rw [kEnergy_exact hs h₀.1 hl,h₀.2.1]
    ring
  rw [← he]
  exact charge_three hs hk.le hc hp.1 hm.1 hp.2.1 hm.2.1

/-- The on-site subtraction shifts the chemical potential as well as rescaling it. -/
private theorem physical_shift (V : Site → ℝ) (u c : ℝ) :
    |2 * u + V 0 - c| = 2 * |u - physicalCenter V c| := by
  rw [show 2 * u + V 0 - c = 2 * (u - physicalCenter V c) by unfold physicalCenter; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem physical_eq (V : Site → ℝ) (u ν e ν₀ e₀ : ℝ) :
    physicalSite V ν e - u * ν = physicalSite V ν₀ e₀ - u * ν₀ ↔
      e - (2 * u + V 0) * ν = e₀ - (2 * u + V 0) * ν₀ := by
  unfold physicalSite
  constructor <;> intro h <;> linarith only [h]

namespace StationaryBinary
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} (h : StationaryBinary μ F)
include h

/-- Physical grand-potential lower bound with a plateau of width at least 2δ. -/
theorem physical_four_lower (hs : Summable V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (h1 : 1 ≤ m) (h3 : m ≤ 3) (u : ℝ) :
    physicalSite V (refDensity m) (refEnergy V m) - u * refDensity m +
      (gapDelta a b - |u - physicalCenter V (gapSlope V a b m)|) *
        |lawDensity μ F - refDensity m| + b / 8 * lawDefect μ F ≤
      physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F := by
  have he := h.law_grand_lower hs ha hb hc h1 h3 (2 * u + V 0)
  rw [physical_shift] at he
  unfold physicalSite
  linarith only [he]

theorem physical_four_eq (hs : Summable V) (hm : equalM V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hu : |u - physicalCenter V (gapSlope V a b m)| < gapDelta a b) :
    physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F =
      physicalSite V (refDensity m) (refEnergy V m) - u * refDensity m ↔
      LawCrystals μ F m := by
  rw [physical_eq]
  apply h.law_grand_eq hs hm ha hb hc h1 h3
  rw [physical_shift]
  linarith only [hu]

/-- Physical grand-potential lower bound with a plateau of width at least 3k. -/
theorem physical_three_lower (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (m : ℕ) (u : ℝ) :
    physicalSite V (kDensity m) (kEnergy V m) - u * kDensity m +
      (3 * k / 2 - |u - physicalCenter V (kSlope V k m)|) * |lawDensity μ F - kDensity m| ≤
      physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F := by
  have he := h.kLaw_grand_lower hs hk hc m (2 * u + V 0)
  rw [physical_shift] at he
  unfold physicalSite
  linarith only [he]

theorem physical_three_eq (hs : Summable V) (hk : 0 < k) (hc : KSupports V k)
    (hu : |u - physicalCenter V (kSlope V k m)| < 3 * k / 2) :
    physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F =
      physicalSite V (kDensity m) (kEnergy V m) - u * kDensity m ↔
      KLawCrystals μ F m := by
  rw [physical_eq]
  apply h.kLaw_grand_eq hs hk hc
  rw [physical_shift]
  linarith only [hu]

end StationaryBinary
end Stripe
