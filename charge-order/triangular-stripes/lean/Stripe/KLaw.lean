import Stripe.KBox
import Stripe.KLawTerms

/-!
# Exact stationary-law theorem at one and two thirds

The loss expectation vanishes precisely when every elementary triangle has
its required integer occupation almost surely. The resulting ordered states
are the occupied or vacant color classes on the infinite lattice.
-/
noncomputable section
namespace Stripe
open MeasureTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V η : Site → ℝ} {m : ℕ} {a μ₀ : ℝ}

theorem padded_tri (n : ℕ) (η : Site → ℝ) (m : ℕ) :
    (∑ p ∈ boxSites n, triLoss η (1,0) (0,1) m (boxCenter p)) ≤
      kLoss (restrictBox (n+4) η) m := by
  apply padded_sum_le n (triLoss η (1,0) (0,1) m)
    (triLoss (restrictBox (n+4) η) (1,0) (0,1) m) (fun _ => triLoss_nonneg _ _ _ _ _)
  intro p hp
  have hx := padded_neighbor n η hp (1,0) (by decide)
  have hy := padded_neighbor n η hp (0,1) (by decide)
  have hz := padded_neighbor n η hp (1,1) (by decide)
  simp only [red,Int.cast_one,Int.cast_zero] at hx hy hz
  have h1 : ((1,0):Cell (n+4+1)) + (0,1) = (1,1) := by ext <;> simp
  have h2 : ((1,0) : Site)+(0,1)=(1,1) := by decide
  simp only [triLoss,triUp,triDown,add_assoc _ ((1,0) : Cell (n+4+1)) (0,1),
    add_assoc _ ((1,0) : Site) (0,1),h1,h2,hx,hy,hz,padded_center _ _ hp]

theorem kFieldPenalty_bound (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (hη : BinaryField η) (m n : ℕ) :
    kEnergy V m + kSlope V a m * (openDensity (n+4) η - kDensity m) +
      (∑ p ∈ boxSites n, a/2 * triLoss η (1,0) (0,1) m (boxCenter p)) / boxVolume (n+4) ≤
      openEnergy (n+4) V η + boxError (n+4) V := by
  have hblock := mul_le_mul_of_nonneg_left (padded_tri n η m)
    (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))
  have hgap := kFinite_gap hs hc (hη.restrict (n+4)) m
  have hE : energy V (restrictBox (n+4) η) / boxVolume (n+4) ≤
      openEnergy (n+4) V η + boxError (n+4) V := by
    linarith only [(abs_le.mp (box_energy_error hs hη (n+4))).1]
  refine le_trans ?_ hE
  rw [le_div_iff₀ (boxVolume_pos _),add_mul,div_mul_cancel₀ _ (boxVolume_pos _).ne',
    ← Finset.mul_sum]
  rw [density_restrict] at hgap
  have hγ := mul_nonneg (volume_pos (n+4+1)).le
    (mul_nonneg (kGamma_nonneg hc) (sq_nonneg (openDensity (n+4) η - kDensity m)))
  unfold boxVolume
  linarith only [hblock,hgap,hγ]

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem kLaw_gap (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a) (m : ℕ) :
    kEnergy V m + kSlope V a m * (lawDensity μ F - kDensity m) +
      a/2 * kLawLoss μ F m ≤ lawEnergy μ F V := by
  have hp := (h.triLoss_average m).scale (a/2)
  have hh := h.transfer hs (kEnergy V m) (kSlope V a m) (kDensity m) hp
    (fun n ω => kFieldPenalty_bound hs ha hc (h.binary ω) m n)
  rw [integral_const_mul] at hh
  exact hh

theorem kLaw_plateau (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a) (m : ℕ) :
    kEnergy V m + kSlope V a m * (lawDensity μ F - kDensity m) +
      3*a * |lawDensity μ F - kDensity m| ≤ lawEnergy μ F V := by
  have hp := mul_le_mul_of_nonneg_left (h.kLawLoss_lower m) ha
  linarith only [hp,h.kLaw_gap hs ha hc m]

theorem kLaw_lower (hV : KAdmissible V) (hd : lawDensity μ F = kDensity m) :
    kEnergy V m ≤ lawEnergy μ F V := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  have he := h.kLaw_plateau hs ha.le hc m
  simpa only [hd,sub_self,mul_zero,add_zero,abs_zero] using he

theorem kLaw_grand_lower (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (m : ℕ) (μ₀ : ℝ) :
    kEnergy V m - μ₀ * kDensity m +
      (3*a - |μ₀ - kSlope V a m|) * |lawDensity μ F - kDensity m| ≤
      lawEnergy μ F V - μ₀ * lawDensity μ F := by
  have he := h.kLaw_plateau hs ha hc m
  have hx := le_abs_self ((μ₀-kSlope V a m)*(lawDensity μ F-kDensity m))
  rw [abs_mul] at hx
  linarith only [he,hx]

theorem kLaw_of_crystals (hs : Summable V) (hr : KLawCrystals μ F m) :
    lawDensity μ F = kDensity m ∧ lawEnergy μ F V = kEnergy V m := by
  constructor
  · apply h.density_by_samples
    filter_upwards [hr] with ω hω
    obtain ⟨A,hA,hF⟩ := hω
    rw [hF]
    exact (kBox_crystal hs hA).1
  · apply h.energy_by_samples hs
    filter_upwards [hr] with ω hω
    obtain ⟨A,hA,hF⟩ := hω
    rw [hF]
    exact (kBox_crystal hs hA).2

theorem kLaw_rigidity (hV : KAdmissible V) (hd : lawDensity μ F = kDensity m)
    (he : lawEnergy μ F V = kEnergy V m) : KLawCrystals μ F m := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  have hg := h.kLaw_gap hs ha.le hc m
  rw [hd,he,sub_self,mul_zero,add_zero] at hg
  have hh : a/2 * kLawLoss μ F m = 0 := le_antisymm (by linarith only [hg])
    (mul_nonneg (div_nonneg ha.le (by norm_num)) (kLawLoss_nonneg _ _ _))
  have hz := (mul_eq_zero.mp hh).resolve_left (div_pos ha (by norm_num)).ne'
  have hall : ∀ᵐ ω ∂μ, ∀ p, triLoss (F ω) (1,0) (0,1) m p = 0 := by
    rw [ae_all_iff]
    intro p
    have hp := ((h.triLoss_average m).mean p).trans hz
    exact (integral_eq_zero_iff_of_nonneg (fun _ => triLoss_nonneg _ _ _ _ _)
      ((h.triLoss_average m).integrable p)).mp hp
  filter_upwards [hall] with ω hω
  exact kField_classify (h.binary ω) (fun x => (triLoss_zero _ _ _ _ _).mp (hω x))

theorem kLaw_grand_eq (hs : Summable V) (ha : 0 < a) (hc : KSupports V a)
    (hμ : |μ₀-kSlope V a m| < 3*a) :
    lawEnergy μ F V - μ₀ * lawDensity μ F = kEnergy V m - μ₀ * kDensity m ↔
      KLawCrystals μ F m := by
  constructor
  · intro hE
    have he := h.kLaw_grand_lower hs ha.le hc m μ₀
    have hd : lawDensity μ F = kDensity m := by
      by_contra hne
      have hh := mul_pos (sub_pos.mpr hμ) (abs_pos.mpr (sub_ne_zero.mpr hne))
      linarith only [he,hE,hh]
    rw [hd] at hE
    exact h.kLaw_rigidity ⟨hs,a,ha,hc⟩ hd (by linarith only [hE])
  · intro hr
    obtain ⟨hd,he⟩ := h.kLaw_of_crystals hs hr
    rw [hd,he]

end StationaryBinary

theorem kLaw_ground_state_iff (h : StationaryBinary μ F) (hV : KAdmissible V)
    (hd : lawDensity μ F = kDensity m) :
    lawEnergy μ F V = kEnergy V m ↔ KLawCrystals μ F m :=
  ⟨h.kLaw_rigidity hV hd,fun hh => (h.kLaw_of_crystals hV.1 hh).2⟩

end Stripe
