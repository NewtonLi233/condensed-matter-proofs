import Stripe.LawInterior

/-!
# From a uniform open-box inequality to the stationary energy

The comparison applies to any nonnegative local penalty with shift-invariant
expectation. Its use below requires stationarity only up to degree two.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {a b : ℝ} {m : ℕ}

namespace StationaryBinary

variable (h : StationaryBinary μ F)
include h

theorem transfer (hs : Summable V) (r s t : ℝ) {P : Site → Ω → ℝ}
    (hp : SameAverage μ P)
    (hl : ∀ n ω, r + s * (openDensity (n+4) (F ω) - t) +
      (∑ p ∈ boxSites n, P (boxCenter p) ω) / boxVolume (n+4) ≤
      openEnergy (n+4) V (F ω) + boxError (n+4) V) :
    r + s * (lawDensity μ F - t) + (∫ ω, P 0 ω ∂μ) ≤ lawEnergy μ F V := by
  have aux (n : ℕ) : r + s * (lawDensity μ F - t) +
      boxVolume n / boxVolume (n+4) * (∫ ω, P 0 ω ∂μ) ≤
      (∫ ω, openEnergy (n+4) V (F ω) ∂μ) + boxError (n+4) V := by
    have hD : Integrable (fun ω => openDensity (n+4) (F ω) - t) μ :=
      (h.density_integrable _).sub (integrable_const _)
    have hR : Integrable (fun ω => r + s * (openDensity (n+4) (F ω) - t)) μ :=
      (integrable_const _).add (hD.const_mul s)
    have hf : Integrable (fun ω => ∑ p ∈ boxSites n, P (boxCenter p) ω) μ :=
      integrable_finset_sum _ (fun p _ => hp.integrable (boxCenter p))
    have hle := integral_mono (μ := μ)
      (f := fun ω => r + s * (openDensity (n+4) (F ω) - t) +
        (∑ p ∈ boxSites n, P (boxCenter p) ω) / boxVolume (n+4))
      (g := fun ω => openEnergy (n+4) V (F ω) + boxError (n+4) V)
      (hR.add (hf.div_const _)) ((h.open_integrable V _).add (integrable_const _))
      (hl n)
    rw [integral_add hR (hf.div_const _), integral_add (integrable_const _) (hD.const_mul s),
      integral_const_mul, integral_sub (h.density_integrable _) (integrable_const _),
      h.density_expectation,integral_div,integral_finset_sum _ (fun p _ =>
        hp.integrable (boxCenter p)), integral_add (h.open_integrable V _) (integrable_const _)] at hle
    simp only [hp.mean,Finset.sum_const,nsmul_eq_mul,← boxVolume_eq,unit_integral] at hle
    rwa [div_mul_eq_mul_div]
  have ht := (tendsto_const_nhds (x := r + s * (lawDensity μ F - t))).add
    (box_padded_limit.mul_const (∫ ω, P 0 ω ∂μ))
  have hu := ((h.energy_limit hs).add (boxError_limit hs)).comp (tendsto_add_atTop_nat 4)
  rw [one_mul] at ht
  rw [add_zero] at hu
  exact le_of_tendsto_of_tendsto ht hu (Eventually.of_forall aux)

theorem law_gap (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    refEnergy V m + gapSlope V a b m * (lawDensity μ F - refDensity m) +
      (gapDelta a b/2 * lawLoss μ F m + b/4 * lawDefect μ F) ≤ lawEnergy μ F V := by
  have hp : SameAverage μ (fun p ω => fieldPenalty a b m (F ω) p) :=
    ((h.block_square m).scale (gapDelta a b/2)).add (h.defect_mean.scale (b/4))
  have hm := h.transfer hs (refEnergy V m) (gapSlope V a b m) (refDensity m) hp
    (fun n ω => fieldPenalty_bound hs ha hb hc h1 h3 (h.binary ω) n)
  unfold fieldPenalty at hm
  rw [integral_add (((h.block_square m).integrable 0).const_mul _)
    ((h.defect_mean.integrable 0).const_mul _), integral_const_mul, integral_const_mul] at hm
  exact hm

theorem block_expectation (m : ℕ) :
    (∫ ω, blockAt (F ω) 0 - m ∂μ) = 4 * lawDensity μ F - m := by
  have h01 : Integrable (fun ω => F ω 0 + F ω (0+(1,0))) μ :=
    (h.coord_integrable _).add (h.coord_integrable _)
  have h012 : Integrable (fun ω => F ω 0 + F ω (0+(1,0)) + F ω (0+(0,1))) μ :=
    h01.add (h.coord_integrable _)
  have h0123 : Integrable (fun ω => blockAt (F ω) 0) μ :=
    h012.add (h.coord_integrable _)
  rw [integral_sub h0123 (integrable_const _),unit_integral]
  unfold blockAt
  rw [integral_add h012 (h.coord_integrable _),integral_add h01 (h.coord_integrable _),
    integral_add (h.coord_integrable _) (h.coord_integrable _)]
  simp only [h.mean]
  ring

theorem law_block_loss_lower (m : ℕ) :
    4 * |lawDensity μ F - refDensity m| ≤ lawLoss μ F m := by
  have hr (ω : Ω) : |blockAt (F ω) 0 - m| ≤ (blockAt (F ω) 0 - m)^2 := by
    have hp := (h.binary ω).restrict (0+4)
    have hi (x : Site) (hx : x ∈ boxSites (0+4)) :
        restrictBox (0+4) (F ω) (red (0+4+1) x) = F ω x :=
      congrArg (F ω) (boxPoint_red _ hx)
    have he : blockCount (restrictBox (0+4) (F ω)) 0 = blockAt (F ω) 0 := by
      have h0 := hi (0,0) (by simp only [boxSites_mem]; norm_num)
      have h1 := hi (1,0) (by simp only [boxSites_mem]; norm_num)
      have h2 := hi (0,1) (by simp only [boxSites_mem]; norm_num)
      have h3 := hi (1,1) (by simp only [boxSites_mem]; norm_num)
      simp only [red,Int.cast_one,Int.cast_zero] at h0 h1 h2 h3
      unfold blockCount blockAt
      simp only [zero_add,h1,h2,h3]
      rw [show (0:Cell (0+4+1)) = (0,0) from rfl,h0]
      rfl
    simpa only [he] using hp.block_rounding 0 m
  have hmean : Integrable (fun ω => blockAt (F ω) 0 - m) μ := (h.block_mean m).integrable 0
  have hsq : Integrable (fun ω => (blockAt (F ω) 0 - m)^2) μ := (h.block_square m).integrable 0
  have hu := integral_mono hmean.abs hsq hr
  have hd := (norm_integral_le_integral_norm (μ := μ) (fun ω => blockAt (F ω) 0 - m))
  simp only [Real.norm_eq_abs,h.block_expectation m] at hd
  rw [show 4 * lawDensity μ F - (m:ℝ) = 4*(lawDensity μ F - refDensity m) by
    unfold refDensity; ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hd
  exact hd.trans hu

theorem law_plateau (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    refEnergy V m + gapSlope V a b m * (lawDensity μ F - refDensity m) +
      2 * gapDelta a b * |lawDensity μ F - refDensity m| + b/4 * lawDefect μ F ≤
        lawEnergy μ F V := by
  have hd : 0 ≤ gapDelta a b := le_min ha hb
  have hl := mul_le_mul_of_nonneg_left (h.law_block_loss_lower m) hd
  linarith only [hl,h.law_gap hs ha hb hc h1 h3]

end StationaryBinary
end Stripe
