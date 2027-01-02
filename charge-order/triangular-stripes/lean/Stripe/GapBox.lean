import Stripe.Gap
import Stripe.Box

/-!
# Cusps in open-boundary energy densities

The defect penalty and the cusp hold for every limiting density, including
nonperiodic approximating sequences. The chemical potential is measured in
the convention of the ordered pair sum.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology
variable {V η : Site → ℝ} {a b ν μ : ℝ} {m : ℕ}

def plateauFloor (V : Site → ℝ) (a b : ℝ) (m : ℕ) (ν : ℝ) : ℝ :=
  refEnergy V m + gapSlope V a b m * (ν-refDensity m) +
    gamma V a * (ν-refDensity m)^2 + 2 * gapDelta a b * |ν-refDensity m|

theorem plateau_center (V : Site → ℝ) (a b : ℝ) (m : ℕ) :
    plateauFloor V a b m (refDensity m) = refEnergy V m := by
  simp [plateauFloor]

theorem continuous_plateauFloor (V : Site → ℝ) (a b : ℝ) (m : ℕ) :
    Continuous (plateauFloor V a b m) := by
  unfold plateauFloor
  fun_prop

theorem plateau_strict (hc : Supports V a b)
    (hμ : |μ-gapSlope V a b m| < 2 * gapDelta a b) (hne : ν ≠ refDensity m) :
    refEnergy V m - μ * refDensity m < plateauFloor V a b m ν - μ * ν := by
  have hg := mul_nonneg (gamma_nonneg hc) (sq_nonneg (ν-refDensity m))
  have hd := mul_lt_mul_of_pos_right hμ (abs_pos.mpr (sub_ne_zero.mpr hne))
  rw [← abs_mul] at hd
  have h := (le_abs_self _).trans_lt hd
  unfold plateauFloor
  linarith only [h,hg]

theorem plateau_weak (hc : Supports V a b)
    (hμ : |μ-gapSlope V a b m| ≤ 2 * gapDelta a b) (ν : ℝ) :
    refEnergy V m - μ * refDensity m ≤ plateauFloor V a b m ν - μ * ν := by
  have hg := mul_nonneg (gamma_nonneg hc) (sq_nonneg (ν-refDensity m))
  have hd := mul_le_mul_of_nonneg_right hμ (abs_nonneg (ν-refDensity m))
  rw [← abs_mul] at hd
  have h := (le_abs_self _).trans hd
  unfold plateauFloor
  linarith only [h,hg]

theorem finite_plateau_density {L : ℕ} [NeZero L] {f : Cell L → ℝ}
    (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (hf : IsBinary f) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    plateauFloor V a b m (density f) + b/4 * (defects f / volume L) ≤
    energy V f / volume L := by
  rw [le_div_iff₀ (volume_pos L), add_mul, mul_assoc (b/4),
    div_mul_cancel₀ _ (volume_pos L).ne']
  refine le_trans ?_ (finite_plateau hs ha hb hc hf h1 h3)
  unfold plateauFloor
  exact le_of_eq (by ring)

theorem box_plateau_bound (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (h : BinaryField η) (h1 : 1 ≤ m) (h3 : m ≤ 3) (n : ℕ) :
    plateauFloor V a b m (openDensity n η) + b/4 * openDefects n η ≤
      openEnergy n V η + boxError n V := by
  have hp := finite_plateau_density hs ha hb hc (h.restrict n) h1 h3
  rw [density_restrict] at hp
  have hdiff := (abs_le.mp (box_energy_error hs h n)).1
  have hd := mul_le_mul_of_nonneg_left (openDefects_le n η)
    (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4))
  refine (add_le_add le_rfl hd).trans (hp.trans ?_)
  unfold boxVolume at hdiff
  linarith only [hdiff]

theorem box_plateau_penalty {u : ℕ → Site → ℝ}
    (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h : ∀ n, BinaryField (u n)) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    plateauFloor V a b m ν ≤ liminf (fun n => openEnergy n V (u n) -
      b/4 * openDefects n (u n)) atTop := by
  have hlim := (((continuous_plateauFloor V a b m).tendsto ν).comp hd).sub (boxError_limit hs)
  rw [sub_zero] at hlim
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    linarith only [box_plateau_bound hs ha hb hc (h n) h1 h3 n]
  · apply IsBoundedUnder.isCoboundedUnder_ge
    refine isBoundedUnder_of_eventually_le (a := ∑' v, |V v|) ?_
    apply Eventually.of_forall
    intro n
    exact (sub_le_self _ (mul_nonneg (div_nonneg hb (by norm_num))
      (openDefects_nonneg n _))).trans (openEnergy_le hs (h n) n)

theorem box_plateau {u : ℕ → Site → ℝ}
    (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h : ∀ n, BinaryField (u n)) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    plateauFloor V a b m ν ≤ liminf (fun n => openEnergy n V (u n)) atTop := by
  have hlim := (((continuous_plateauFloor V a b m).tendsto ν).comp hd).sub (boxError_limit hs)
  rw [sub_zero] at hlim
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    have hnonneg := mul_nonneg (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4))
      (openDefects_nonneg n (u n))
    linarith only [box_plateau_bound hs ha hb hc (h n) h1 h3 n,hnonneg]
  · exact (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => openEnergy_le hs (h n) n)).isCoboundedUnder_ge

end Stripe
