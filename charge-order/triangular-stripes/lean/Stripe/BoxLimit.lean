import Stripe.BoxComparisons
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Thermodynamic lower bound and rigidity for arbitrary open configurations

No convergence of correlations, fixed period, ergodicity or first moment
is assumed. The occupations may depend on the observed size.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology

variable {η V : Site → ℝ} {a b ν : ℝ}

theorem openDiffSq_nonneg (n : ℕ) (η : Site → ℝ) (v : Site) :
    0 ≤ openDiffSq n η v := by
  apply sum_nonneg
  intro x _
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem openDefects_nonneg (n : ℕ) (η : Site → ℝ) : 0 ≤ openDefects n η :=
  div_nonneg (add_nonneg (add_nonneg (openDiffSq_nonneg _ _ _) (openDiffSq_nonneg _ _ _))
    (openDiffSq_nonneg _ _ _)) (boxVolume_pos n).le

theorem openDiffSq_le (n : ℕ) (η : Site → ℝ) (v : Site) :
    openDiffSq n η v ≤ diffSq (restrictBox n η) (red (n+1) v) := by
  rw [diffSq,sum_on_box n]
  apply sum_le_sum
  intro x hx
  by_cases he : x+v ∈ boxSites n
  · simp only [if_pos he,← red_add_box,restrictBox,Function.comp_apply,
      boxPoint_red n hx,boxPoint_red n he,le_refl]
  · rw [if_neg he]
    exact sq_nonneg _

theorem openDefects_le (n : ℕ) (η : Site → ℝ) :
    openDefects n η ≤ defects (restrictBox n η) / boxVolume n := by
  apply div_le_div_of_nonneg_right _ (boxVolume_pos _).le
  have h := add_le_add (add_le_add (openDiffSq_le n η (2,0)) (openDiffSq_le n η (0,2)))
    (openDiffSq_le n η (2,-2))
  simpa only [red,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,defects] using h

theorem box_bound (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (h : BinaryField η) (n : ℕ) :
    gasFloor V a (openDensity n η) + b/2 * openDefects n η ≤
      openEnergy n V η + boxError n V := by
  have hp := gas_bound hs ha hc (h.restrict n)
  rw [density_restrict] at hp
  have ht := div_le_div_of_nonneg_right hp (boxVolume_pos n).le
  rw [add_div,boxVolume,mul_div_cancel_left₀ _ (volume_pos (n+1)).ne',mul_div_assoc] at ht
  have hd := mul_le_mul_of_nonneg_left (openDefects_le n η) (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2))
  have hdiff := (abs_le.mp (box_energy_error hs h n)).1
  refine (add_le_add le_rfl hd).trans (ht.trans ?_)
  unfold boxVolume at hdiff
  linarith only [hdiff]

theorem continuous_gasFloor (V : Site → ℝ) (a : ℝ) : Continuous (gasFloor V a) := by
  unfold gasFloor nnFloor
  fun_prop

variable {u : ℕ → Site → ℝ}

theorem gasFloor_box_limit (hs : Summable V) (a : ℝ)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    Tendsto (fun n => gasFloor V a (openDensity n (u n)) - boxError n V)
      atTop (𝓝 (gasFloor V a ν)) := by
  simpa only [sub_zero,Function.comp_def] using
    (((continuous_gasFloor V a).tendsto ν).comp hd).sub (boxError_limit hs)

theorem box_liminf_penalty (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    gasFloor V a ν ≤ liminf (fun n => openEnergy n V (u n) -
      b/2 * openDefects n (u n)) atTop := by
  have hlim := gasFloor_box_limit hs a hd
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    linarith only [box_bound hs ha hb hc (h n) n]
  · apply IsBoundedUnder.isCoboundedUnder_ge
    refine isBoundedUnder_of_eventually_le (a := ∑' v, |V v|) ?_
    apply Eventually.of_forall
    intro n
    exact (sub_le_self _ (mul_nonneg (div_nonneg hb (by norm_num))
      (openDefects_nonneg n _))).trans (openEnergy_le hs (h n) n)

theorem box_liminf (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    gasFloor V a ν ≤ liminf (fun n => openEnergy n V (u n)) atTop := by
  have hlim := gasFloor_box_limit hs a hd
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    have hw := mul_nonneg (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2)) (openDefects_nonneg n (u n))
    linarith only [box_bound hs ha hb hc (h n) n,hw]
  · exact (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => openEnergy_le hs (h n) n)).isCoboundedUnder_ge

theorem box_defects_vanish (hs : Summable V) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : Supports V a b) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν))
    (he : Tendsto (fun n => openEnergy n V (u n)) atTop (𝓝 (gasFloor V a ν))) :
    Tendsto (fun n => openDefects n (u n)) atTop (𝓝 0) := by
  have ht := (he.sub (gasFloor_box_limit hs a hd)).div_const (b/2)
  rw [sub_self,zero_div] at ht
  refine squeeze_zero (fun n => openDefects_nonneg n (u n)) ?_ ht
  intro n
  rw [le_div_iff₀ (by exact div_pos hb (by norm_num : (0:ℝ) < 2))]
  linarith only [box_bound hs ha hb.le hc (h n) n]

end Stripe
