import Stripe.LocalEmbed
import Stripe.LocalDefect

/-!
# Convergence of the periodic correction and its defect

A summable potential times the finitely supported change of correlation
admits a majorant independent of the torus size. Each fixed jump has
eventually its exact full-lattice value.
-/
noncomputable section
namespace Stripe.Local
open Finset Filter Topology

theorem summable_corr {V : Site → ℝ} (hs : Summable V) {L : ℕ} [NeZero L]
    {f : Cell L → ℝ} (hf : IsBinary f) :
    Summable (fun v => V v * corr f (red L v)) := by
  have hb (q : Cell L) : |corr f q| ≤ volume L := by
    unfold corr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    change _ ≤ (Fintype.card (Cell L) : ℝ)
    calc
      _ ≤ ∑ _ : Cell L, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rcases hf p with hp|hp <;> rcases hf (p+q) with hq|hq <;>
          rw [hp,hq] <;> norm_num
      _ = _ := by simp
  refine Summable.of_norm_bounded _ (hs.abs.mul_right (volume L)) (fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

namespace Edit
variable {A : Motif} {d : Site → ℝ} {v : Site} (hd : Edit A d)
include hd

theorem energy_limit {V : Site → ℝ} (hs : Summable V) :
    Tendsto (fun n => energy V (hd.copied n) - energy V (baseline A n))
      atTop (𝓝 (deltaEnergy V A d)) := by
  have lim : Tendsto (fun n => ∑' v, V v * hd.correction n v) atTop
      (𝓝 (deltaEnergy V A d)) := by
    apply tendsto_tsum_of_dominated_convergence
      (g := fun v => V v * deltaCorr A d v)
      (hs.abs.mul_right ((hd.sites.card:ℝ)*2))
    · intro v
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd.correction_eventually v] with n hn
      rw [hn]
    · filter_upwards [hd.eventually_binary] with n hn
      intro v
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hd.correction_bound hn v) (abs_nonneg _)
  refine lim.congr' ?_
  filter_upwards [hd.eventually_binary] with n hn
  unfold energy
  rw [← (summable_corr hs hn).tsum_sub (summable_corr hs (baseline_binary A n))]
  exact tsum_congr (fun v => mul_sub _ _ _)

theorem diff_eventually (hv : red 2 v = 0) :
    ∀ᶠ n : ℕ in atTop,
      diffSq (hd.copied n) (red (size n) v) = axisDefect A d v := by
  filter_upwards [hd.correction_eventually v,hd.eventually_binary] with n hc hn
  have hz : corr (baseline A n) (red (size n) v) = corr (baseline A n) 0 := by
    have hm : parity (size_even n) (red (size n) v) = 0 := by
      change (ZMod.castHom (size_even n) (ZMod 2) (v.1:ZMod (size n)),
        ZMod.castHom (size_even n) (ZMod 2) (v.2:ZMod (size n))) = _
      rw [map_intCast,map_intCast]
      exact hv
    unfold corr baseline liftOcc
    simp only [map_add,hm,add_zero]
  rw [diffSq_eq,hd.axis_eq hv,← hc,correction,hz,
    hn.corr_zero,(baseline_binary A n).corr_zero,← hd.population n]
  ring

theorem defect_eventually :
    ∀ᶠ n : ℕ in atTop, defects (hd.copied n) = totalDefect A d := by
  filter_upwards [hd.diff_eventually (v := (2,0)) (by decide),
    hd.diff_eventually (v := (0,2)) (by decide),
    hd.diff_eventually (v := (2,-2)) (by decide)] with n he hf hg
  simp only [red,Int.cast_ofNat,Int.cast_zero,Int.cast_neg] at he hf hg
  rw [defects,totalDefect,he,hf,hg]

end Edit
end Stripe.Local
