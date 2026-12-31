import LEL.Star
import LEL.ExponentBasic
import Mathlib.Tactic.FieldSimp

/-!
# Sharpness of the universal connected-patch lower exponent

The bare star has `6r+1` sites. Its unit horizontal overlap and its
largest possible nonzero overlap both have limiting density `1/3`.
-/

noncomputable section
namespace LEL
open Filter Topology Finset

theorem star_card_tendsto : Tendsto (fun r => (star r).card) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro r
  change r ≤ (star r).card
  rw [star_card]
  omega

private theorem star_ratio (c : ℕ) :
    Tendsto (fun r => ((2*r+c : ℕ) : ℝ) / (star r).card) atTop (𝓝 (1/3 : ℝ)) := by
  have hz : Tendsto (fun r => ((star r).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp star_card_tendsto
  have he := (tendsto_const_nhds (x := (c : ℝ) - 1/3)).div_atTop hz
  have h := (tendsto_const_nhds (x := (1/3 : ℝ))).add he
  rw [add_zero] at h
  refine h.congr ?_
  intro r
  rw [star_card]
  push_cast
  field_simp
  ring

theorem star_log_rate {G : Finset Sym} (hG : ∀ r, PointGroup (star r) G) :
    Tendsto (fun r => logRate (star r) G) atTop (𝓝 ((1:ℝ)/3 * Real.log 2)) := by
  refine overlap_log_rate (v := fun _ => (1, 0)) star_card_tendsto ?_ ?_
    (Eventually.of_forall star_upper) (star_ratio 7)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact ⟨hG r, star_zero r, star_e r hr, (by decide : ((1, 0) : Site) ≠ 0)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (star_ratio 0) (star_ratio 7) ?_ ?_
    · exact Eventually.of_forall fun r =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (star_lower r)) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun r => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (star_upper r (1, 0) (by decide))) (Nat.cast_nonneg _)

theorem star_log_rate_C6 :
    Tendsto (fun r => logRate (star r) cSix) atTop (𝓝 ((1:ℝ)/3 * Real.log 2)) :=
  star_log_rate (fun r => cGroup (star_stableC r))

theorem star_log_rate_D6 :
    Tendsto (fun r => logRate (star r) dSix) atTop (𝓝 ((1:ℝ)/3 * Real.log 2)) :=
  star_log_rate (fun r => dGroup (star_stableD r))

end LEL
