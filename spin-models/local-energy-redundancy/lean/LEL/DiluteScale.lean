import LEL.DiluteDefs
import LEL.Exponent
import LEL.RealizationScale

/-!
# Growth estimates for a core with isolated shells

If k(r)/r² tends to a then the core contains asymptotically 3r² sites.
The extra shells contribute 6ar² sites to first order. This file gives
the limit comparison from the elementary finite bounds.
-/

noncomputable section
namespace LEL
open Finset Filter Topology

theorem dilute_card_tendsto (k : ℕ → ℕ) :
    Tendsto (fun r => (dilute r (k r)).card) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro r
  refine le_trans ?_ (dilute_card_ge r (k r))
  rw [id, Nat.mul_add, Nat.mul_one]
  omega

namespace DiluteScale

theorem core_quadratic (u v : ℕ) :
    Tendsto (fun r : ℕ => ((3*r*r + u*r + v : ℕ) : ℝ) / (r : ℝ)^2) atTop (𝓝 3) := by
  have h₁ := quadratic_scale_self.const_mul (3 : ℝ)
  have h₂ := (quadratic_scale_linear quadratic_scale_self).const_mul (u : ℝ)
  have h₃ := (quadratic_scale_const quadratic_scale_self).const_mul (v : ℝ)
  have h := (h₁.add h₂).add h₃
  simp only [mul_one, mul_zero, add_zero] at h
  refine h.congr ?_
  intro r
  push_cast
  ring

theorem full_card {k : ℕ → ℕ} {a : ℝ}
    (hk : Tendsto (fun r : ℕ => (k r : ℝ) / (r : ℝ)^2) atTop (𝓝 a))
    (hlo : ∀ r, 3*r*(r+1)+1+6*k r ≤ (dilute r (k r)).card + 6*r) :
    Tendsto (fun r : ℕ => ((dilute r (k r)).card : ℝ) / (r : ℝ)^2)
      atTop (𝓝 (3+6*a)) := by
  have hz : Tendsto (fun r : ℕ => ((3*r*(r+1)+1+6*k r : ℕ) : ℝ) / (r : ℝ)^2)
      atTop (𝓝 (3+6*a)) := by
    refine ((core_quadratic 3 1).add (hk.const_mul 6)).congr ?_
    intro r
    push_cast
    ring
  have hl := hz.sub ((quadratic_scale_linear quadratic_scale_self).const_mul 6)
  rw [mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hz ?_ ?_
  · apply Eventually.of_forall
    intro r
    rw [← mul_div_assoc, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hlo r)
  · exact Eventually.of_forall (fun r => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (dilute_card_le _ _)) (by positivity))

theorem ratio {k : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hz : Tendsto (fun r : ℕ => ((dilute r (k r)).card : ℝ) / (r : ℝ)^2)
      atTop (𝓝 (3+6*a))) (u v : ℕ) :
    Tendsto (fun r : ℕ => ((3*r*r + u*r + v : ℕ) : ℝ) / (dilute r (k r)).card)
      atTop (𝓝 (3 / (3+6*a))) := by
  apply scaled_ratio _ (by positivity : 3+6*a ≠ 0) (core_quadratic u v) hz
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  positivity

theorem rate {k : ℕ → ℕ} {a : ℝ} {G : Finset Sym} (ha : 0 ≤ a)
    (hz : Tendsto (fun r : ℕ => ((dilute r (k r)).card : ℝ) / (r : ℝ)^2)
      atTop (𝓝 (3+6*a)))
    (hup : ∀ r, ∀ v : Site, v ≠ 0 → (overlap (dilute r (k r)) v).card ≤ 3*r*r + 9*r + 8)
    (hG : ∀ r, PointGroup (dilute r (k r)) G) :
    Tendsto (fun r => logRate (dilute r (k r)) G) atTop (𝓝 (3 / (3+6*a) * Real.log 2)) := by
  have hl := ratio ha hz 1 0
  simp only [one_mul, add_zero] at hl
  refine log_rate_squeeze (c := 2) (dilute_card_tendsto k) hl (ratio ha hz 9 8) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hd := dimD_ge_overlap (hG r) (dilute_zero r _) (dilute_e r _ hr) (by decide)
    refine ⟨card_pos.mpr ⟨_, (hG r).one⟩, le_trans ?_
      (hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (dilute_overlap_lower _ _) 2)
  · exact Eventually.of_forall (fun r => dimD_le_overlap _ _ _ (hup r))

end DiluteScale
end LEL
