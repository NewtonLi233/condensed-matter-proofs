import LEL.ExponentBasic
import LEL.StarGeometry

/-!
# Removing the harmless unit in the logarithm

On a positive-dimensional family the discrepancy between log(1+d) and
log d is bounded by log 2. Its per-site contribution therefore tends
to zero. In particular the ordinary logarithm is legitimate on every
positive-radius spoked hexagon.
-/

namespace LEL
open Filter Topology

/-- On a growing family with eventually positive dimensions, convergence of
    the regularized exponent also gives the ordinary dimension exponent. -/
theorem log_of_logRate {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym} {a : ℝ}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (hd : ∀ᶠ i in l, 0 < dimD (S i) G)
    (hlim : Tendsto (fun i => logRate (S i) G) l (𝓝 a)) :
    Tendsto (fun i => Real.log (dimD (S i) G : ℝ) / ((S i).card : ℝ)) l (𝓝 a) := by
  have hz' : Tendsto (fun i => ((S i).card : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hz
  have hlow := hlim.sub ((tendsto_const_nhds (x := Real.log 2)).div_atTop hz')
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlim ?_ ?_
  · filter_upwards [hd] with i hi
    have h1 : 1 ≤ (dimD (S i) G : ℝ) := by exact_mod_cast (show 1 ≤ dimD (S i) G from hi)
    have h2 : 0 < (dimD (S i) G : ℝ) := Nat.cast_pos.mpr hi
    have h : 1 + (dimD (S i) G : ℝ) ≤ 2 * (dimD (S i) G : ℝ) := by
      rw [two_mul]
      exact add_le_add_right h1 _
    have he := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by norm_num) h2.ne', add_comm (Real.log 2)] at he
    rw [logRate, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr he) (by positivity)
  · filter_upwards [hd] with i hi
    exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hi)
      (le_add_of_nonneg_left (by norm_num))) (by positivity)

theorem spoked_card_tendsto (k : ℕ → ℕ) :
    Tendsto (fun r => (spoked r (k r)).card) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro r
  change r ≤ (spoked r (k r)).card
  rw [spoked_card, Nat.mul_add, Nat.mul_one]
  omega

theorem spoked_dim_pos {r k : ℕ} {G : Finset Sym}
    (H : PointGroup (spoked r k) G) (hr : 1 ≤ r) :
    0 < dimD (spoked r k) G := by
  have h := dimD_ge_overlap H (spoked_zero r k) (spoked_e r k hr) (by decide)
  exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h)

theorem spoked_log_of_logRate {k : ℕ → ℕ} {G : Finset Sym} {a : ℝ}
    (hG : ∀ᶠ r in atTop, PointGroup (spoked r (k r)) G)
    (hlim : Tendsto (fun r => logRate (spoked r (k r)) G) atTop (𝓝 a)) :
    Tendsto (fun r => Real.log (dimD (spoked r (k r)) G : ℝ) /
      ((spoked r (k r)).card : ℝ)) atTop (𝓝 a) := by
  refine log_of_logRate (spoked_card_tendsto k) ?_ hlim
  filter_upwards [hG, eventually_ge_atTop (1 : ℕ)] with r hg hr
  exact spoked_dim_pos hg hr

end LEL
