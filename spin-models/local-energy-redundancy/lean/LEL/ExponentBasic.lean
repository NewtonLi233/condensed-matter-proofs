import LEL.Growth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Growth exponents from translation overlaps

The logarithm is taken after adding one to the displacement dimension,
so the same expression is valid for patches that have no gauge freedom.
The lower estimate loses a fixed number of sites and a group-size factor.
The upper estimate loses only a polynomial factor in the patch size.
-/

noncomputable section
namespace LEL
open Filter Topology Finset

abbrev logRate (S : Patch) (G : Finset Sym) : ℝ :=
  Real.log (1 + (dimD S G : ℝ)) / (S.card : ℝ)

theorem logRate_nonneg (S : Patch) (G : Finset Sym) : 0 ≤ logRate S G :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

namespace RateBounds

def lower (z g m c : ℕ) : ℝ :=
  ((m : ℝ) / z) * Real.log 2 - Real.log ((g : ℝ) * 2 ^ c) / z

def upper (z m : ℕ) : ℝ :=
  2 * (Real.log (z : ℝ) / z) + ((m : ℝ) / z) * Real.log 2 + Real.log 2 / z

theorem lower_le {S : Patch} {G : Finset Sym} {m c : ℕ}
    (hg : 0 < G.card) (hd : 2 ^ (m - c) ≤ (dimD S G + 1) * G.card) :
    lower S.card G.card m c ≤ logRate S G := by
  have hp : 2 ^ m ≤ (1 + dimD S G) * (G.card * 2 ^ c) := by
    calc
      _ ≤ (2 : ℕ) ^ (m - c + c) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (m - c) * 2 ^ c := pow_add _ _ _
      _ ≤ (dimD S G + 1) * G.card * 2 ^ c := Nat.mul_le_mul_right _ hd
      _ = _ := by rw [Nat.add_comm (dimD S G) 1, Nat.mul_assoc]
  have hl : Real.log ((2 : ℝ) ^ m) ≤
      Real.log ((1 + (dimD S G : ℝ)) * ((G.card : ℝ) * 2 ^ c)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hp)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hl
  rw [lower, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hl) (by positivity)

theorem le_upper {S : Patch} {G : Finset Sym} {m : ℕ} (hz : 0 < S.card)
    (hd : dimD S G ≤ S.card ^ 2 * 2 ^ m) : logRate S G ≤ upper S.card m := by
  have hpos : 1 ≤ S.card ^ 2 * 2 ^ m := Nat.mul_pos (pow_pos hz _) (by positivity)
  have hp : 1 + dimD S G ≤ S.card ^ 2 * 2 ^ (m+1) := by
    rw [pow_succ (2 : ℕ) m, ← Nat.mul_assoc]
    omega
  have hl : Real.log (1 + (dimD S G : ℝ)) ≤
      Real.log ((S.card : ℝ) ^ 2 * 2 ^ (m+1)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hp)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  refine (div_le_div_of_nonneg_right hl (Nat.cast_nonneg S.card)).trans_eq ?_
  unfold upper
  push_cast
  ring

variable {ι : Type*} {l : Filter ι} {z m : ι → ℕ} {ρ : ℝ}

theorem lower_limit (g c : ℕ) (hz : Tendsto z l atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / z i) l (𝓝 ρ)) :
    Tendsto (fun i => lower (z i) g (m i) c) l (𝓝 (ρ * Real.log 2)) := by
  have hz' : Tendsto (fun i => (z i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hz
  have h0 := (tendsto_const_nhds (x := Real.log ((g : ℝ) * 2 ^ c))).div_atTop hz'
  simpa only [sub_zero] using (hm.mul_const (Real.log 2)).sub h0

theorem upper_limit (hz : Tendsto z l atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / z i) l (𝓝 ρ)) :
    Tendsto (fun i => upper (z i) (m i)) l (𝓝 (ρ * Real.log 2)) := by
  have hz' : Tendsto (fun i => (z i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hz
  have h0 := (tendsto_const_nhds (x := Real.log 2)).div_atTop hz'
  have hl : Tendsto (fun i => Real.log (z i : ℝ) / z i) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hz'
  simpa only [mul_zero, zero_add, add_zero] using
    ((hl.const_mul 2).add (hm.mul_const (Real.log 2))).add h0

theorem card_ratio_one (hz : Tendsto z l atTop) :
    Tendsto (fun i => (z i : ℝ) / z i) l (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz.eventually_gt_atTop 0] with i hi
  exact (div_self (by positivity : (z i : ℝ) ≠ 0)).symm

end RateBounds

open RateBounds

variable {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym}

/-- The same limiting fraction of sites gives the same growth exponent
    even when the minimizing and maximizing estimates use different bounds. -/
theorem log_rate_squeeze {m M : ι → ℕ} {c : ℕ} {ρ : ℝ}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / (S i).card) l (𝓝 ρ))
    (hM : Tendsto (fun i => (M i : ℝ) / (S i).card) l (𝓝 ρ))
    (hlo : ∀ᶠ i in l, 0 < G.card ∧ 2 ^ (m i - c) ≤ (dimD (S i) G + 1) * G.card)
    (hhi : ∀ᶠ i in l, dimD (S i) G ≤ (S i).card ^ 2 * 2 ^ M i) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (ρ * Real.log 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lower_limit G.card c hz hm) (upper_limit hz hM) ?_ ?_
  · filter_upwards [hlo] with i h
    exact lower_le h.1 h.2
  · filter_upwards [hz.eventually_gt_atTop 0, hhi] with i hi h
    exact le_upper hi h

/-- An upper estimate alone suffices for a vanishing exponent. -/
theorem log_rate_zero {M : ι → ℕ}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / (S i).card) l (𝓝 0))
    (hhi : ∀ᶠ i in l, dimD (S i) G ≤ (S i).card ^ 2 * 2 ^ M i) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 0) := by
  have hup := upper_limit hz hM
  rw [zero_mul] at hup
  refine squeeze_zero' (Eventually.of_forall fun i => logRate_nonneg (S i) G) ?_ hup
  filter_upwards [hz.eventually_gt_atTop 0, hhi] with i hi h
  exact le_upper hi h

/-- If one admissible bond and a uniform overlap bound have the same
    limiting density `ρ`, then the displacement exponent is `ρ log 2`.
    The bond direction may vary with the patch. -/
theorem overlap_log_rate {v : ι → Site} {M : ι → ℕ} {ρ : ℝ}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ 0 ∈ S i ∧ v i ∈ S i ∧ v i ≠ 0)
    (hv : Tendsto (fun i => ((overlap (S i) (v i)).card : ℝ) / (S i).card) l (𝓝 ρ))
    (hmax : ∀ᶠ i in l, ∀ u : Site, u ≠ 0 → (overlap (S i) u).card ≤ M i)
    (hM : Tendsto (fun i => (M i : ℝ) / (S i).card) l (𝓝 ρ)) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (ρ * Real.log 2)) := by
  refine log_rate_squeeze (c := 2) hz hv hM ?_ ?_
  · filter_upwards [h] with i hi
    obtain ⟨H, h0, hu, hn⟩ := hi
    exact ⟨card_pos.mpr ⟨_, H.one⟩,
      (dimD_ge_overlap H h0 hu hn).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  · filter_upwards [hmax] with i hi
    exact dimD_le_overlap _ _ _ hi

/-- A single asymptotically full overlap through the center suffices. -/
theorem full_overlap_log_rate {v : ι → Site}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ 0 ∈ S i ∧ v i ∈ S i ∧ v i ≠ 0)
    (hv : Tendsto (fun i => ((overlap (S i) (v i)).card : ℝ) / (S i).card) l (𝓝 1)) :
    Tendsto (fun i => logRate (S i) G) l (𝓝 (Real.log 2)) := by
  simpa only [one_mul] using overlap_log_rate hz h hv
    (Eventually.of_forall (fun _ _ _ => card_filter_le _ _)) (card_ratio_one hz)

end LEL
