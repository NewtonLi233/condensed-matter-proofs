import LEL.Formula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp growth in the patch size

Let m = 3r² + r count horizontal edges, n = 3r² count triangles of a
specified orientation, and z = 3r(r+1)+1 count sites. The two leading
terms are proportional to 2^m and 2^n, respectively. The other terms
come from nontrivial symmetries and are negligible even at scale 2^n.

These lemmas take the exact integer numerator identities as input. No
positivity assumption on the dimensions at small radii is needed.
-/

namespace LEL
open Filter Topology

private theorem half_power :
    Tendsto (fun r : ℕ => ((1:ℝ)/2)^r) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem negligible (e : ℕ → ℕ)
    (he : ∀ r, e r ≤ (3*r*r+r+2*r)/2) :
    Tendsto (fun r => (2:ℝ)^(e r) / 2^(3*r*r)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun r => by positivity)) ?_ half_power
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  have hbound : e r + r ≤ 3*r*r := by
    have h := he r
    have hmul := Nat.mul_le_mul_right r hr
    rw [Nat.mul_assoc] at h ⊢
    omega
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
  exact pow_le_pow_right₀ (by norm_num) hbound

private theorem rotation_numerator :
    Tendsto (fun r => ((closedC r : ℝ) - 3 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2)) := by
  have hhalf := negligible (fun r => (3*r*r+r)/2) (fun r => by dsimp only; omega)
  have hsquare := negligible (fun r => r*r) (fun r => by dsimp only; rw [Nat.mul_assoc]; omega)
  have hconstant := negligible (fun _ => 0) (fun _ => Nat.zero_le _)
  have ht := (((hhalf.const_mul (-3)).sub (hsquare.const_mul 4)).add
    (hconstant.const_mul 6)).sub_const 2
  simp only [mul_zero, sub_zero, add_zero, zero_sub] at ht
  refine ht.congr ?_
  intro r
  simp only [closedC, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
    pow_zero]
  field_simp
  ring

private theorem dihedral_numerator :
    Tendsto (fun r => ((closedD r : ℝ) - 3 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2)) := by
  have hhalf := negligible (fun r => (3*r*r+r)/2) (fun r => by dsimp only; omega)
  have haxis := negligible (fun r => (3*r*r+r+2*r)/2) (fun _ => Nat.le_refl _)
  have hnormal := negligible (fun r => (3*r*r+r+2*((r+1)/2))/2) (fun r => by dsimp only; omega)
  have hsquare := negligible (fun r => r*r) (fun r => by dsimp only; rw [Nat.mul_assoc]; omega)
  have ht := ((((hhalf.const_mul 3).add (haxis.const_mul 3)).sub
    (hnormal.const_mul 3)).sub (hsquare.const_mul 4)).sub_const 2
  simp only [mul_zero, sub_zero, add_zero, zero_sub] at ht
  refine ht.congr ?_
  intro r
  simp only [closedD, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
  field_simp
  ring

private theorem normalize_second (d : ℕ → ℕ) (F : ℕ → ℤ) (k : ℤ) (hk : (k : ℝ) ≠ 0)
    (h : ∀ r, k * (d r : ℤ) = F r)
    (hF : Tendsto (fun r => ((F r : ℝ) - 3 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2))) :
    Tendsto (fun r => ((d r : ℝ) - 3 / (k : ℝ) * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2 / (k : ℝ))) := by
  refine (hF.div_const (k : ℝ)).congr ?_
  intro r
  rw [← h r, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- The triangle-scale correction when mirror images remain distinct. -/
theorem closedC_second (d : ℕ → ℕ) (h : ∀ r, 6 * (d r : ℤ) = closedC r) :
    Tendsto (fun r => ((d r : ℝ) - 3/6 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2/6)) := by
  simpa only [Int.cast_ofNat] using
    normalize_second d closedC 6 (by norm_num) h rotation_numerator

/-- The triangle-scale correction when mirror images are identified. -/
theorem closedD_second (d : ℕ → ℕ) (h : ∀ r, 12 * (d r : ℤ) = closedD r) :
    Tendsto (fun r => ((d r : ℝ) - 3/12 * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 (-2/12)) := by
  simpa only [Int.cast_ofNat] using
    normalize_second d closedD 12 (by norm_num) h dihedral_numerator

private theorem ratio_of_second {d : ℕ → ℕ} {a b : ℝ}
    (h : Tendsto (fun r => ((d r : ℝ) - a * 2^(3*r*r+r)) / 2^(3*r*r))
      atTop (𝓝 b)) :
    Tendsto (fun r => (d r : ℝ) / 2^(3*r*r+r)) atTop (𝓝 a) := by
  have ht := (h.mul half_power).add_const a
  rw [mul_zero, zero_add] at ht
  refine ht.congr ?_
  intro r
  rw [pow_add, div_pow, one_pow]
  field_simp

/-- Leading coefficient for rotations. -/
theorem closedC_ratio (d : ℕ → ℕ) (h : ∀ r, 6 * (d r : ℤ) = closedC r) :
    Tendsto (fun r => (d r : ℝ) / 2^(3*r*r+r)) atTop (𝓝 (1/2)) := by
  have ht := ratio_of_second (closedC_second d h)
  rw [show (3:ℝ)/6 = 1/2 by norm_num] at ht
  exact ht

/-- Leading coefficient for rotations and reflections. -/
theorem closedD_ratio (d : ℕ → ℕ) (h : ∀ r, 12 * (d r : ℤ) = closedD r) :
    Tendsto (fun r => (d r : ℝ) / 2^(3*r*r+r)) atTop (𝓝 (1/4)) := by
  have ht := ratio_of_second (closedD_second d h)
  rw [show (3:ℝ)/12 = 1/4 by norm_num] at ht
  exact ht

private theorem site_limit :
    Tendsto (fun r : ℕ => ((3*r*(r+1)+1 : ℕ) : ℝ)) atTop atTop := by
  have h : Tendsto (fun r : ℕ => 3*r*(r+1)+1) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    apply Eventually.of_forall
    intro r
    change r ≤ 3*r*(r+1)+1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact tendsto_natCast_atTop_atTop.comp h

private theorem exponent_ratio :
    Tendsto (fun r : ℕ => ((3*r*r+r : ℕ) : ℝ) / ((3*r*(r+1)+1 : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hgap : Tendsto (fun r : ℕ => ((2*r+1 : ℕ) : ℝ) / ((3*r*(r+1)+1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (Eventually.of_forall (fun r => by positivity)) ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    change _ ≤ (r : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Nat.cast_mul, Nat.cast_le, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_assoc]
    omega
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hgap
  rw [sub_zero] at ht
  refine ht.congr ?_
  intro r
  have hz : 3*r*(r+1)+1 = (3*r*r+r) + (2*r+1) := by ring
  rw [hz, Nat.cast_add (3*r*r+r) (2*r+1)]
  field_simp

private theorem log_of_ratio {d : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun r => (d r : ℝ) / 2^(3*r*r+r)) atTop (𝓝 a)) :
    Tendsto (fun r => Real.log (d r : ℝ) / ((3*r*(r+1)+1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have ht := ((h.log ha.ne').div_atTop site_limit).add (exponent_ratio.mul_const (Real.log 2))
  rw [zero_add, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds ha)] with r hr
  rw [← mul_div_right_comm, ← add_div, ← Real.log_pow,
    ← Real.log_mul hr.ne' (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- Natural logarithmic growth per site for rotations. -/
theorem closedC_log (d : ℕ → ℕ) (h : ∀ r, 6 * (d r : ℤ) = closedC r) :
    Tendsto (fun r => Real.log (d r : ℝ) / ((3*r*(r+1)+1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) :=
  log_of_ratio (by norm_num) (closedC_ratio d h)

/-- Natural logarithmic growth per site for rotations and reflections. -/
theorem closedD_log (d : ℕ → ℕ) (h : ∀ r, 12 * (d r : ℤ) = closedD r) :
    Tendsto (fun r => Real.log (d r : ℝ) / ((3*r*(r+1)+1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) :=
  log_of_ratio (by norm_num) (closedD_ratio d h)

end LEL
