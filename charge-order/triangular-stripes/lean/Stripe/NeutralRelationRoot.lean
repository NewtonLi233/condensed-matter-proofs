import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniqueness of the nonzero energy crossing

For positive u, the sign test is 3·4^u+1−4·3^u. Once it is
nonnegative, strict convexity of the larger power raises it strictly
above zero at every larger u.
-/
noncomputable section
namespace Stripe.NeutralRelation
open Real Set

def test (u : ℝ) := 3*(4:ℝ)^u + 1 - 4*(3:ℝ)^u

theorem test_above {u v : ℝ} (hu : 0 < u) (huv : u < v) (h : 0 ≤ test u) : 0 < test v := by
  have hp : 1 < v/u := (one_lt_div hu).mpr huv
  have h4 : 1 < (4:ℝ)^u := Real.one_lt_rpow (by norm_num) hu
  have hi := (strictConvexOn_rpow hp).2 (show (1:ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one)
    (show (4:ℝ)^u ∈ Ici 0 from mem_Ici.mpr (zero_le_one.trans h4.le)) h4.ne
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<3/4) (by norm_num)
  simp only [smul_eq_mul,mul_one,Real.one_rpow] at hi
  have ha : ((3:ℝ)^u)^(v/u) ≤ (1/4 + 3/4 * (4:ℝ)^u)^(v/u) := by
    unfold test at h
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have he := ha.trans_lt hi
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤3),←Real.rpow_mul (by norm_num : (0:ℝ)≤4),
    mul_div_cancel₀ _ hu.ne'] at he
  unfold test
  linarith only [he]

theorem test_third : test (1/3) < 0 := by
  have he (v : ℝ) (hv : 0 ≤ v) : (v^((1:ℝ)/3))^3 = v := by
    rw [← Real.rpow_mul_natCast hv]
    norm_num
  have h3 : (1442:ℝ)/1000 < (3:ℝ)^((1:ℝ)/3) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [he 3 (by norm_num)]
    norm_num
  have h4 : (4:ℝ)^((1:ℝ)/3) < (1588:ℝ)/1000 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [he 4 (by norm_num)]
    norm_num
  unfold test
  linarith only [h3,h4]

theorem test_half : 0 < test (1/2) := by
  unfold test
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
  have h3 : √3 < 7/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have h4 : √4 = (2:ℝ) := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg 4]
  linarith only [h3,h4]

theorem root_exists : ∃ u : ℝ, 1/3 < u ∧ u < 1/2 ∧ test u = 0 := by
  have hc : Continuous test := by
    unfold test
    fun_prop (disch := norm_num)
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/3 ≤ 1/2)
    hc.continuousOn (show (0:ℝ) ∈ Ioo (test (1/3)) (test (1/2)) from ⟨test_third,test_half⟩)
  exact ⟨u,hu.1,hu.2,he⟩

def root := Classical.choose root_exists

theorem root_spec : 1/3 < root ∧ root < 1/2 ∧ test root = 0 := Classical.choose_spec root_exists

theorem root_pos : 0 < root := lt_trans (by norm_num) root_spec.1

theorem test_neg {u : ℝ} (hu : 0 < u) (hh : u < root) : test u < 0 := by
  exact lt_of_not_ge (fun h => root_spec.2.2.not_gt (test_above hu hh h))

theorem test_pos {u : ℝ} (hh : root < u) : 0 < test u :=
  test_above root_pos hh root_spec.2.2.ge

theorem root_unique {u : ℝ} (hu : 0 < u) : test u = 0 ↔ u = root := by
  constructor
  · intro he
    rcases lt_trichotomy u root with h|h|h
    · exact (he.not_lt (test_neg hu h)).elim
    · exact h
    · exact (he.not_gt (test_pos h)).elim
  · rintro rfl
    exact root_spec.2.2

end Stripe.NeutralRelation
