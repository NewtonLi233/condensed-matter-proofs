import Stripe.PoissonPair
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds

/-! Explicit tail estimate for the less populated reciprocal coset. -/
noncomputable section
namespace Stripe.Poisson
open Real

theorem geo_const :
    (∑' n : ℕ, (1/10 : ℝ)^n) = 10/9 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem exp200 : 200 < exp (27/5) := by
  have hx : (27/10:ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have h5 : (27/10:ℝ)^5 < exp 5 := by
    have he := pow_lt_pow_left₀ hx (by norm_num) (show (5:ℕ) ≠ 0 by decide)
    simpa only [exp_one_pow,Nat.cast_ofNat] using he
  rw [show (27/5 : ℝ) = 5 + 2/5 by norm_num,exp_add]
  have h2 := add_one_le_exp (2/5)
  exact lt_trans (by norm_num : (200:ℝ) < (27/10)^5 * (2/5+1))
    (mul_lt_mul_of_pos_of_nonneg' h5 h2 (by norm_num) (exp_pos _).le)

theorem ratio_small {u : ℝ} (hu : 0 < u) (hu' : u ≤ 33/10) :
    exp (-(4*π^2/u)) ≤ 1/10 := by
  have h : 27/5 ≤ 4*π^2/u := by
    rw [le_div_iff₀ hu]
    nlinarith [pi_gt_three]
  have he : 200 < exp (4*π^2/u) := exp200.trans_le (exp_le_exp.mpr h)
  rw [exp_neg, ← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

private theorem reflect_sum (f : ℤ → ℝ) (hf : Summable f)
    (hflip : ∀ n : ℕ, f (-(↑n + 1)) = f n) :
    (∑' n : ℤ, f n) = 2 * ∑' n : ℕ, f n := by
  have ha := hf.comp_injective (i := fun n : ℕ => (n:ℤ)) Nat.cast_injective
  have hb := hf.comp_injective (i := fun n : ℕ => -((n:ℤ)+1))
    (by intro a b e; simpa using e)
  rw [tsum_of_nat_of_neg_add_one (f := f) ha hb, two_mul]
  exact congrArg ((∑' n : ℕ, f n) + ·) (tsum_congr hflip)

private theorem symmetric_sum (f : ℤ → ℝ) (hf : Summable f)
    (hflip : ∀ n : ℕ, f (-(↑n + 1)) = f ((n:ℤ) + 1)) :
    (∑' n : ℤ, f n) = 2 * (∑' n : ℕ, f n) - f 0 := by
  have ha : Summable (fun n : ℕ => f n) :=
    hf.comp_injective (i := fun n : ℕ => (n:ℤ)) Nat.cast_injective
  have hb := hf.comp_injective (i := fun n : ℕ => -((n:ℤ)+1))
    (by intro a b e; simpa using e)
  have h1 := ha.tsum_eq_zero_add
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h1
  rw [tsum_of_nat_of_neg_add_one (f := f) ha hb,tsum_congr hflip]
  linarith only [h1]

theorem half_tsum {u : ℝ} (hu : 0 < u) :
    peaks u π = 2 * ∑' n : ℕ, peak u π (n+1) := by
  let f := fun n : ℤ => peak u π (n+1)
  have hs := peak_sum hu π
  have hf : Summable f := hs.comp_injective (Equiv.addRight 1).injective
  have he : (∑' n : ℤ, f n) = peaks u π := (Equiv.addRight 1).tsum_eq (peak u π)
  have hq (n : ℕ) : f (-(↑n + 1)) = f n := by
    simp only [f,peak,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast]
    congr 1
    ring
  exact he.symm.trans (reflect_sum f hf hq)

theorem half_bounds {u : ℝ} (hu : 0 < u) (hu' : u ≤ 33/10) :
    2 * exp (-π^2/u) ≤ peaks u π ∧ peaks u π ≤ (5/2) * exp (-π^2/u) := by
  rw [half_tsum hu]
  have hs : Summable (fun n : ℕ => peak u π (n+1)) :=
    (peak_sum hu π).comp_injective (i := fun n : ℕ => (n:ℤ)+1) (by intro a b e; simpa using e)
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have he := hs.le_tsum 0 (fun _ _ => (peak_pos _).le)
    simpa [peak, show π - 2 * π = -π by ring] using he
  · have hp (n : ℕ) : peak u π (n+1) ≤ exp (-π^2/u) * (1/10)^n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exp_pos _).le (ratio_small hu hu') n) (exp_pos _).le)
      rw [peak,← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      rw [← neg_div, ← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ hu.le
      nlinarith [sq_nonneg (π * (n:ℝ))]
    have ha := hs.tsum_le_tsum hp
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)).mul_left _)
    rw [tsum_mul_left,geo_const] at ha
    linarith only [ha,exp_pos (-π^2/u)]

theorem row_upper {u : ℝ} (hu : 0 < u) (hu' : u ≤ 33/10) : peaks u 0 ≤ 4/3 := by
  have hs := peak_sum hu 0
  have ha : Summable (fun n : ℕ => peak u 0 n) :=
    hs.comp_injective (i := fun n : ℕ => (n:ℤ)) (by intro a b e; simpa using e)
  have hq (n : ℕ) : peak u 0 (-(↑n+1)) = peak u 0 (n+1) := by simp [peak]; ring
  have hp (n : ℕ) : peak u 0 n ≤ (1/10)^n := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (ratio_small hu hu') n)
    rw [peak,← exp_nat_mul,exp_le_exp]
    push_cast
    rw [← neg_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hu.le
    have hx : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Int.le_self_sq (n:ℤ)
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg π)]
  have hh := ha.tsum_le_tsum hp (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [geo_const] at hh
  have h0 : peak u 0 0 = 1 := by simp [peak]
  unfold peaks
  rw [symmetric_sum _ hs hq,h0]
  linarith only [hh]

def mainWeight (t : ℝ) : ℝ := peaks (3*t) π * peaks t 0
def otherWeight (t : ℝ) : ℝ := peaks (3*t) 0 * peaks t π

theorem weight_gap {t : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10) :
    otherWeight t < mainWeight t / 100 := by
  have h3 : 0 < 3*t := by positivity
  have hx : exp (-π^2/t) * 200 < exp (-π^2/(3*t)) := by
    refine (mul_lt_mul_of_pos_left exp200 (exp_pos _)).trans_le ?_
    rw [← exp_add,exp_le_exp, ← le_sub_iff_add_le']
    rw [show -π^2/(3*t) - -π^2/t = (2*π^2)/(3*t) by ring, le_div_iff₀ h3]
    nlinarith [pi_gt_three]
  have h1 := mul_le_mul (row_upper h3 (by linarith)) (half_bounds ht (by linarith)).2
    (peaks_pos ht π).le (by norm_num)
  have h2 := mul_le_mul (half_bounds h3 (by linarith)).1 (row_zero_pos ht)
    (by norm_num) (peaks_pos h3 π).le
  unfold otherWeight mainWeight
  linarith only [h1,h2,hx,exp_pos (-π^2/t)]

end Stripe.Poisson
