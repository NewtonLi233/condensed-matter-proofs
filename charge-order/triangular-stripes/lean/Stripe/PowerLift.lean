import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-!
# Lifting a three-exponential support to all narrower temperatures

For r = (3/5)/t the three positive exponentials at t are the r-th
powers of the exponentials at 3/5. Convexity lifts the weighted mean.
Rounding r upwards costs at most a factor of two in the exponent.
-/
noncomputable section
namespace Stripe.PowerLift
open Real

def S (t d l : ℝ) := exp (-d/t) * ((99/100)*cosh (l/t)+1/100)

def n (t : ℝ) := ⌈(3/5 : ℝ)/t⌉₊

private def pair (t d l : ℝ) :=
  (1/2)*exp ((-d+l)/t) + (1/2)*exp ((-d-l)/t)

private theorem S_split (t d l : ℝ) :
    S t d l = (99/100)*pair t d l + (1/100)*exp (-d/t) := by
  rw [S,pair,cosh_eq,add_div (-d) l t,sub_div,exp_add,sub_eq_add_neg (-d/t),exp_add]
  ring

private theorem pair_pos (t d l : ℝ) : 0 < pair t d l := by
  unfold pair
  positivity

private theorem mean_rpow {r x y a b : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*x+b*y)^r ≤ a*x^r + b*y^r := by
  simpa only [smul_eq_mul] using (convexOn_rpow hr).2
    (show x ∈ Set.Ici (0:ℝ) from hx) (show y ∈ Set.Ici (0:ℝ) from hy) ha hb hab

private theorem scale_exp (t x : ℝ) :
    exp (x/(3/5)) ^ ((3/5)/t) = exp (x/t) := by
  rw [←Real.exp_mul,show x/(3/5)*((3/5)/t) = x/t by ring]

theorem jensen {t : ℝ} (hr : 1 ≤ (3/5)/t) (d l : ℝ) :
    S (3/5) d l ^ ((3/5)/t) ≤ S t d l := by
  have hp : pair (3/5) d l ^ ((3/5)/t) ≤ pair t d l := by
    rw [pair,pair]
    refine (mean_rpow hr (exp_pos _).le (exp_pos _).le
      (by norm_num) (by norm_num) (by norm_num)).trans_eq ?_
    rw [scale_exp,scale_exp]
  rw [S_split,S_split]
  refine (mean_rpow hr (pair_pos _ _ _).le (exp_pos _).le
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  rw [scale_exp]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl

theorem n_bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3/5) :
    (3/5)/t ≤ (n t:ℝ) ∧ (n t:ℝ) ≤ 2*((3/5)/t) := by
  have hr : 1 ≤ (3/5)/t := (one_le_div ht).mpr ht'
  unfold n
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hr)).le.trans (by linarith only [hr])⟩

theorem n_pos {t : ℝ} (ht : 0 < t) : 0 < n t := by
  exact Nat.ceil_pos.mpr (by positivity : 0 < (3/5 : ℝ)/t)

private theorem round_power {t P : ℝ} (ht : 0 < t) (ht' : t ≤ 3/5) (hp : 0 ≤ P) :
    P ^ n t ≤ (max P (P^2)) ^ ((3/5)/t) := by
  obtain ⟨hn,hu⟩ := n_bounds ht ht'
  have hr : 0 ≤ (3/5)/t := by positivity
  rw [←Real.rpow_natCast]
  rcases le_total P 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge' hp h hr hn).trans
      (Real.rpow_le_rpow hp (le_max_left _ _) hr)
  · refine (Real.rpow_le_rpow_of_exponent_le h hu).trans ?_
    rw [Real.rpow_mul hp,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) (le_max_right _ _) hr

private theorem reserve {t d : ℝ} (hr : 1 ≤ (3/5)/t) (hd' : d ≤ 4) (l : ℝ) :
    exp (-4/t) ≤ S (3/5) d l ^ ((3/5)/t-1) := by
  have he : exp (-4/(3/5)) ≤ S (3/5) d l := by
    refine (exp_le_exp.mpr (show -4/(3/5) ≤ -d/(3/5) by linarith only [hd'])).trans ?_
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith only [one_le_cosh (l/(3/5))])
  refine le_trans ?_ (Real.rpow_le_rpow (exp_pos _).le he (sub_nonneg.mpr hr))
  rw [←Real.exp_mul,exp_le_exp,
    show -4/(3/5) * ((3/5)/t-1) = (-4:ℝ)/t + 20/3 by ring]
  exact le_add_of_nonneg_right (by norm_num)

theorem lift {t d l P : ℝ} (ht : 0 < t) (ht' : t ≤ 3/5)
    (hd : 0 ≤ d) (hd' : d ≤ 4) (hp : 0 ≤ P)
    (hs : max P (P^2) + d/100 ≤ S (3/5) d l) :
    P ^ (n t) + exp (-4/t)*d/100 ≤ S t d l := by
  let r := (3/5)/t
  let M := max P (P^2)
  let A := S (3/5) d l
  have hr : 1 ≤ r := (one_le_div ht).mpr ht'
  have hm : 0 ≤ M := hp.trans (le_max_left _ _)
  have hm' : M ≤ A := (le_add_of_nonneg_right (by positivity : 0 ≤ d/100)).trans hs
  have ha : 0 < A := by
    unfold A
    rw [S_split]
    exact add_pos (mul_pos (by norm_num) (pair_pos _ _ _)) (by positivity)
  have hmain : P^(n t) ≤ M * A^(r-1) := by
    refine (round_power ht ht' hp).trans ?_
    have hpow : M^r = M * M^(r-1) := by
      rw [mul_comm,←Real.rpow_add_one' hm (by linarith : r-1+1 ≠ 0),sub_add_cancel]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm hm' (sub_nonneg.mpr hr)) hm
  have hres : exp (-4/t)*d/100 ≤ d/100 * A^(r-1) := by
    linarith only [mul_le_mul_of_nonneg_right (reserve hr hd' l) hd]
  refine (add_le_add hmain hres).trans ?_
  rw [←add_mul]
  refine (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg ha.le _)).trans ?_
  change A * A^(r-1) ≤ _
  rw [mul_comm,←Real.rpow_add_one ha.ne',sub_add_cancel]
  exact jensen hr d l

end Stripe.PowerLift
