import Stripe.GateDouble
import Stripe.PoissonLine

/-!
# Parallel gates: Poisson summation and symmetric heat-kernel truncations

At fixed heat time both series converge absolutely. The alternating
real-space Coulomb image sum obtained after integrating over heat time
will instead be defined by the explicitly symmetric limit.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter Topology Finset
open Poisson

private theorem gate_scale {t d : ℝ} (hd : 0 < d) (ht : 0 < t) :
    powerWeight (1/2) t * scale (4*d^2*t) = 1/(d*t) := by
  have e : 4*d^2*t/(4*π) = d^2*t/π := by ring
  rw [powerWeight,scale,Real.Gamma_one_half_eq,show (1:ℝ)/2-1 = -(1/2) by ring,
    Real.rpow_neg ht.le,←Real.sqrt_eq_rpow,e,←Real.sqrt_eq_rpow,
    Real.sqrt_div (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]
  have hπ := Real.sqrt_pos_of_pos Real.pi_pos
  have h0 := Real.sqrt_pos_of_pos ht
  field_simp
  rw [show √t * √π * (d * √t) = √π * (d * (√t)^2) by ring, Real.sq_sqrt ht.le]

theorem doubleWeight_poisson {t d : ℝ} (hd : 0 < d) (ht : 0 < t) :
    doubleWeight d t = powerWeight (1/2) t * waves (4*d^2*t) π := by
  rw [waves_eq (by positivity),← mul_assoc,gate_scale hd ht]
  unfold doubleWeight peaks
  congr 1
  apply tsum_congr
  intro n
  unfold gateMode peak
  congr 1
  field_simp
  ring

def gatePulse (d t : ℝ) (n : ℕ) : ℝ := exp (-(d^2*t)*(n:ℝ)^2)

def gatePartial (d t : ℝ) (N : ℕ) : ℝ :=
  2 * (∑ n ∈ range (N+1), (-1 : ℝ)^n * gatePulse d t n) - 1

private theorem alternating_between (f : ℕ → ℝ)
    (h : ∀ n, 0 ≤ f n) (hd : Antitone f) (N : ℕ) :
    0 ≤ (∑ n ∈ range N, (-1:ℝ)^n*f n) ∧ (∑ n ∈ range N, (-1:ℝ)^n*f n) ≤ f 0 := by
  induction N generalizing f with
  | zero => simpa using (h 0)
  | succ N ih =>
    have h₁ := ih (fun n => f (n+1)) (fun _ => h _)
      (fun i j hij => hd (Nat.succ_le_succ hij))
    have h₂ := hd (show 0 ≤ (0:ℕ)+1 from Nat.zero_le _)
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    dsimp only at h₁
    constructor <;> linarith

theorem gatePartial_bound (d t : ℝ) (ht : 0 < t) (N : ℕ) : |gatePartial d t N| ≤ 1 := by
  have h (n : ℕ) : 0 ≤ gatePulse d t n := (exp_pos _).le
  have hd : Antitone (gatePulse d t) := by
    intro a b hab
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (Nat.cast_nonneg a)
      (Nat.cast_le.mpr hab) 2) (neg_nonpos.mpr (by positivity))
  have hu := alternating_between _ h hd (N+1)
  rw [show gatePulse d t 0 = 1 by simp [gatePulse]] at hu
  unfold gatePartial
  rw [abs_le]
  constructor <;> linarith

private theorem gate_wave_nat (d t : ℝ) (n : ℕ) :
    wave (4*d^2*t) π n = (-1 : ℝ)^n * gatePulse d t n := by
  have he : cos ((n:ℝ)*π) = (-1:ℝ)^n := by
    simpa only [zero_add,Real.cos_zero,mul_one] using Real.cos_add_nat_mul_pi 0 n
  rw [wave,Int.cast_natCast,he,gatePulse,show 4*d^2*t/4 = d^2*t by ring,mul_comm]

private theorem gate_wave_neg (d t : ℝ) (n : ℕ) :
    wave (4*d^2*t) π (-n) = (-1 : ℝ)^n * gatePulse d t n := by
  simp only [← gate_wave_nat,wave,Int.cast_neg,neg_sq,neg_mul,cos_neg]

theorem gatePartial_limit {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Tendsto (gatePartial d t) atTop (𝓝 (waves (4*d^2*t) π)) := by
  have hs := (wave_sum (show 0 < 4*d^2*t by positivity) π).hasSum.nat_add_neg
  have he : wave (4*d^2*t) π 0 = 1 := by simp [wave]
  simp only [gate_wave_nat,gate_wave_neg,he,← two_mul] at hs
  have hh := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const (1:ℝ)
  simp only [Function.comp_apply, ← Finset.mul_sum,add_sub_cancel_right] at hh
  exact hh

end Stripe

