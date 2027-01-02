import Stripe.GateKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Equality of the two-gate heat integral and the symmetric image sum

The method of images gives the central Coulomb term plus two copies of
each nonzero image. We prove convergence by dominating the heat kernel
before integration. This avoids any exchange of a conditionally convergent
infinite sum with a real integral.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter Topology Finset

def symmetricImages (d : ℝ) (w : Site) (N : ℕ) : ℝ :=
  2 * (∑ n ∈ range (N+1), (-1:ℝ)^n / √((Q w:ℝ)+d^2*(n:ℝ)^2)) -
      1/√(Q w:ℝ)

theorem symmetricImages_explicit (d : ℝ) (w : Site) (N : ℕ) :
    symmetricImages d w N = 1/√(Q w:ℝ) + 2 *
      ∑ n ∈ range N, (-1:ℝ)^(n+1) / √((Q w:ℝ)+d^2*((n:ℝ)+1)^2) := by
  rw [symmetricImages,sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one, Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero,pow_zero]
  ring

namespace Images

def base (w : Site) (t : ℝ) : ℝ := powerWeight (1/2) t * gauss t w

def heat (d : ℝ) (w : Site) (n : ℕ) (t : ℝ) : ℝ :=
  (-1:ℝ)^n * (powerWeight (1/2) t * exp (-t*((Q w:ℝ) + d^2*(n:ℝ)^2)))

def approx (d : ℝ) (w : Site) (N : ℕ) (t : ℝ) : ℝ :=
  2 * (∑ n ∈ range (N+1), heat d w n t) - base w t

theorem approx_eq (d : ℝ) (w : Site) (N : ℕ) (t : ℝ) :
    approx d w N t = base w t * gatePartial d t N := by
  have he (n : ℕ) : heat d w n t = base w t * ((-1:ℝ)^n * gatePulse d t n) := by
    rw [heat,base,gauss,gatePulse,
      show -t*((Q w:ℝ)+d^2*(n:ℝ)^2) =
        -t*(Q w:ℝ) + -(d^2*t)*(n:ℝ)^2 by ring,exp_add]
    ring
  simp only [approx,gatePartial,he,← Finset.mul_sum]
  ring

theorem base_integrable {w : Site} (hw : w ≠ 0) : IntegrableOn (base w) (Ioi 0) :=
  (power_offsite (by norm_num : (0:ℝ) < 1/2) w hw).1

theorem heat_integrable {w : Site} (hw : w ≠ 0) (d : ℝ) (n : ℕ) :
    IntegrableOn (heat d w n) (Ioi 0) := by
  have hr := lattice_Q_pos_real hw
  have hv : 0 < (Q w:ℝ)+d^2*(n:ℝ)^2 := by positivity
  exact Integrable.const_mul (power_integrable (by norm_num : (0:ℝ) < 1/2) hv) _

theorem heat_integral {w : Site} (hw : w ≠ 0) (d : ℝ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), heat d w n t) =
      (-1:ℝ)^n / √((Q w:ℝ)+d^2*(n:ℝ)^2) := by
  have hr := lattice_Q_pos_real hw
  have hv : 0 < (Q w:ℝ)+d^2*(n:ℝ)^2 := by positivity
  unfold heat
  rw [integral_const_mul,power_laplace (by norm_num) hv,
    Real.rpow_neg hv.le,Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv]

theorem base_integral {w : Site} (hw : w ≠ 0) :
    (∫ t in Ioi (0:ℝ), base w t) = 1/√(Q w:ℝ) := by
  have hr := lattice_Q_pos_real hw
  unfold base gauss
  rw [power_laplace (by norm_num) hr,Real.rpow_neg hr.le,Real.sqrt_eq_rpow]
  simp only [one_div]

theorem sum_integrable {w : Site} (hw : w ≠ 0) (d : ℝ) (N : ℕ) :
    IntegrableOn (fun t => ∑ n ∈ range (N+1), heat d w n t) (Ioi 0) :=
  integrable_finset_sum _ (fun n _ => heat_integrable hw d n)

theorem approx_integrable {w : Site} (hw : w ≠ 0) (d : ℝ) (N : ℕ) :
    IntegrableOn (approx d w N) (Ioi 0) :=
  Integrable.sub (Integrable.const_mul (sum_integrable hw d N) 2) (base_integrable hw)

theorem approx_integral {w : Site} (hw : w ≠ 0) (d : ℝ) (N : ℕ) :
    (∫ t in Ioi (0:ℝ), approx d w N t) = symmetricImages d w N := by
  unfold approx symmetricImages
  rw [integral_sub (Integrable.const_mul (sum_integrable hw d N) 2) (base_integrable hw),
    integral_const_mul, integral_finset_sum _ (fun n _ => heat_integrable hw d n),
    base_integral hw]
  simp_rw [heat_integral hw]

theorem approx_bound (d : ℝ) (w : Site) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖approx d w N t‖ ≤ base w t := by
  have hp : 0 < base w t :=
    mul_pos (powerWeight_pos (by norm_num) ht) (exp_pos _)
  rw [Real.norm_eq_abs,approx_eq,abs_mul,abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (gatePartial_bound d t ht N)

theorem approx_limit {d t : ℝ} (hd : 0 < d) (w : Site) (ht : 0 < t) :
    Tendsto (fun N => approx d w N t) atTop (𝓝 (doubleWeight d t * gauss t w)) := by
  simp only [approx_eq]
  rw [doubleWeight_poisson hd ht, mul_right_comm]
  exact (gatePartial_limit hd ht).const_mul (base w t)

end Images

/-- Symmetric partial sums, with the pair ±n counted twice, tend to the
positive normal-mode integral of the screened Coulomb interaction. -/
theorem doubleGate_images {d : ℝ} (hd : 0 < d) (w : Site) (hw : w ≠ 0) :
    Tendsto (symmetricImages d w) atTop (𝓝 (doubleGate d w)) := by
  have h := tendsto_integral_of_dominated_convergence (F := Images.approx d w)
    (f := fun t => doubleWeight d t * gauss t w)
    (μ := MeasureTheory.volume.restrict (Ioi (0:ℝ))) (Images.base w)
    (fun N => (Images.approx_integrable hw d N).aestronglyMeasurable)
    (Images.base_integrable hw)
    (fun N => ae_restrict_of_forall_mem measurableSet_Ioi
      (fun _ ht => Images.approx_bound d w N ht))
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht => Images.approx_limit hd w ht))
  rw [doubleGate,if_neg hw]
  simpa only [Images.approx_integral hw] using h

end Stripe

