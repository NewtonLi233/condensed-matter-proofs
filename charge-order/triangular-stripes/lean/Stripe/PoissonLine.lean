import Stripe.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.FieldSimp

/-! One-dimensional Poisson summation, with the phase measured in radians. -/
noncomputable section
namespace Stripe
open Real
namespace Poisson

def wave (t x : ℝ) (n : ℤ) : ℝ := exp (-(t/4) * (n:ℝ)^2) * cos ((n:ℝ)*x)
def peak (t x : ℝ) (n : ℤ) : ℝ := exp (-((x - 2*π*n)^2)/t)
def waves (t x : ℝ) : ℝ := ∑' n : ℤ, wave t x n
def peaks (t x : ℝ) : ℝ := ∑' n : ℤ, peak t x n
def scale (t : ℝ) : ℝ := 1 / ((t/(4*π)) ^ (1/2 : ℝ))

theorem scale_pos {t : ℝ} (ht : 0 < t) : 0 < scale t := by unfold scale; positivity

theorem wave_sum {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (wave t x) :=
  weighted_summable (zexp_summable (show 0 < t/4 by positivity)) (fun n => (n:ℝ)*x)

theorem peak_sum {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (peak t x) := by
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
    ((zexp_summable (show 0 < 2*π^2/t by positivity)).mul_left (exp (x^2/t)))
  intro n
  rw [peak,← exp_add,exp_le_exp]
  field_simp
  apply div_le_div_of_nonneg_right _ ht.le
  nlinarith [sq_nonneg (x - π * (n:ℝ))]

theorem peak_pos {t x : ℝ} (n : ℤ) : 0 < peak t x n := exp_pos _

theorem peaks_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < peaks t x :=
  (peak_sum ht x).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem waves_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    waves t x = scale t * peaks t x := by
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let a := t/(4*π)
  let b := ((x:ℂ)/(2*π))*Complex.I
  have ha : 0 < a := by unfold a; positivity
  let f : ℤ → ℂ := fun n => Complex.exp (((-(t/4)*(n:ℝ)^2 : ℝ) : ℂ) +
    (((n:ℝ)*x:ℝ):ℂ) * Complex.I)
  have hsum : Summable f := by
    refine Summable.of_norm_bounded _ (zexp_summable (show 0 < t/4 by positivity)) ?_
    intro n
    simp only [f,Complex.norm_exp,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,add_zero,le_refl]
  have id1 (n : ℤ) : Complex.exp (-(π:ℂ)*a*(n:ℂ)^2 + 2*π*b*n) = f n := by
    unfold f b a
    congr 1
    push_cast
    field_simp
    ring
  have id2 (n : ℤ) :
      Complex.exp (-(π:ℂ)/a*((n:ℂ)+Complex.I*b)^2) = (peak t x n : ℂ) := by
    unfold b a peak
    rw [Complex.ofReal_exp]
    congr 1
    rw [show Complex.I * ((x:ℂ) / (2 * π) * Complex.I) = -((x:ℂ) / (2*π)) by
      rw [← mul_assoc,mul_comm Complex.I,mul_assoc,Complex.I_mul_I,mul_neg_one]]
    push_cast
    field_simp
    ring
  have h := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by simpa using ha) b
  have hc : (scale t : ℂ) = 1 / (a:ℂ) ^ (1/2 : ℂ) := by
    change ((1/a^(1/2:ℝ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  simp only [id1,id2, ← hc, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at h
  have he := congrArg Complex.re h
  rw [Complex.re_tsum hsum,Complex.ofReal_re] at he
  refine Eq.trans ?_ he
  unfold waves
  apply tsum_congr
  intro n
  simp only [f,wave,Complex.exp_re,Complex.add_re,Complex.add_im,Complex.mul_I_re,
    Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]

end Poisson
end Stripe
