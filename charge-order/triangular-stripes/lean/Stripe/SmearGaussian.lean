import Stripe.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian projection in the physical plane

The probability density ρₕ(z) = exp(-|z|²/h)/(πh) has second moment h.
The argument of the lattice Gaussian is the squared norm after the
60-degree lattice coordinates are embedded into the Cartesian plane.
-/

noncomputable section
namespace Stripe.Smear
open Real MeasureTheory

def normSq (z : ℝ × ℝ) := z.1 ^ 2 + z.2 ^ 2

def cartesian (w : Site) : ℝ × ℝ :=
  ((w.1:ℝ) + (w.2:ℝ) / 2, √3 * (w.2:ℝ) / 2)

def relativeDensity (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 / (π*h) * exp (-normSq z / h)

def width (h t : ℝ) : ℝ := t / (1 + h*t)

def project (h t : ℝ) (w : Site) : ℝ :=
  ∫ z : ℝ × ℝ, relativeDensity h z * exp (-t * normSq (cartesian w - z))

theorem cartesian_sq (w : Site) : normSq (cartesian w) = (Q w:ℝ) := by
  rw [q_cast,normSq,cartesian]
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem width_pos {h t : ℝ} (hh : 0 < h) (ht : 0 < t) : 0 < width h t :=
  div_pos ht (by positivity)

theorem width_measurable (h : ℝ) : Measurable (width h) :=
  measurable_id.div (measurable_const.add (measurable_const.mul measurable_id))

private def line (h t x u : ℝ) := exp (-u^2 / h) * exp (-t * (x-u)^2)

private theorem line_integral {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (x : ℝ) :
    (∫ u, line h t x u) = exp (-width h t * x^2) * √(π / ((1+h*t)/h)) := by
  have hd : 0 < 1+h*t := by positivity
  have he (u : ℝ) : line h t x u = exp (-width h t * x^2) *
      exp (-((1+h*t)/h) * (u - h*t*x/(1+h*t))^2) := by
    rw [line, ← exp_add, ← exp_add, width]
    congr 1
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ => exp (-((1+h*t)/h) * u^2)),integral_gaussian]

theorem plane_projection {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (x : ℝ × ℝ) :
    (∫ z : ℝ × ℝ, relativeDensity h z * exp (-t * normSq (x - z))) =
      1 / (1+h*t) * exp (-width h t * normSq x) := by
  have he (z : ℝ × ℝ) : relativeDensity h z * exp (-t * normSq (x - z)) =
      1/(π*h) * (line h t x.1 z.1 * line h t x.2 z.2) := by
    simp only [relativeDensity,normSq,Prod.fst_sub,Prod.snd_sub,line,←exp_add,mul_assoc]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.volume_eq_prod,
      integral_prod_mul (line h t x.1) (line h t x.2),line_integral hh ht,line_integral hh ht]
  have hd : 0 < 1+h*t := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ π / ((1+h*t)/h) by positivity)
  rw [normSq,mul_add,exp_add,mul_mul_mul_comm (exp _),←pow_two,hs]
  field_simp

theorem projection {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (w : Site) :
    project h t w = 1 / (1+h*t) * gauss (width h t) w := by
  rw [project,plane_projection hh ht,cartesian_sq,gauss]

theorem projection_integrable {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (x : ℝ × ℝ) :
    Integrable (fun z : ℝ × ℝ => relativeDensity h z * exp (-t * normSq (x - z))) := by
  by_contra hn
  have hz := integral_undef hn
  rw [plane_projection hh ht] at hz
  exact (mul_pos (by positivity) (exp_pos _)).ne' hz

theorem density_normalized {h : ℝ} (hh : 0 < h) :
    (∫ z : ℝ × ℝ, relativeDensity h z) = 1 := by
  simpa only [width,neg_zero,zero_mul,exp_zero,mul_one,mul_zero,add_zero,div_one]
    using plane_projection hh (le_refl 0) 0

theorem density_convolution {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (x : ℝ × ℝ) :
    (∫ z : ℝ × ℝ, relativeDensity h z * relativeDensity g (x - z)) =
      relativeDensity (h+g) x := by
  have he (z : ℝ × ℝ) : relativeDensity h z * relativeDensity g (x-z) =
      1/(π*g) * (relativeDensity h z * exp (-(1/g) * normSq (x-z))) := by
    unfold relativeDensity
    rw [show -normSq (x-z)/g = -(1/g) * normSq (x-z) by ring]
    ring
  simp_rw [he]
  have hhg : 0 < 1+h*(1/g) := by positivity
  rw [integral_const_mul,plane_projection hh (by positivity),←mul_assoc,relativeDensity,
    width,show -(1/g/(1+h*(1/g)))*normSq x = -normSq x/(h+g) by field_simp; left; ring]
  congr 1
  field_simp
  ring

end Stripe.Smear
