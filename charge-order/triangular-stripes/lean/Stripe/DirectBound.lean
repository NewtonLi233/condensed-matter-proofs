import Stripe.DirectDefs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# First-order and second-order controls for the shell polynomials

Bound z w b c d M packages estimates for a value w at z, a real value b
at -1, and the linear coefficient c in the real direction. It is
stable under multiplication with addition of the degree parameter d.
The real part has a quadratic error. No multivariate Taylor theorem is needed.
-/
noncomputable section
namespace Stripe.Direct
open scoped ComplexConjugate

structure Bound (z w : ℂ) (b c d M : ℝ) : Prop where
  degree : 0 ≤ d
  mass : 0 ≤ M
  value : ‖w‖ ≤ M
  base : |b| ≤ M
  slope : |c| ≤ d*M/3
  lip : ‖w - b‖ ≤ d*M/3 * ‖z+1‖
  err : |w.re - b - c*(z.re+1)| ≤ d^2*M/18 * ‖z+1‖^2

namespace Bound
variable {z w v : ℂ} {b c d M u f e N : ℝ}

theorem weaken (h : Bound z w b c d M) (de : d ≤ e) (mn : M ≤ N) :
    Bound z w b c e N := by
  have hd := h.degree
  have he := hd.trans de
  have hm := h.mass
  have hn := hm.trans mn
  refine ⟨he, hn, h.value.trans mn, h.base.trans mn, h.slope.trans ?_,
    h.lip.trans ?_, h.err.trans ?_⟩
  all_goals gcongr

theorem ofReal (z : ℂ) (a : ℝ) : Bound z a a 0 0 |a| := by
  constructor <;> simp

theorem arg (h : ‖z‖ ≤ 3) : Bound z z (-1) 1 1 3 := by
  constructor
  · norm_num
  · norm_num
  · exact h
  · norm_num
  · norm_num
  · norm_num
  · rw [show z.re - -1 - 1 * (z.re+1) = 0 by ring, abs_zero]
    positivity

theorem conjugate (h : Bound z w b c d M) : Bound z (conj w) b c d M := by
  refine ⟨h.degree, h.mass, by simpa only [Complex.norm_conj] using h.value,
    h.base, h.slope, ?_, by simpa only [Complex.conj_re] using h.err⟩
  have eq : conj w - (b:ℂ) = conj (w-b) := by simp
  rw [eq, Complex.norm_conj]
  exact h.lip

theorem neg (h : Bound z w b c d M) : Bound z (-w) (-b) (-c) d M := by
  refine ⟨h.degree, h.mass, by simpa using h.value, by simpa using h.base,
    by simpa using h.slope, ?_, ?_⟩
  · rw [Complex.ofReal_neg,show -w - -(b:ℂ) = -(w-b) by ring, norm_neg]
    exact h.lip
  · rw [Complex.neg_re, show -w.re - -b - -c*(z.re+1) =
      -(w.re - b - c*(z.re+1)) by ring, abs_neg]
    exact h.err

theorem add (h : Bound z w b c d M) (k : Bound z v u f d N) :
    Bound z (w+v) (b+u) (c+f) d (M+N) := by
  refine ⟨h.degree, add_nonneg h.mass k.mass,
    (norm_add_le _ _).trans (add_le_add h.value k.value),
    (abs_add_le _ _).trans (add_le_add h.base k.base),?_,?_,?_⟩
  · exact ((abs_add_le _ _).trans (add_le_add h.slope k.slope)).trans_eq (by ring)
  · rw [Complex.ofReal_add, show w+v-((b:ℂ)+u) = (w-b)+(v-u) by ring]
    exact ((norm_add_le _ _).trans (add_le_add h.lip k.lip)).trans_eq (by ring)
  · rw [Complex.add_re, show w.re+v.re-(b+u)-(c+f)*(z.re+1) =
      (w.re-b-c*(z.re+1)) + (v.re-u-f*(z.re+1)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add h.err k.err)).trans_eq (by ring)

theorem sub (h : Bound z w b c d M) (k : Bound z v u f d N) :
    Bound z (w-v) (b-u) (c-f) d (M+N) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem joint_err (h : Bound z w b c d M) (k : Bound z v u f e N) :
    |((w-b)*(v-u)).re| ≤ d*M/3 * ‖z+1‖ * (e*N/3 * ‖z+1‖) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul h.lip k.lip (norm_nonneg _) (le_trans (norm_nonneg _) h.lip)

theorem mul (h : Bound z w b c d M) (k : Bound z v u f e N) :
    Bound z (w*v) (b*u) (c*u+b*f) (d+e) (M*N) := by
  have hm := h.mass
  have hn := k.mass
  have hd := h.degree
  have he := k.degree
  refine ⟨add_nonneg hd he,mul_nonneg hm hn,?_,?_,?_,?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul h.value k.value (norm_nonneg _) hm
  · rw [abs_mul]
    exact mul_le_mul h.base k.base (abs_nonneg _) hm
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h.slope k.base (abs_nonneg _) (by positivity))
      (mul_le_mul h.base k.slope (abs_nonneg _) hm)).trans_eq (by ring)
  · rw [Complex.ofReal_mul, show w*v-(b:ℂ)*u = (w-b)*v + (b:ℂ)*(v-u) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul h.lip k.value (norm_nonneg _) (by positivity))
      (mul_le_mul h.base k.lip (norm_nonneg _) hm)).trans_eq (by ring)
  · have split : (w*v).re - b*u - (c*u+b*f)*(z.re+1) =
        ((w-b)*(v-u)).re + (w.re-b-c*(z.re+1))*u + b*(v.re-u-f*(z.re+1)) := by
      simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (add_le_add (h.joint_err k)
        (mul_le_mul h.err k.base (abs_nonneg _) (by positivity)))
      (mul_le_mul h.base k.err (abs_nonneg _) hm)).trans_eq (by ring)

end Bound
end Stripe.Direct
