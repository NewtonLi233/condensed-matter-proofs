import Stripe.ScalarAnalytic

/-!
# Three-exponential lower envelope at a hexagon corner

A zero-sum triple of fixed second moment has a lower exponential
envelope at the permutation of (x,x,−2x). Translate all three
coordinates by 2x to obtain nonnegative coefficients, and compare
the derivatives by the tangent inequality for the exponential.
-/
noncomputable section
namespace Stripe.Triad
open Real Set

private theorem exp_tangent (s x a : ℝ) (ha : 0 ≤ a) :
    a*exp (3*x*s)*(1+s*(a-3*x)) ≤ a*exp (a*s) := by
  rw [mul_assoc a,show a*s = 3*x*s + s*(a-3*x) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp _) (exp_pos _).le) ha

private theorem derivative_nonneg (s x u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h1 : u+v+w = 6*x) (h2 : u^2+v^2+w^2 = 18*x^2) :
    0 ≤ u*exp (u*s) + v*exp (v*s) + w*exp (w*s) - 6*x*exp (3*x*s) := by
  have he : u*exp (3*x*s)*(1+s*(u-3*x)) + v*exp (3*x*s)*(1+s*(v-3*x)) +
      w*exp (3*x*s)*(1+s*(w-3*x)) = 6*x*exp (3*x*s) := by
    calc
      _ = exp (3*x*s) * ((u+v+w) + s*((u^2+v^2+w^2) - 3*x*(u+v+w))) := by ring
      _ = _ := by rw [h1,h2];ring
  exact sub_nonneg.mpr (he.symm.le.trans (add_le_add
    (add_le_add (exp_tangent s x _ hu) (exp_tangent s x _ hv))
    (exp_tangent s x _ hw)))

private theorem shifted (x u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h1 : u+v+w = 6*x) (h2 : u^2+v^2+w^2 = 18*x^2) :
    1 + 2*exp (3*x) ≤ exp u + exp v + exp w := by
  let F (s : ℝ) := exp (u*s) + exp (v*s) + exp (w*s) - 2*exp (3*x*s)
  let D (s : ℝ) := u*exp (u*s) + v*exp (v*s) + w*exp (w*s) - 6*x*exp (3*x*s)
  have hd (s : ℝ) : HasDerivAt F (D s) s := by
    have h (a : ℝ) := ((hasDerivAt_id' s).const_mul a).exp
    have h' := (((h u).add (h v)).add (h w)).sub ((h (3*x)).const_mul 2)
    exact h'.congr_deriv (by unfold D;ring)
  have hc : ContinuousOn F (Ici 0) := fun s _ => (hd s).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) hc
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => derivative_nonneg s x u v w hu hv hw h1 h2)
  have he := hm (left_mem_Ici (a := (0:ℝ))) (mem_Ici.mpr zero_le_one) zero_le_one
  simp only [F,mul_zero,Real.exp_zero,mul_one] at he
  linarith only [he]

private theorem entry_lower (x a b c : ℝ) (hx : 0 ≤ x) (hs : a+b+c = 0)
    (hs2 : a^2+b^2+c^2 = 6*x^2) : 0 ≤ a+2*x := by
  have he : a = -(b+c) := by linarith
  have hz : a^2 = (b+c)^2 := by rw [he,neg_sq]
  have hb : a^2 ≤ 4*x^2 := by nlinarith only [hz,hs2,sq_nonneg (b-c)]
  nlinarith only [hb,hx]

/-- Exact lower envelope of an exponential sum for a zero-sum triple. -/
theorem moment (x p q r : ℝ) (hx : 0 ≤ x) (hs : p+q+r = 0)
    (hs2 : p^2+q^2+r^2 = 6*x^2) :
    exp (-2*x) + 2*exp x ≤ exp p + exp q + exp r := by
  have hp := entry_lower x p q r hx hs hs2
  have hq := entry_lower x q r p hx (by linarith) (by linarith)
  have hr := entry_lower x r p q hx (by linarith) (by linarith)
  have h1 : (p+2*x)+(q+2*x)+(r+2*x) = 6*x := by linarith
  have h2 : (p+2*x)^2+(q+2*x)^2+(r+2*x)^2 = 18*x^2 := by
    nlinarith only [hs2,congrArg (fun y => y*x) hs]
  have h := shifted x _ _ _ hp hq hr h1 h2
  rw [exp_add,exp_add,exp_add] at h
  refine le_of_mul_le_mul_right ?_ (exp_pos (2*x))
  rw [add_mul, mul_assoc (2:ℝ), ←exp_add,←exp_add]
  rw [show -2*x+2*x = 0 by ring,show x+2*x = 3*x by ring,exp_zero]
  linarith only [h]

end Stripe.Triad

