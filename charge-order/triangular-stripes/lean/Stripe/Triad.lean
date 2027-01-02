import Stripe.TriadScalar

/-!
# Three-image lower bound in the reciprocal chamber

The side condition permits either a small displacement relative to the
orbit radius, or one of the three images moving strongly toward the probe.
-/

noncomputable section
namespace Stripe
open Real

namespace Triad

private theorem dominant {t d R p : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10)
    (hd' : d ≤ 5) (hR : 43/10 ≤ R) (hlarge : 9*R < 25*d) (hp : 2*d ≤ p) :
    3*(1+d/100) ≤ exp ((p-d)/t) := by
  have h : 7/5 ≤ (p-d)/t := by
    rw [le_div_iff₀ ht]
    linarith only [hR,hlarge,hp,ht']
  have he := (Real.quadratic_le_exp_of_nonneg
    (show (0:ℝ) ≤ 7/5 by norm_num)).trans (exp_le_exp.mpr h)
  linarith only [he,hd']

private theorem displacement {t d R p q r : ℝ} (ht : 0 < t) (ht' : t ≤ 11/10)
    (hd : 0 ≤ d) (hd' : d ≤ 5) (hR : 43/10 ≤ R) (hs : p+q+r = 0)
    (hs2 : p^2+q^2+r^2 = 6*R*d) (hc : 25*d ≤ 9*R) :
    3*(1+d/100) ≤ exp ((p-d)/t) + exp ((q-d)/t) + exp ((r-d)/t) := by
  have hr : 0 < R := by linarith
  let x := √(R*d)/t
  have hx : 0 ≤ x := by unfold x;positivity
  have hx2 : x^2 = R*d/t^2 := by
    unfold x
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have hs' : p/t+q/t+r/t=0 := by rw [←add_div,←add_div,hs,zero_div]
  have hs2' : (p/t)^2+(q/t)^2+(r/t)^2 = 6*x^2 := by
    rw [div_pow,div_pow,div_pow,←add_div,←add_div,hs2,hx2]
    ring
  have hd₁ : d ≤ 11/10*(d/t) := by
    rw [←mul_div_assoc,le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right ht' hd]
  have hd₂ : d/t ≤ 13/50*x^2 := by
    rw [hx2, ← mul_div_assoc]
    have hdt : d*t ≤ 13/50*(R*d) := by
      linarith only [mul_le_mul_of_nonneg_right ht' hd, mul_le_mul_of_nonneg_right hR hd,hd]
    rw [show d/t = d*t/t^2 by field_simp;ring]
    exact div_le_div_of_nonneg_right hdt (sq_nonneg _)
  have hd₃ : d/t ≤ 3/5*x := by
    have h0 : 0 ≤ √(R*d) := Real.sqrt_nonneg _
    have h1 : (√(R*d))^2 = R*d := Real.sq_sqrt (by positivity)
    have h2 : d ≤ 3/5*√(R*d) := by
      nlinarith only [mul_le_mul_of_nonneg_right hc hd,h0,hd,h1]
    unfold x
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 ht.le
  have h := (scalar hx hd hd' (div_nonneg hd ht.le) hd₁ hd₂ hd₃).trans
    (moment x _ _ _ hx hs' hs2')
  refine le_of_mul_le_mul_right (h.trans_eq ?_) (exp_pos (d/t))
  rw [add_mul,add_mul,←exp_add,←exp_add,←exp_add]
  simp only [← add_div,sub_add_cancel]

end Triad

theorem triad (t d R p q r : ℝ) (ht : 0 < t) (ht' : t ≤ 11/10)
    (hd : 0 ≤ d) (hd' : d ≤ 5) (hR : 43/10 ≤ R)
    (hs : p+q+r=0) (hs2 : p^2+q^2+r^2=6*R*d)
    (hc : 25*d ≤ 9*R ∨ 2*d ≤ p ∨ 2*d ≤ q ∨ 2*d ≤ r) :
    3*(1+d/100) ≤ Real.exp ((p-d)/t) + Real.exp ((q-d)/t) + Real.exp ((r-d)/t) := by
  rcases le_or_gt (25*d) (9*R) with h|h
  · exact Triad.displacement ht ht' hd hd' hR hs hs2 h
  rcases hc.resolve_left (not_le.mpr h) with hp|hq|hr
  · linarith only [Triad.dominant ht ht' hd' hR h hp,exp_pos ((q-d)/t),exp_pos ((r-d)/t)]
  · linarith only [Triad.dominant ht ht' hd' hR h hq,exp_pos ((p-d)/t),exp_pos ((r-d)/t)]
  · linarith only [Triad.dominant ht ht' hd' hR h hr,exp_pos ((p-d)/t),exp_pos ((q-d)/t)]

end Stripe

