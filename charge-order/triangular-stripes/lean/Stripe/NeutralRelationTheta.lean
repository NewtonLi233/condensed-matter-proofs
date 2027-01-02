import Stripe.KOrbit

/-!
# Heat-kernel decimation at the M and K points

The characters project respectively onto twice the initial lattice and
onto the index-three triangular sublattice. Combining the two commuting
dilations cancels the zero mode before taking any Mellin integral.
-/
noncomputable section
namespace Stripe.NeutralRelation
open Real

private def dbl (z : Site) : Site := (2*z.1,2*z.2)

private theorem dbl_inj : Function.Injective dbl := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [dbl,Prod.mk.injEq] at h ⊢
  omega

private theorem doubled (z : Site) (t : ℝ) : gauss t (dbl z) = gauss (4*t) z := by
  simp only [gauss,q_cast,dbl,Int.cast_mul,Int.cast_ofNat]
  congr 1
  ring

private theorem parity (n : ℤ) : cos (n*π) = if n % 2 = 0 then 1 else -1 := by
  by_cases hn : n % 2 = 0
  · have hv : (n:ℝ) = ((n/2:ℤ):ℝ) * 2 := by exact_mod_cast (show n = n/2*2 by omega)
    rw [if_pos hn,hv,mul_assoc,cos_int_mul_two_pi]
  · have hv : (n:ℝ) = 1 + ((n/2:ℤ):ℝ) * 2 := by exact_mod_cast (show n = 1+n/2*2 by omega)
    rw [if_neg hn,hv,add_mul,one_mul,mul_assoc,cos_add_int_mul_two_pi,cos_pi]

private def four (t : ℝ) (w : Site) :=
  gauss t w * cos (phase w 0 0) + gauss t w * cos (phase w π 0) +
    gauss t w * cos (phase w 0 π) + gauss t w * cos (phase w π π)

private theorem four_proj (t : ℝ) (w : Site) : four t w =
    if w.1 % 2 = 0 ∧ w.2 % 2 = 0 then 4 * gauss t w else 0 := by
  simp only [four,phase,mul_zero,add_zero,zero_add,cos_zero,cos_add,sin_int_mul_pi,parity]
  split_ifs <;> first | ring1 | omega

theorem heat_M {t : ℝ} (ht : 0 < t) :
    theta t 0 0 + 3*theta t π 0 = 4*theta (4*t) 0 0 := by
  have hsub : Function.support (four t) ⊆ Set.range dbl := by
    intro w hw
    by_cases h : w.1 % 2 = 0 ∧ w.2 % 2 = 0
    · refine ⟨(w.1/2,w.2/2),?_⟩
      simp only [dbl,Prod.ext_iff]
      omega
    · exact absurd (by rw [four_proj,if_neg h] : four t w = 0) hw
  have hd (z : Site) : four t (dbl z) = 4 * (gauss (4*t) z * cos (phase z 0 0)) := by
    rw [four_proj,if_pos (by simp [dbl]),doubled]
    simp [phase]
  have hf : (∑' w, four t w) = 4 * theta (4*t) 0 0 := by
    rw [← dbl_inj.tsum_eq hsub]
    simp_rw [hd,tsum_mul_left]
    rfl
  have ha : theta t 0 π = theta t π 0 := (gauss_equalM t).1
  have hb : theta t π π = theta t π 0 := (gauss_equalM t).2
  rw [←hf]
  unfold four
  have h0 := theta_summable ht 0 0
  have h1 := theta_summable ht π 0
  have h2 := theta_summable ht 0 π
  have h3 := theta_summable ht π π
  rw [((h0.add h1).add h2).tsum_add h3,(h0.add h1).tsum_add h2,h0.tsum_add h1]
  change _ = theta t 0 0 + theta t π 0 + theta t 0 π + theta t π π
  rw [ha,hb]
  ring

private def three (t : ℝ) (w : Site) :=
  gauss t w * cos (phase w 0 0) + 2*(gauss t w * cos (phase w Kx Ky))

private theorem three_proj (t : ℝ) (w : Site) :
    three t w = if K.bad w then 3 * gauss t w else 0 := by
  rw [three,K.kcos,show phase w 0 0 = 0 by simp [phase],cos_zero]
  split <;> ring

theorem heat_K {t : ℝ} (ht : 0 < t) :
    theta t 0 0 + 2*theta t Kx Ky = 3*theta (3*t) 0 0 := by
  have hsub : Function.support (three t) ⊆ Set.range K.T := by
    intro w hw
    by_cases h : K.bad w
    · exact K.bad_t h
    · exact absurd (by rw [three_proj,if_neg h] : three t w = 0) hw
  have hd (z : Site) : three t (K.T z) = 3 * (gauss (3*t) z * cos (phase z 0 0)) := by
    rw [three_proj,if_pos (K.t_bad _),gauss,K.qt,Int.cast_mul,Int.cast_ofNat,gauss,
      show phase z 0 0 = 0 by simp [phase],cos_zero,mul_one]
    rw [show -t*(3*(Q z:ℝ)) = -(3*t)*(Q z:ℝ) by ring]
  have hf : (∑' w, three t w) = 3 * theta (3*t) 0 0 := by
    rw [← K.t_inj.tsum_eq hsub]
    simp_rw [hd,tsum_mul_left]
    rfl
  rw [←hf]
  unfold three
  rw [(theta_summable ht 0 0).tsum_add ((theta_summable ht Kx Ky).mul_left 2),tsum_mul_left]
  rfl

theorem heat_relation {t : ℝ} (ht : 0 < t) :
    3*(3*(theta (3*t) π 0 - 1) - (theta t π 0 - 1)) =
    2*(4*(theta (4*t) Kx Ky - 1) - (theta t Kx Ky - 1)) := by
  have h3 := heat_M (show 0 < 3*t by positivity)
  have h4 := heat_K (show 0 < 4*t by positivity)
  rw [show 4*(3*t)=3*(4*t) by ring] at h3
  linarith only [h3,h4,heat_M ht,heat_K ht]

end Stripe.NeutralRelation
