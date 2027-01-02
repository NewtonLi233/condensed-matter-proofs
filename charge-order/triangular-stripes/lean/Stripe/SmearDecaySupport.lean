import Stripe.SmearDecayClosed

/-!
# Explicit support from the natural on-site excess

For h ≥ 10/11, all contracted widths lie within the reciprocal range.
The integrated K coefficient is therefore exactly λ(h)/600. Replacing
the on-site entry shifts the entire Fourier symbol by a constant and
does not affect this choice of slope.
-/
noncomputable section
namespace Stripe.Smear
open Real MeasureTheory Set

variable {d ξ h : ℝ}

theorem full_heat_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (x y : ℝ) :
    IntegrableOn (fun t => weight d ξ h t * theta (width h t) x y) (Ioi 0) := by
  by_contra hn
  have he := smearedGate_symbol_pos hd h0 h1 hh x y
  rw [smearedGate_symbol hd h0 h1 hh] at he
  exact he.ne' (integral_undef hn)

theorem narrow_width {t : ℝ} (hh : 10/11 ≤ h) (ht : 0 < t) : width h t ≤ 11/10 := by
  have hh' : 0 < h := by linarith
  rw [width,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le]

theorem lambda_support (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 10/11 ≤ h) :
    KSupports (smearedGate d ξ h) (lambda d ξ h / 600) := by
  have hp : 0 < h := by linarith
  intro x y
  let f := heatValue d ξ h
  have hi := (heat_integrable hd h0 h1 hp).integrable
  have hc := (hi.div_const 600).mul_const (nn x y+3)
  have he : (∫ t in Ioi (0:ℝ), f t + f t/600 * (nn x y+3)) ≤
      ∫ t in Ioi (0:ℝ), weight d ξ h t * theta (width h t) x y := by
    refine setIntegral_mono_on (hi.add hc) (full_heat_integrable hd h0 h1 hp x y)
      measurableSet_Ioi ?_
    intro t ht
    have hk := K.reciprocal (width h t) (width_pos hp ht) (narrow_width hh ht) x y
    change theta (width h t) Kx Ky + theta (width h t) Kx Ky / 600 * (nn x y+3) ≤
      theta (width h t) x y at hk
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk (weight_pos hd h0 h1 hp ht).le)
    change f t + f t/600 * (nn x y+3) = _
    unfold f heatValue
    ring
  unfold f at he
  rw [integral_add hi hc,integral_mul_const,integral_div] at he
  rw [lambda,smearedGate_symbol hd h0 h1 hp,smearedGate_symbol hd h0 h1 hp]
  exact he

theorem lambda_support_onsite (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 10/11 ≤ h)
    {V : Site → ℝ} (hv : ∀ w, w ≠ 0 → V w = smearedGate d ξ h w) :
    KSupports V (lambda d ξ h / 600) := by
  have hp : 0 < h := by linarith
  have hs := (smearedGate_onsite_both hd h0 h1 hp hv).2.1
  have hu := smearedGate_summable hd h0 h1 hp
  have he : off V = off (smearedGate d ξ h) := by
    funext w
    by_cases hw : w = 0
    · simp [hw,off]
    · simp only [off,if_neg hw,hv w hw]
  intro x y
  have hk := lambda_support hd h0 h1 hh x y
  rw [split_symbol hu,split_symbol hu x y] at hk
  rw [split_symbol hs,split_symbol hs x y,he]
  linarith only [hk]

end Stripe.Smear
