import Stripe.HubbardKPlateau
import Stripe.Charge

/-!
# Physical pair energies for integer configurations

In the atomic Hubbard convention U = V(0), each site contributes
U n(n−1)/2 in addition to the interactions at nonzero displacement.
These inequalities convert the spectral support lines, including their
curvature, to physical grand potentials and second differences.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f fp fm : Cell L → ℝ} {V : Site → ℝ}
variable {ν e c g r u : ℝ}

theorem hubbard_symbol (hs : Summable V) (x y : ℝ) :
    symbol V x y = V 0 + symbol (off V) x y := by
  rw [symbol,(gas_summable_cos hs x y).tsum_eq_add_tsum_ite 0]
  simp only [phase,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero,
    cos_zero,mul_one,symbol,off,ite_mul,zero_mul]

theorem hubbard_onsite (hs : Summable V) (f : Cell L → ℝ) :
    Ephys V f = (energy (off V) f + V 0 * doublons f) / 2 := by
  rw [Ephys,energy_fourier hs,energy_fourier (off_sum hs)]
  simp only [hubbard_symbol hs,mul_add,sum_add_distrib,← Finset.sum_mul,total_mass,corr_zero_occupation]
  ring

def physicalGrand (V : Site → ℝ) (u : ℝ) (f : Cell L → ℝ) : ℝ :=
  Ephys V f - u * (volume L * density f)

theorem occupation_grand_bound
    (hf : volume L * (e + c * (density f - ν) + g * (density f - ν)^2 +
      r * |density f - ν|) ≤ energy V f) (u : ℝ) :
    volume L * (physicalSite V ν e - u * ν + g / 2 * (density f - ν)^2 +
      (r / 2 - |u - physicalCenter V c|) * |density f - ν|) ≤ physicalGrand V u f := by
  have h := le_abs_self ((u - physicalCenter V c) * (density f - ν))
  rw [abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (volume_pos L).le
  unfold physicalGrand physicalSite Ephys physicalCenter
  unfold physicalCenter at hh
  linarith only [hf,hh]

theorem occupation_grand_rigid
    (hf : volume L * (e + c * (density f - ν) + g * (density f - ν)^2 +
      r * |density f - ν|) ≤ energy V f)
    (hg : 0 ≤ g) (hu : |u - physicalCenter V c| < r / 2) :
    volume L * (physicalSite V ν e - u * ν) ≤ physicalGrand V u f ∧
    (physicalGrand V u f = volume L * (physicalSite V ν e - u * ν) ↔
      density f = ν ∧ energy V f = volume L * e) := by
  have hh := occupation_grand_bound hf u
  have hn := mul_nonneg (volume_pos L).le
    (mul_nonneg (div_nonneg hg (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (density f - ν)))
  have hp := mul_nonneg (volume_pos L).le (mul_nonneg (sub_pos.mpr hu).le
    (abs_nonneg (density f - ν)))
  refine ⟨by linarith only [hh,hn,hp],?_,?_⟩
  · intro he
    have hd : density f = ν := by
      by_contra hne
      have hs := mul_pos (volume_pos L) (mul_pos (sub_pos.mpr hu)
        (abs_pos.mpr (sub_ne_zero.mpr hne)))
      linarith only [he,hh,hn,hs]
    rw [physicalGrand,Ephys,hd,physicalSite] at he
    exact ⟨hd,by linarith only [he]⟩
  · rintro ⟨hd,he⟩
    rw [physicalGrand,Ephys,physicalSite,hd,he]
    ring

theorem occupation_second_diff
    (hdp : density fp = ν + 1 / volume L) (hdm : density fm = ν - 1 / volume L)
    (hp : volume L * (e + c * (density fp - ν) + g * (density fp - ν)^2 +
      r * |density fp - ν|) ≤ energy V fp)
    (hm : volume L * (e + c * (density fm - ν) + g * (density fm - ν)^2 +
      r * |density fm - ν|) ≤ energy V fm) :
    r + g / volume L ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V ν e := by
  let w := physicalCenter V c
  have hN := volume_pos L
  have hN' := one_div_pos.mpr hN
  have h1 := occupation_grand_bound hp w
  have h2 := occupation_grand_bound hm w
  have hw : w - physicalCenter V c = 0 := sub_self _
  have hc : volume L * (physicalSite V ν e - w * ν + g / 2 * (1 / volume L)^2 +
      r / 2 * (1 / volume L)) =
      volume L * (physicalSite V ν e - w * ν) + (g / volume L + r) / 2 := by
    field_simp
    ring
  rw [physicalGrand,hdp,add_sub_cancel_left,hw,abs_zero,sub_zero,abs_of_pos hN',hc] at h1
  rw [physicalGrand,hdm,show ν - 1 / volume L - ν = -(1 / volume L) by ring,hw,abs_zero,
    sub_zero,neg_sq,abs_neg,abs_of_pos hN',hc] at h2
  linarith only [h1,h2]

end Stripe
