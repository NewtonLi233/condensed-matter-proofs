import Stripe.Complement
import Stripe.KNeutralAverage

/-!
# Single-site trial states with the full period-image correction

Averaging over the selected site eliminates all local fields. There is
no assumption of a uniform on-site field within either set of sites.
-/
noncomputable section
namespace Stripe.Flip
open Finset KNeutral
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {f : Cell L → ℝ} {a : ℝ}

def adjust (f : Cell L → ℝ) (a : ℝ) (p q : Cell L) : ℝ :=
  f q + if q = p then a-f p else 0

omit [NeZero L] in
theorem binary (hf : IsBinary f) (ha : a = 0 ∨ a = 1) (p : Cell L) :
    IsBinary (adjust f a p) := by
  intro q
  by_cases h : q = p
  · simpa [adjust,h] using ha
  · simpa [adjust,h] using (hf q)

omit [NeZero L] in
theorem unchanged (f : Cell L → ℝ) (p : Cell L) : adjust f (f p) p = f := by
  funext q
  simp [adjust]

theorem new_density (f : Cell L → ℝ) (a : ℝ) (p : Cell L) :
    density (adjust f a p) = density f + (a-f p)/volume L := by
  simp [density,adjust,sum_add_distrib,add_div]

theorem new_corr (f : Cell L → ℝ) (a : ℝ) (v p : Cell L) :
    corr (adjust f a p) v = corr f v + (a-f p)*f (p+v) +
        (a-f p)*f (p+(-v)) + (a-f p)^2 * corr (pin L) v := by
  have h (x : Cell L) :
      adjust f a p x * adjust f a p (x+v) =
        f x * f (x+v) + (if x=p then (a-f p)*f (p+v) else 0) +
        (if x=p+(-v) then (a-f p)*f (p+(-v)) else 0) +
        (if x=p then (if v=0 then (a-f p)^2 else 0) else 0) := by
    by_cases e : x=p
    · subst x
      by_cases hv : v = 0
      · subst v
        simp [adjust]
        ring
      · simp [adjust,hv]
        ring
    · have he : x+v=p ↔ x=p+(-v) := by rw [← sub_eq_add_neg,eq_sub_iff_add_eq]
      by_cases hd : x=p+(-v)
      · have hx := he.mpr hd
        simp only [adjust,if_neg e,if_pos hd,if_pos hx,hx,if_true]
        rw [hd]
        ring
      · simp [adjust,e,he,hd]
  rw [pin_corr,corr]
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  by_cases hv : v=0 <;> simp [hv,corr]

theorem sum_weight (hf : IsBinary f) (ha : a = 0 ∨ a = 1) :
    (∑ p, (a-f p)^2) = volume L * (a+density f-2*a*density f) := by
  have h (p : Cell L) : (a-f p)^2 = a + (1-2*a)*f p := by
    rcases ha with rfl|rfl <;> rcases hf p with h|h <;> rw [h] <;> norm_num
  simp_rw [h]
  rw [sum_add_distrib,← Finset.mul_sum,sum_density f,sum_const,card_univ,nsmul_eq_mul]
  unfold volume
  ring

theorem left_field (f : Cell L → ℝ) (a : ℝ) (v : Cell L) :
    ∑ p, (a-f p)*f (p+v) = a*(volume L*density f) - corr f v := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib,← Finset.mul_sum,sum_shift f v,sum_density f,corr]

theorem symm_corr (f : Cell L → ℝ) (v : Cell L) : corr f (-v) = corr f v := by
  rw [corr,← sum_shift (fun x => f x * f (x + -v)) v]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

theorem total_corr (hf : IsBinary f) (ha : a = 0 ∨ a = 1) (v : Cell L) :
    (∑ p, corr (adjust f a p) v) =
    (volume L-2) * corr f v + (2*a*volume L*density f) +
      (volume L*(a+density f-2*a*density f))*corr (pin L) v := by
  simp_rw [new_corr]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,left_field,left_field,
    symm_corr,← Finset.sum_mul,sum_weight hf ha,sum_const,card_univ,nsmul_eq_mul]
  unfold volume
  ring

theorem total_energy (hs : Summable V) (hf : IsBinary f) (ha : a = 0 ∨ a = 1) :
    (∑ p, energy V (adjust f a p)) =
      (volume L-2)*energy V f + 2*a*volume L*density f*symbol V 0 0 +
        volume L*(a+density f-2*a*density f)*energy V (pin L) := by
  let H := fun p v => V v * corr (adjust f a p) (red L v)
  have hi (p) : Summable (H p) := Local.summable_corr hs (binary hf ha p)
  have h1 := (Local.summable_corr hs hf).mul_left (volume L-2)
  have h2 := hs.mul_left (2*a*volume L*density f)
  have h3 := (Local.summable_corr hs (pin_binary L)).mul_left
    (volume L*(a+density f-2*a*density f))
  rw [show (∑ p, energy V (adjust f a p)) = ∑' v, ∑ p, H p v from
        (Summable.tsum_finsetSum (fun p _ => hi p)).symm,
      energy,energy,symbol_gamma,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,
      ← h1.tsum_add h2,← (h1.add h2).tsum_add h3]
  apply tsum_congr
  intro v
  unfold H
  rw [← Finset.mul_sum,total_corr hf ha]
  ring

end Stripe.Flip
