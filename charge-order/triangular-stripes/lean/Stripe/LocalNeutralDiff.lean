import Stripe.LocalNeutralWeights

/-!
# Cancelling the background analytically

For a neutral edit the Γ contribution cancels. The M-wave potential
of the background gives a self-energy subtraction. The remaining edit
interaction has finite support, even if a subsequent mixture is long-ranged.
-/
noncomputable section
namespace Stripe.Local
open Finset Real

def editQuadratic (S : Finset Site) (d V : Site → ℝ) : ℝ :=
  ∑ p ∈ S, d p * (∑ q ∈ S, d q * V (q-p))

def editSquare (S : Finset Site) (d : Site → ℝ) : ℝ :=
  ∑ p ∈ S, d p ^ 2

def offsite (V : Site → ℝ) (v : Site) : ℝ := if v = 0 then 0 else V v

theorem quadratic_offsite (S : Finset Site) (d V : Site → ℝ) :
    editQuadratic S d V = editQuadratic S d (offsite V) + V 0 * editSquare S d := by
  unfold editQuadratic editSquare
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have e : (∑ q ∈ S, d q * V (q-p)) - (∑ q ∈ S, d q * offsite V (q-p)) = d p * V 0 := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem p hp]
    · simp [offsite]
    · intro q _ hn
      simp [offsite,sub_ne_zero.mpr hn]
  rw [sub_eq_iff_eq_add.mp e]
  ring

namespace Edit

variable {A : Motif} {d V : Site → ℝ} (hd : Edit A d)
include hd

theorem shiftedEdit (V : Site → ℝ) (p : Site) :
    HasSum (fun v => V v * d (p+v)) (∑ q ∈ hd.sites, d q * V (q-p)) := by
  have h := (Equiv.addLeft p).hasSum_iff.mpr (hd.product_hasSum (fun x => V (x-p)))
  apply h.congr_fun
  intro v
  simp only [Function.comp_apply,Equiv.coe_addLeft,add_sub_cancel_left,mul_comm]

theorem pairSum (hs : Summable V) (hm : equalM V) (p : Site) :
    HasSum (fun v => V v * (edited A d (p+v) + reference A (p-v)))
      (((A.card:ℝ) * ((symbol V 0 0 - symbol V π 0)/4) + symbol V π 0 * reference A p) * 2 +
        ∑ q ∈ hd.sites, d q * V (q-p)) := by
  have h := (reference_summable hs A p).hasSum
  rw [reference_potential hs hm] at h
  apply ((h.mul_right 2).add (hd.shiftedEdit V p)).congr_fun
  intro v
  rw [reference_reverse,edited]
  ring

theorem neutral_square (hz : (∑' p, d p) = 0) :
    (∑ p ∈ hd.sites, d p * reference A p * 2) = -editSquare hd.sites d := by
  have he (p : Site) : d p * reference A p * 2 = d p - d p^2 := by
    have h := hd.sq p
    unfold edited at h
    nlinarith only [h,reference_sq A p]
  simp only [he,sum_sub_distrib,hd.count,hz,zero_sub,editSquare]

theorem neutral_difference (hz : (∑' p, d p) = 0) (hs : Summable V) (hm : equalM V) :
    deltaEnergy V A d =
      editQuadratic hd.sites d V - symbol V π 0 * editSquare hd.sites d := by
  let c := (A.card:ℝ) * ((symbol V 0 0 - symbol V π 0)/4)
  let s := symbol V π 0
  let T := fun p => ∑ q ∈ hd.sites, d q * V (q-p)
  let g := fun p v => d p * (V v * (edited A d (p+v) + reference A (p-v)))
  have hg (p : Site) :
      HasSum (g p) (d p * ((c + s * reference A p) * 2 + T p)) :=
    (hd.pairSum hs hm p).mul_left _
  calc
    _ = ∑' v, ∑ p ∈ hd.sites, g p v := by
      unfold deltaEnergy
      apply tsum_congr
      intro v
      rw [hd.deltaCorr_eq,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => mul_left_comm _ _ _)
    _ = ∑ p ∈ hd.sites, ∑' v, g p v :=
      Summable.tsum_finsetSum (fun p _ => (hg p).summable)
    _ = ∑ p ∈ hd.sites, (c*2*d p + s*(d p*reference A p*2) + d p*T p) := by
      apply sum_congr rfl
      intro p _
      rw [(hg p).tsum_eq]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        hd.neutral_square hz,hd.count,hz]
      unfold editQuadratic s T
      ring

theorem gaussian_difference (hz : (∑' p, d p) = 0) {t : ℝ} (ht : 0 < t) :
    deltaEnergy (gauss t) A d = editQuadratic hd.sites d (offsite (gauss t)) -
      (theta t π 0 - 1) * editSquare hd.sites d := by
  rw [hd.neutral_difference hz (gauss_summable ht) (gauss_equalM _),quadratic_offsite]
  have he : gauss t 0 = 1 := by norm_num [gauss,Q]
  rw [he,theta]
  ring

end Edit
end Stripe.Local
