import Stripe.KGasGap
import Stripe.KTrig
import Stripe.KUnified
import Stripe.LocalEmbed
import Stripe.Neutral

/-!
# Mean constraint on the corner certificate

One occupied site per growing cell probes the on-site value V(0).
The K support bound on this dilute test implies θ_K + 3a ≤ 1.
Dividing the corner slope by three therefore pays for the change
of uniform neutralizer even away from commensuration.
-/
noncomputable section
namespace Stripe
open Real Finset Filter Topology MeasureTheory Set
namespace KNeutral

def pin (L : ℕ) (p : Cell L) : ℝ := if p = 0 then 1 else 0

theorem pin_binary (L : ℕ) : IsBinary (pin L) := by
  intro p
  unfold pin
  split <;> simp

theorem pin_population (L : ℕ) [NeZero L] : volume L * density (pin L) = 1 := by
  rw [←total_population]
  simp [pin]

theorem pin_corr (L : ℕ) [NeZero L] (v : Cell L) : corr (pin L) v = if v = 0 then 1 else 0 := by
  rw [corr,Finset.sum_eq_single 0]
  · simp [pin]
  · intro a _ ha
    simp [pin,ha]
  · simp

theorem pin_limit {V : Site → ℝ} (hs : Summable V) :
    Tendsto (fun n : ℕ => energy V (pin (Local.size n))) atTop (𝓝 (V 0)) := by
  have he : (∑' z : Site, if z = 0 then V 0 else 0) = V 0 := tsum_ite_eq _ _
  refine he ▸ ?_
  unfold energy
  apply tendsto_tsum_of_dominated_convergence (g := fun z : Site => if z = 0 then V 0 else 0)
    hs.abs
  · intro v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Local.eventual_injective {v,0}] with n hi
    rw [pin_corr]
    have hz : red (Local.size n) (0:Site) = 0 := by simp [red]
    have href : red (Local.size n) v = 0 ↔ v = 0 :=
      ⟨fun e => hi (by simp) (by simp) (e.trans hz.symm),fun e => e.symm ▸ hz⟩
    by_cases hv : v = 0 <;> simp [href,hv,hz]
  · refine Eventually.of_forall fun n v => ?_
    rw [pin_corr]
    split <;> simp [Real.norm_eq_abs,abs_nonneg]

theorem support_mean {V : Site → ℝ} {a : ℝ} (hs : Summable V)
    (ha : 0 ≤ a) (hc : KSupports V a) : symbol V Kx Ky + 3*a ≤ V 0 := by
  apply ge_of_tendsto (pin_limit hs)
  apply Eventually.of_forall
  intro n
  let L := Local.size n
  have hp := pin_population L
  have hn : 0 ≤ NN (pin L) :=
    (mul_nonneg (volume_pos L).le (le_trans (le_max_left _ _) (le_max_left _ _))).trans
      (NN_bound (pin_binary L))
  have hq := mul_nonneg (volume_pos L).le
    (mul_nonneg (kGamma_nonneg hc) (sq_nonneg (density (pin L))))
  refine (le_trans ?_ (kFinite_bound hs hc (pin_binary L)))
  rw [mul_add]
  linarith only [hq,mul_nonneg ha hn,congrArg (fun x => x*symbol V Kx Ky) hp,
    congrArg (fun x => x*a) hp]

theorem heat_mean {t : ℝ} (ht : 0 < t) :
    theta t Kx Ky + 3 * cornerMargin t ≤ 1 := by
  have h := support_mean (gauss_summable ht) (cornerMargin_pos ht).le (corner_supports ht)
  rw [show gauss t 0 = 1 by simp [gauss,Q]] at h
  exact h

theorem reduced_support {t : ℝ} (ht : 0 < t) :
    KSupports (gauss t) (cornerMargin t / 3) := by
  intro x y
  have hn : 0 ≤ nn x y + 3 := K.X_nonneg _ _
  linarith only [mul_nonneg (cornerMargin_pos ht).le hn,corner_supports ht x y]

theorem corner_away : Neutral.away Kx Ky := by
  unfold Neutral.away Kx Ky
  refine ⟨by positivity,?_,by positivity,?_,by positivity⟩ <;> linarith [Real.pi_pos]

end KNeutral
end Stripe

