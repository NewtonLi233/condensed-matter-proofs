import Stripe.Flip

/-!
# A canonical gap sandwich

The finite-size upper bound is the one-site flip gap averaged over
occupied and unoccupied sites. In the thermodynamic limit the residual
self-image term vanishes. No separation of trial defects is assumed.
-/
noncomputable section
namespace Stripe
open Finset KNeutral Filter Topology Real
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {ν g : ℝ}
variable {f fp fm : Cell L → ℝ}

namespace Flip

theorem addition (hs : Summable V) (hf : IsBinary f) (hd : density f = ν)
    (hp : Minimizes V (ν + 1/volume L) fp) :
    volume L*(1-ν)*(energy V fp - energy V f) ≤
      -2*energy V f + 2*volume L*ν*symbol V 0 0 + volume L*(1-ν)*energy V (pin L) := by
  have hi (p : Cell L) :
      (1-f p)^2*(energy V fp - energy V f) ≤ energy V (adjust f 1 p) - energy V f := by
    rcases hf p with h|h
    · have hm := hp.2.2 (adjust f 1 p) (binary hf (Or.inr rfl) p)
        (by rw [new_density,hd,h,sub_zero])
      simpa [h] using sub_le_sub_right hm (energy V f)
    · rw [show adjust f 1 p = f by simpa only [h] using unchanged f p,h]
      simp
  have he := sum_le_sum (s := univ) (fun p _ => hi p)
  rw [← Finset.sum_mul,sum_weight hf (Or.inr rfl),sum_sub_distrib,
    total_energy hs hf (Or.inr rfl),hd,sum_const,card_univ,nsmul_eq_mul] at he
  unfold volume at *
  linarith only [he]

theorem removal (hs : Summable V) (hf : IsBinary f) (hd : density f = ν)
    (hm : Minimizes V (ν - 1/volume L) fm) :
    volume L*ν*(energy V fm - energy V f) ≤
      -2*energy V f + volume L*ν*energy V (pin L) := by
  have hi (p : Cell L) :
      (0-f p)^2*(energy V fm - energy V f) ≤ energy V (adjust f 0 p) - energy V f := by
    rcases hf p with h|h
    · rw [show adjust f 0 p = f by simpa only [h] using unchanged f p,h]
      simp
    · have he := hm.2.2 (adjust f 0 p) (binary hf (Or.inl rfl) p)
        (by rw [new_density,hd,h];ring)
      simpa [h] using sub_le_sub_right he (energy V f)
  have hu := sum_le_sum (s := univ) (fun p _ => hi p)
  rw [← Finset.sum_mul,sum_weight hf (Or.inl rfl),sum_sub_distrib,
    total_energy hs hf (Or.inl rfl),hd,sum_const,card_univ,nsmul_eq_mul] at hu
  unfold volume at *
  linarith only [hu]

theorem trial_bound (hs : Summable V) (hf : IsBinary f) (hd : density f = ν)
    (h0 : 0 < ν) (h1 : ν < 1) (hp : Minimizes V (ν + 1/volume L) fp)
    (hm : Minimizes V (ν - 1/volume L) fm) {v : ℝ}
    (he : energy V f = volume L * (symbol V 0 0 * ν^2 + v*ν*(1-ν))) :
    Ephys V fp + Ephys V fm - 2*Ephys V f ≤ energy V (pin L) - v := by
  have hi := mul_le_mul_of_nonneg_left (addition hs hf hd hp) h0.le
  have hj := mul_le_mul_of_nonneg_left (removal hs hf hd hm) (sub_nonneg.mpr h1.le)
  rw [he] at hi hj
  have hv := volume_pos L
  have hx : Ephys V fp + Ephys V fm - 2*Ephys V f =
      (energy V fp + energy V fm - 2*energy V f)/2 := by
    rw [Ephys,Ephys,Ephys,hp.2.1,hm.2.1,hd]
    ring
  rw [hx,he]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hv h0) (sub_pos.mpr h1))
  linarith only [hi,hj]

end Flip

theorem charge_upper_four {m : ℕ} (hL : 2 ∣ L) (hs : Summable V) (hM : equalM V)
    (hc : Certificate V) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hg : IsChargeGap V L (refDensity m) g) :
    g ≤ energy V (pin L) - symbol V π 0 := by
  obtain ⟨p,f,q,hp,hf,hq,rfl⟩ := hg
  have hper := ((candidates_iff hL m f).mp ((minimizes_iff hL hs hM hc h1 h3 f).mp hf)).2.2
  have he := energy_periodTwo hs hM hf.1 hper
  rw [hf.2.1] at he
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h1
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast h3
  exact Flip.trial_bound hs hf.1 hf.2.1 (by unfold refDensity; positivity)
    (by unfold refDensity;linarith) hp hq he

theorem charge_upper_three {m : ℕ} (hL : 3 ∣ L) (hV : KAdmissible V)
    (h1 : 1 ≤ m) (h2 : m ≤ 2) (hg : IsChargeGap V L (kDensity m) g) :
    g ≤ energy V (pin L) - symbol V Kx Ky := by
  obtain ⟨p,f,q,hp,hf,hq,rfl⟩ := hg
  have hl := ((kCandidates_iff hL m f).mp ((kMinimizes_iff hL hV
    (show m ≤ 3 by omega) f).mp hf)).2
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h1
  have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast h2
  exact Flip.trial_bound hV.1 hf.1 hf.2.1 (by unfold kDensity; positivity)
    (by unfold kDensity;linarith) hp hq (kEnergy_exact hV.1 hf.1 hl)

theorem charge_sandwich_three {m : ℕ} {k : ℝ} (hL : 3 ∣ L)
    (hs : Summable V) (hk : 0 < k) (hc : KSupports V k)
    (h1 : 1 ≤ m) (h2 : m ≤ 2) (hg : IsChargeGap V L (kDensity m) g) :
    3*k + kGamma V k/volume L ≤ g ∧ g ≤ energy V (pin L) - symbol V Kx Ky := by
  refine ⟨?_,charge_upper_three hL ⟨hs,k,hk,hc⟩ h1 h2 hg⟩
  obtain ⟨_,_,_,hp,hf,hm,rfl⟩ := hg
  exact charge_three_min hL hs hk hc (by omega) hp hf hm

theorem charge_sandwich_four {m : ℕ} {a b : ℝ} (hL : 2 ∣ L)
    (hs : Summable V) (hM : equalM V) (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hg : IsChargeGap V L (refDensity m) g) :
    2*gapDelta a b + gamma V a/volume L ≤ g ∧ g ≤ energy V (pin L) - symbol V π 0 := by
  refine ⟨?_,charge_upper_four hL hs hM ⟨a,b,ha,hb,hc⟩ h1 h3 hg⟩
  obtain ⟨_,_,_,hp,hf,hm,rfl⟩ := hg
  exact charge_four_min hL hs hM ha hb hc h1 h3 hp hf hm

end Stripe
