import Stripe.AtomicLawMoments
import Stripe.TripleChargeBase

/-!
# Uniform finite-volume estimates pass to stationary integer fields

At each size test both supporting slopes, keeping the multiplicity
penalty and every interior ordering defect. This avoids assumptions
about an almost-sure density and applies to nonergodic competitors.
-/
noncomputable section
namespace Stripe.IntegerStationary
open MeasureTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {ν e c w : ℝ}
variable (h : IntegerStationary μ F)
include h

theorem transfer (hs : Summable V) (ν e c u : ℝ) {P : Site → Ω → ℝ}
    (hp : SameAverage μ P)
    (hl : ∀ n ω, ∀ f : Cell (n+4+1) → ℝ, f = restrictBox (n+4) (F ω) →
      boxVolume (n+4) * (e + c * (density f - ν)) + u * doublons f +
        (∑ p ∈ boxSites n, P (boxCenter p) ω) ≤ energy V f) :
    e + c * (lawDensity μ F - ν) + u * lawDoublons μ F +
      (∫ ω, P 0 ω ∂μ) ≤ lawEnergy μ F V := by
  have hi (n : ℕ) : e + c * (lawDensity μ F - ν) + u * lawDoublons μ F +
      boxVolume n / boxVolume (n+4) * (∫ ω, P 0 ω ∂μ) ≤
        ∫ ω, sample F V (n+4) ω ∂μ := by
    let g := fun ω => restrictBox (n+4) (F ω)
    let B := boxVolume (n+4)
    have hB : 0 < B := boxVolume_pos _
    have h1 : Integrable (fun ω => density (g ω) - ν) μ :=
      (h.density_int (n+4)).sub (integrable_const _)
    have h2 : Integrable (fun ω => e + c*(density (g ω)-ν)) μ :=
      (integrable_const _).add (h1.const_mul _)
    have h3 : Integrable (fun ω => u*(doublons (g ω)/B)) μ :=
      (h.pairs_int (n+4)).const_mul _
    have h4 : Integrable (fun ω => ∑ p ∈ boxSites n, P (boxCenter p) ω) μ :=
      integrable_finset_sum _ (fun p _ => hp.integrable (boxCenter p))
    have h5 : Integrable (fun ω => e + c*(density (g ω)-ν) + u*(doublons (g ω)/B)) μ :=
      h2.add h3
    have he := integral_mono (μ := μ)
      (f := fun ω => e + c*(density (g ω)-ν) + u*(doublons (g ω)/B) +
        (∑ p ∈ boxSites n, P (boxCenter p) ω)/B)
      (h5.add (h4.div_const _)) (h.sample_int hs (n+4)) (by
        intro ω
        refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hl n ω (g ω) rfl) hB.le)
        change _ = (B * _ + _ + _) / B
        rw [add_div,add_div,mul_div_cancel_left₀ _ hB.ne',mul_div_assoc])
    rw [integral_add h5 (h4.div_const _),integral_add h2 h3,
      integral_add (integrable_const _) (h1.const_mul _),integral_const_mul,
      integral_sub (h.density_int _) (integrable_const _),integral_const_mul,
      h.pairs_mean (n+4),integral_div,integral_finset_sum _ (fun p _ => hp.integrable (boxCenter p))] at he
    simp only [g,B,h.density_mean,h.pairs_mean,unit_integral,hp.mean,Finset.sum_const,
      nsmul_eq_mul,←boxVolume_eq] at he
    rwa [div_mul_eq_mul_div]
  have ht := (tendsto_const_nhds (x := e+c*(lawDensity μ F-ν)+u*lawDoublons μ F)).add
    (box_padded_limit.mul_const (∫ ω, P 0 ω ∂μ))
  rw [one_mul] at ht
  exact le_of_tendsto_of_tendsto ht ((h.energy_limit hs).comp (tendsto_add_atTop_nat 4))
    (Eventually.of_forall hi)

theorem quarter_bound (hs : Summable V) (hw : 0 ≤ w) (hc : AtomicPlateau V ν e c w) :
    e + c * (lawDensity μ F - ν) +
      w * (|lawDensity μ F - ν| + lawDefect μ F + lawDoublons μ F) ≤ lawEnergy μ F V := by
  have ha (a : ℝ) (ha : ∀ x, a*x ≤ |x|) :
      e + (c+w*a)*(lawDensity μ F-ν) + w*lawDoublons μ F + w*lawDefect μ F ≤ lawEnergy μ F V := by
    have ht := h.transfer hs ν e (c+w*a) w (h.defect_mean.scale w) (by
      intro n ω f hf
      subst f
      have h1 := hc (h.restriction (n+4) ω)
      have h2 := mul_le_mul_of_nonneg_left (padded_defect n (F ω)) hw
      have h3 := mul_le_mul_of_nonneg_left (ha (density (restrictBox (n+4) (F ω)) - ν))
        (mul_nonneg hw (volume_pos (n+4+1)).le)
      rw [←Finset.mul_sum]
      unfold boxVolume
      linarith only [h1,h2,h3])
    rw [integral_const_mul] at ht
    exact ht
  rcases le_total 0 (lawDensity μ F - ν) with h0|h0
  · rw [abs_of_nonneg h0]
    linarith only [ha 1 (fun x => by rw [one_mul]; exact le_abs_self x)]
  · rw [abs_of_nonpos h0]
    linarith only [ha (-1) (fun x => by rw [neg_one_mul]; exact neg_le_abs x)]

theorem third_bound (hs : Summable V) (hw : 0 ≤ w) (hc : KAtomicPlateau V m c w) :
    kEnergy V m + c * (lawDensity μ F - kDensity m) +
      w * (|lawDensity μ F - kDensity m| + kLawLoss μ F m + lawDoublons μ F) ≤
      lawEnergy μ F V := by
  have ha (a : ℝ) (ha : ∀ x, a*x ≤ |x|) :
      kEnergy V m + (c+w*a)*(lawDensity μ F-kDensity m) + w*lawDoublons μ F +
        w*kLawLoss μ F m ≤ lawEnergy μ F V := by
    have ht := h.transfer hs (kDensity m) (kEnergy V m) (c+w*a) w
      ((h.triangle_mean m).scale w) (by
        intro n ω f hf
        subst f
        have h1 := hc (h.restriction (n+4) ω)
        have h2 := mul_le_mul_of_nonneg_left (padded_tri n (F ω) m) hw
        have h3 := mul_le_mul_of_nonneg_left (ha (density (restrictBox (n+4) (F ω)) - kDensity m))
          (mul_nonneg hw (volume_pos (n+4+1)).le)
        rw [←Finset.mul_sum]
        unfold boxVolume
        linarith only [h1,h2,h3])
    rw [integral_const_mul] at ht
    exact ht
  rcases le_total 0 (lawDensity μ F - kDensity m) with h0|h0
  · rw [abs_of_nonneg h0]
    linarith only [ha 1 (fun x => by rw [one_mul]; exact le_abs_self x)]
  · rw [abs_of_nonpos h0]
    linarith only [ha (-1) (fun x => by rw [neg_one_mul]; exact neg_le_abs x)]

end Stripe.IntegerStationary
