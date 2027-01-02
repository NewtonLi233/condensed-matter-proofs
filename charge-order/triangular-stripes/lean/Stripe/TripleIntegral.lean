import Stripe.Triple
import Stripe.KMesh

/-!
# Mixing full Gaussian kernels including their on-site term

The hypotheses on Widths omit the origin. We supply this last equality
explicitly. The finite Fourier sum then permits an interchange with the
integral without requiring a bound on the site occupations.
-/
noncomputable section
namespace Stripe.Widths
open Real MeasureTheory Filter
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}
variable {L : ℕ} [NeZero L]

theorem full_zero (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ) :
    Integrable (fun t => W t * theta t 0 0) μ ∧
    (∫ t, W t * theta t 0 0 ∂μ) = symbol V 0 0 := by
  have he : (fun t => W t * theta t 0 0) =ᵐ[μ] fun t => W t + major W t := by
    filter_upwards [r.dom] with t ht
    rw [theta,hubbard_symbol (gauss_summable ht.1),show gauss t 0 = 1 by simp [gauss,Q]]
    simp only [symbol,phase,mul_zero,zero_add,cos_zero,mul_one,mul_add,major,term,tsum_mul_left]
  refine ⟨(h₀.1.add r.major_integrable).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add h₀.1 r.major_integrable,r.major_integral,
    hubbard_symbol r.sum,← h₀.2]
  simp only [symbol,phase,mul_zero,zero_add,cos_zero,mul_one]

theorem full_symbol (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (x y : ℝ) :
    Integrable (fun t => W t * theta t x y) μ ∧
      (∫ t, W t * theta t x y ∂μ) = symbol V x y := by
  have he : (fun t => W t * theta t x y) = fun t =>
      W t * theta t 0 0 + W t * (theta t x y - theta t π 0) -
      W t * (theta t 0 0 - theta t π 0) := by
    funext t
    ring
  obtain ⟨hi,hz⟩ := r.full_zero h₀
  have hd := r.diff_integrable x y
  have hd' := r.diff_integrable 0 0
  rw [he]
  have hm : Integrable (fun t => W t * theta t 0 0 + W t * (theta t x y - theta t π 0)) μ :=
    hi.add hd
  refine ⟨hm.sub hd',?_⟩
  rw [integral_sub hm hd',integral_add hi hd,hz,r.diff_integral,r.diff_integral]
  ring

theorem full_energy (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (f : Cell L → ℝ) :
    Integrable (fun t => W t * energy (gauss t) f) μ ∧
      (∫ t, W t * energy (gauss t) f ∂μ) = energy V f := by
  let F := fun (k : Cell L) (t : ℝ) => mass f k * (W t * theta t (mode k.1) (mode k.2))
  have hi (k : Cell L) : Integrable (F k) μ := (r.full_symbol h₀ _ _).1.const_mul _
  have he : (fun t => W t * energy (gauss t) f) =ᵐ[μ] fun t => ∑ k, F k t := by
    filter_upwards [r.dom] with t ht
    rw [energy_fourier (gauss_summable ht.1),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  refine ⟨(integrable_finset_sum _ (fun k _ => hi k)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finset_sum _ (fun k _ => hi k),energy_fourier r.sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold F
  rw [integral_const_mul,(r.full_symbol h₀ _ _).2]

theorem full_refEnergy (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (m : ℕ) :
    Integrable (fun t => W t * refEnergy (gauss t) m) μ ∧
      (∫ t, W t * refEnergy (gauss t) m ∂μ) = refEnergy V m := by
  have he : (fun t => W t * refEnergy (gauss t) m) = fun t =>
      W t * theta t 0 0 * refDensity m ^ 2 +
      W t * theta t π 0 * (refDensity m * (1 - refDensity m)) := by
    funext t
    unfold refEnergy theta
    ring
  obtain ⟨hi,hz⟩ := r.full_zero h₀
  obtain ⟨hj,hm⟩ := r.full_symbol h₀ π 0
  rw [he]
  refine ⟨(hi.mul_const _).add (hj.mul_const _),?_⟩
  rw [integral_add (hi.mul_const _) (hj.mul_const _),integral_mul_const,
    integral_mul_const,hz,hm,refEnergy]
  ring

theorem full_excess (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (f : Cell L → ℝ) (m : ℕ) :
    Integrable (fun t => W t * (energy (gauss t) f - volume L * refEnergy (gauss t) m)) μ ∧
      (∫ t, W t * (energy (gauss t) f - volume L * refEnergy (gauss t) m) ∂μ) =
        energy V f - volume L * refEnergy V m := by
  have he : (fun t => W t * (energy (gauss t) f - volume L * refEnergy (gauss t) m)) =
      fun t => W t * energy (gauss t) f - volume L * (W t * refEnergy (gauss t) m) := by
    funext t
    ring
  obtain ⟨hi,hE⟩ := r.full_energy h₀ f
  obtain ⟨hj,hR⟩ := r.full_refEnergy h₀ m
  rw [he]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,hE,hR]

theorem weighted_strict (r : Widths V μ W) {F : ℝ → ℝ}
    (hi : Integrable (fun t => W t * F t) μ) (hp : ∀ t, 0 < t → 0 < F t) :
    0 < ∫ t, W t * F t ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun t => W t * F t) := by
    filter_upwards [r.dom] with t h using mul_nonneg h.2 (hp t h.1).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  have hw : ∀ᵐ t ∂μ, W t = 0 := by
    filter_upwards [he,r.dom] with t he h using (mul_eq_zero.mp he).resolve_right (hp t h.1).ne'
  have hv := r.near
  rw [(r.rep (1,0) (by decide)).2] at hv
  apply hv.ne'
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [hw] with t ht
  simp [ht]

theorem full_corner_pos (r : Widths V μ W) (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ) :
    0 < symbol V Kx Ky := by
  obtain ⟨hi,he⟩ := r.full_symbol h₀ Kx Ky
  rw [← he]
  exact r.weighted_strict (F := fun t => theta t Kx Ky) hi (fun _ ht => K.thetaK_pos ht)

end Stripe.Widths
