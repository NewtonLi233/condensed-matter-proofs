import Stripe.NeutralModes

/-!
# Heat-kernel prescription for inverse powers with a uniform neutralizer

For a binary occupation f of mean ν, use the charge f−ν. Subtract its
on-site quadratic term inside the heat integral. All distinct periodic
images remain. The final factor 1/(2 V) converts ordered pair sums to
the energy per lattice site. The integrand, rather than each separate
piece, is integrated. This prescription makes sense for every s > 0.
-/
noncomputable section
namespace Stripe
open Real Finset MeasureTheory Set

variable {L : ℕ} [NeZero L]

def contrast (f : Cell L → ℝ) (p : Cell L) : ℝ := f p - density f

def neutralGaussian (t : ℝ) (f : Cell L → ℝ) : ℝ :=
  energy (gauss t) f - volume L * (density f)^2 * theta t 0 0 -
    volume L * density f * (1-density f)

def neutralEnergy (s : ℝ) (f : Cell L → ℝ) : ℝ :=
  (∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f) / (2 * volume L)

def neutralSymbol (s x y : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, powerWeight s t * (theta t x y - 1)

def neutralFloor (s ν : ℝ) : ℝ := neutralSymbol s π 0 * ν * (1-ν) / 2

theorem contrast_sum (f : Cell L → ℝ) : ∑ p, contrast f p = 0 := by
  simp only [contrast,sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,
    total_population,volume,sub_self]

theorem contrast_corr (f : Cell L → ℝ) (v : Cell L) :
    corr (contrast f) v = corr f v - volume L * density f ^2 := by
  have hid (p : Cell L) : contrast f p * contrast f (p+v) =
      f p * f (p+v) - f p * density f - f (p+v) * density f + density f^2 := by
    unfold contrast
    ring
  simp only [corr,hid,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_const,card_univ,nsmul_eq_mul,sum_shift f v,total_population f,volume]
  ring

theorem neutral_fourier {t : ℝ} (ht : 0 < t) {f : Cell L → ℝ} (hf : IsBinary f) :
    neutralGaussian t f = ∑ k ∈ (univ : Finset (Cell L)).erase 0,
      mass f k * (theta t (mode k.1) (mode k.2) - 1) := by
  symm
  rw [Finset.sum_erase_eq_sub (mem_univ (0:Cell L))]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,total_mass,hf.corr_zero,
    mass_zero_mode,Prod.fst_zero,Prod.snd_zero,show mode (0:ZMod L) = 0 by simp [mode]]
  rw [neutralGaussian,energy_fourier (gauss_summable ht)]
  unfold theta
  ring

private theorem corr_scaled_summable {V : Site → ℝ} (hs : Summable V)
    (f : Cell L → ℝ) : Summable (fun z => V z * corr f (red L z)) := by
  obtain ⟨p,_,hm⟩ := exists_max_image (univ : Finset (Cell L)) (fun p => |corr f p|)
    univ_nonempty
  refine Summable.of_norm_bounded _ (hs.abs.mul_right |corr f p|) (fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hm _ (mem_univ _)) (abs_nonneg _)

/-- Equivalence to the direct neutralized sum with precisely the zero vector removed. -/
theorem neutral_direct {t : ℝ} (ht : 0 < t) {f : Cell L → ℝ} (hf : IsBinary f) :
    neutralGaussian t f =
      ∑' z : Site, if z = 0 then 0 else gauss t z * corr (contrast f) (red L z) := by
  have hs := gauss_summable ht
  let c := volume L * density f ^2
  let a := volume L * density f * (1-density f)
  have hbase : (∑' z, gauss t z) = theta t 0 0 := by
    simp [theta,symbol,phase]
  have h0 : Summable (fun z : Site => if z = 0 then a else 0) :=
    (hasSum_ite_eq 0 a).summable
  have hid (z : Site) :
      (if z = 0 then 0 else gauss t z * corr (contrast f) (red L z)) =
        (gauss t z * corr f (red L z) - gauss t z * c) - (if z = 0 then a else 0) := by
    by_cases hz : z = 0
    · rw [if_pos hz, if_pos hz,hz,show red L 0 = 0 by simp [red],
        show gauss t 0 = 1 by simp [gauss,Q],hf.corr_zero]
      unfold c a
      ring
    · rw [if_neg hz, if_neg hz,sub_zero,contrast_corr,mul_sub]
  simp_rw [hid]
  have hi := corr_scaled_summable hs f
  rw [(hi.sub (hs.mul_right c)).tsum_sub h0,hi.tsum_sub (hs.mul_right c),
    tsum_ite_eq,tsum_mul_right,hbase,mul_comm _ c]
  rfl

theorem neutral_integrable {s : ℝ} (hs : 0 < s) {f : Cell L → ℝ} (hf : IsBinary f) :
    IntegrableOn (fun t => powerWeight s t * neutralGaussian t f) (Ioi 0) := by
  let F (k : Cell L) (t : ℝ) := mass f k *
      (powerWeight s t * (theta t (mode k.1) (mode k.2) - 1))
  have h (k : Cell L) (hk : k ∈ (univ : Finset (Cell L)).erase 0) :
      IntegrableOn (F k) (Ioi 0) :=
    Integrable.const_mul (Neutral.integrable_mode hs
      (Neutral.away_of_mode (mem_erase.mp hk).1)) _
  refine (integrable_finset_sum _ h).congr ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change _ = powerWeight s t * neutralGaussian t f
  rw [neutral_fourier ht hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_left_comm _ _ _

theorem neutralEnergy_fourier {s : ℝ} (hs : 0 < s) {f : Cell L → ℝ} (hf : IsBinary f) :
    neutralEnergy s f = (∑ k ∈ (univ : Finset (Cell L)).erase 0,
      mass f k * neutralSymbol s (mode k.1) (mode k.2)) / (2*volume L) := by
  let F (k : Cell L) (t : ℝ) := mass f k *
      (powerWeight s t * (theta t (mode k.1) (mode k.2) - 1))
  have hi (k : Cell L) (hk : k ∈ (univ : Finset (Cell L)).erase 0) :
      IntegrableOn (F k) (Ioi 0) :=
    Integrable.const_mul (Neutral.integrable_mode hs
      (Neutral.away_of_mode (mem_erase.mp hk).1)) _
  have he : (∫ t : ℝ in Ioi 0, powerWeight s t * neutralGaussian t f) =
      ∫ t : ℝ in Ioi 0, ∑ k ∈ (univ : Finset (Cell L)).erase 0, F k t := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    change powerWeight s t * neutralGaussian t f =
      ∑ k ∈ (univ : Finset (Cell L)).erase 0, F k t
    rw [neutral_fourier ht hf,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [neutralEnergy,he,integral_finset_sum _ hi]
  simp only [F,integral_const_mul,neutralSymbol]

end Stripe

