import Stripe.NeutralEnergy
import Stripe.MixMeasure

/-!
# Agreement with the absolutely convergent thermodynamic convention

For s > 1 the ordinary off-site sum converges.  Removing the uniform
background then changes all energies at the same density by one scalar.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set Finset
variable {s : ℝ} {L : ℕ} [NeZero L]

private theorem power_width (hs : 1 < s) :
    Widths (powerLaw s) (MeasureTheory.volume.restrict (Ioi 0)) (powerWeight s) := by
  have h0 : 0 < s := lt_trans zero_lt_one hs
  refine ⟨power_summable hs,by rw [powerLaw_unit]; exact zero_lt_one,?_,power_offsite h0⟩
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
    ⟨ht,(powerWeight_pos h0 ht).le⟩

private theorem major_zero {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Widths.major (powerWeight s) t = powerWeight s t * (theta t 0 0 - 1) := by
  have h0 : Summable (fun z : Site => if z = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 (1:ℝ)).summable
  have he : theta t 0 0 = ∑' z, gauss t z := by simp [theta,symbol,phase]
  rw [he,show (1:ℝ) = ∑' z : Site, (if z = 0 then (1:ℝ) else 0) from
    (tsum_ite_eq _ _).symm,← (gauss_summable ht).tsum_sub h0,←tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hz : z = 0
  · simp [hz,Widths.term,off,gauss,Q]
  · simp [hz,Widths.term,off]

theorem neutralSymbol_eq_power (hs : 1 < s) (x y : ℝ) :
    neutralSymbol s x y = symbol (powerLaw s) x y := by
  have r := power_width hs
  let W := powerWeight s
  let E := fun t : ℝ => Widths.major W t
  let A := fun t : ℝ => W t * (theta t x y - theta t π 0)
  let B := fun t : ℝ => W t * (theta t 0 0 - theta t π 0)
  have hi : IntegrableOn E (Ioi 0) := r.major_integrable
  have hj : IntegrableOn A (Ioi 0) := r.diff_integrable x y
  have hk : IntegrableOn B (Ioi 0) := r.diff_integrable 0 0
  have he : (∫ t in Ioi (0:ℝ), E t) = symbol (powerLaw s) 0 0 := by
    rw [show E = Widths.major (powerWeight s) from rfl,r.major_integral]
    have h0 := powerLaw_zero (lt_trans zero_lt_one hs)
    unfold symbol
    apply tsum_congr
    intro z
    by_cases hz : z = 0 <;> simp [phase,off,hz,h0]
  have ha : (∫ t in Ioi (0:ℝ), A t) = symbol (powerLaw s) x y - symbol (powerLaw s) π 0 :=
    r.diff_integral x y
  have hb : (∫ t in Ioi (0:ℝ), B t) = symbol (powerLaw s) 0 0 - symbol (powerLaw s) π 0 :=
    r.diff_integral 0 0
  have h : neutralSymbol s x y = ∫ t in Ioi (0:ℝ), E t + A t - B t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [E,A,B,W,major_zero ht]
    ring
  have hsum : IntegrableOn (fun t => E t + A t) (Ioi 0) := Integrable.add hi hj
  rw [h, integral_sub hsum hk,integral_add hi hj,he,ha,hb]
  ring

/-- In the summable regime, the difference is exactly the background constant
for the stated diagonal convention. -/
theorem neutralEnergy_eq_power (hs : 1 < s) {f : Cell L → ℝ} (hf : IsBinary f) :
    neutralEnergy s f =
      (energy (powerLaw s) f - volume L * density f ^ 2 * symbol (powerLaw s) 0 0) /
        (2*volume L) := by
  have h0 := lt_trans zero_lt_one hs
  rw [neutralEnergy_fourier h0 hf,Finset.sum_erase_eq_sub (mem_univ (0:Cell L)),
    energy_fourier (power_summable hs)]
  simp only [neutralSymbol_eq_power hs,mass_zero_mode,Prod.fst_zero,Prod.snd_zero,
    show mode (0:ZMod L) = 0 by simp [mode]]

end Stripe

