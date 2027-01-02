import Stripe.NeutralBoxAverage
import Stripe.LocalLimit

/-!
# Open neutral energy of a periodic occupation

The limit along all integer side lengths equals the zero-mode-deleted
periodic heat prescription for every s > 0. Uniform low-parameter control
is supplied by the centered dipole representation.
-/
noncomputable section
namespace Stripe
open Real Finset Filter Topology MeasureTheory Set
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {s t : ℝ}

namespace NeutralBox

theorem open_complement (n : ℕ) (V η : Site → ℝ) :
    openEnergy n V (openContrast n η) =
      (1-openDensity n η) * openEnergy n V η +
      openDensity n η * openEnergy n V (fun x => 1-η x) -
      openDensity n η * (1-openDensity n η) * openEnergy n V (fun _ => 1) := by
  simp only [openEnergy,←mul_div_assoc,←add_div,←sub_div,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  unfold openContrast
  ring

theorem periodic_complement (hf : IsBinary f) (ht : 0 < t) :
    energy (gauss t) (fun x => 1-f x) = energy (gauss t) f +
      theta t 0 0 * (volume L*(1-2*density f)) := by
  have he (v : Cell L) : corr (fun x => 1-f x) v = corr f v + volume L*(1-2*density f) := by
    have hx (x : Cell L) : (1-f x) * (1-f (x+v)) = f x * f (x+v) + 1 - f x - f (x+v) := by ring
    simp only [corr,hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      nsmul_eq_mul,card_univ,sum_shift f v,total_population f,volume]
    ring
  simp only [energy,he,mul_add]
  rw [(Local.summable_corr (gauss_summable ht) hf).tsum_add ((gauss_summable ht).mul_right _),
    tsum_mul_right,theta_origin]

theorem periodic_unit (L : ℕ) [NeZero L] (t : ℝ) :
    energy (gauss t) (fun _ : Cell L => 1) = theta t 0 0 * volume L := by
  simp [energy,corr,theta_origin,volume,tsum_mul_right]

theorem fixed_limit (hf : IsBinary f) (ht : 0 < t) :
    Tendsto (fun n => heat n (periodicLift f) t) atTop
      (𝓝 (neutralGaussian t f / volume L)) := by
  have hg : IsBinary (fun x => 1-f x) := by
    intro x
    rcases hf x with hx|hx <;> simp [hx]
  have h1 : IsBinary (fun _ : Cell L => 1) := fun _ => Or.inr rfl
  have ha := periodic_openEnergy (gauss_summable ht) hf
  have hb := periodic_openEnergy (gauss_summable ht) hg
  have hc := periodic_openEnergy (gauss_summable ht) h1
  have hd := periodic_openDensity hf
  have hd' := (tendsto_const_nhds (x := (1:ℝ))).sub hd
  rw [periodic_complement hf ht] at hb
  rw [periodic_unit] at hc
  have hl := ((((hd'.mul ha).add (hd.mul hb)).sub ((hd.mul hd').mul hc)).sub (hd.mul hd'))
  have he (n : ℕ) : heat n (periodicLift f) t =
      (1-openDensity n (periodicLift f)) * openEnergy n (gauss t) (periodicLift f) +
      openDensity n (periodicLift f) * openEnergy n (gauss t) (periodicLift (fun x => 1-f x)) -
      openDensity n (periodicLift f) * (1-openDensity n (periodicLift f)) *
        openEnergy n (gauss t) (periodicLift (fun _ : Cell L => 1)) -
      openDensity n (periodicLift f) * (1-openDensity n (periodicLift f)) := by
    rw [heat_eq hf.periodicLift,open_complement]
    rfl
  simp_rw [he]
  convert hl using 2
  unfold neutralGaussian
  have hv := volume_pos L
  field_simp
  ring

theorem weighted_bound (hs : 0 < s) (hf : IsBinary f) (n : ℕ) (ht : 0 < t) :
    ‖powerWeight s t * heat n (periodicLift f) t‖ ≤
      envelope L * (powerWeight s t * exp (-t*(1/2))) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (powerWeight_pos hs ht),mul_left_comm (envelope L)]
  exact mul_le_mul_of_nonneg_left (heat_global hf n ht) (powerWeight_pos hs ht).le

end NeutralBox
open NeutralBox

theorem neutral_periodic_open (hs : 0 < s) (hf : IsBinary f) :
    Tendsto (fun n => neutralOpenEnergy s n (periodicLift f)) atTop (𝓝 (neutralEnergy s f)) := by
  have he := tendsto_integral_of_dominated_convergence
    (μ := MeasureTheory.volume.restrict (Ioi (0:ℝ)))
    (F := fun (n : ℕ) (t : ℝ) => powerWeight s t * heat n (periodicLift f) t)
    (f := fun t => powerWeight s t * (neutralGaussian t f / volume L))
    (fun t => envelope L * (powerWeight s t * exp (-t*(1/2))))
    (fun n => (heat_transform hs n (periodicLift f)).1.aestronglyMeasurable)
    (Integrable.const_mul (power_integrable hs (by norm_num : (0:ℝ)<1/2)) _)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioi
      (fun _ ht => weighted_bound hs hf n ht))
    (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => (fixed_limit hf ht).const_mul (powerWeight s t)))
  have h := he.div_const 2
  simp only [(heat_transform hs _ _).2, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),
    ←mul_div_assoc,integral_div,div_div_eq_mul_div,neutralEnergy] at h ⊢
  convert h using 2
  ring

end Stripe
