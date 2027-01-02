import Stripe.GapBox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Stationary binary laws

Translation invariance of the one- and two-point expectations suffices.
This formulation does not assume independence, ergodicity, a repeating
cell or even full translation invariance of the law.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ}

def lawDensity (μ : Measure Ω) (F : Ω → Site → ℝ) : ℝ := ∫ ω, F ω 0 ∂μ

def lawPair (μ : Measure Ω) (F : Ω → Site → ℝ) (v : Site) : ℝ :=
  ∫ ω, F ω 0 * F ω v ∂μ

def lawEnergy (μ : Measure Ω) (F : Ω → Site → ℝ) (V : Site → ℝ) : ℝ :=
  ∑' v, V v * lawPair μ F v

structure StationaryBinary (μ : Measure Ω) (F : Ω → Site → ℝ) : Prop where
  binary : ∀ ω, BinaryField (F ω)
  coord : ∀ p, Measurable (fun ω => F ω p)
  mean : ∀ p, (∫ ω, F ω p ∂μ) = lawDensity μ F
  pair : ∀ p q, (∫ ω, F ω p * F ω q ∂μ) = lawPair μ F (q-p)

def blockAt (η : Site → ℝ) (x : Site) : ℝ :=
  η x + η (x+(1,0)) + η (x+(0,1)) + η (x+(1,1))

def defectAt (η : Site → ℝ) (x : Site) : ℝ :=
  (η (x+(2,0)) - η x)^2 + (η (x+(0,2)) - η x)^2 + (η (x+(2,-2)) - η x)^2

def lawLoss (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) : ℝ :=
  ∫ ω, (blockAt (F ω) 0 - (m:ℝ))^2 ∂μ

def lawDefect (μ : Measure Ω) (F : Ω → Site → ℝ) : ℝ :=
  ∫ ω, defectAt (F ω) 0 ∂μ

def LawCrystals (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ A ∈ motifs m, F ω = periodicLift (localOcc A)

theorem defectAt_nonneg (η : Site → ℝ) (p : Site) : 0 ≤ defectAt η p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem lawLoss_nonneg (μ : Measure Ω) (F : Ω → Site → ℝ) (m : ℕ) :
    0 ≤ lawLoss μ F m := integral_nonneg (fun _ => sq_nonneg _)

theorem lawDefect_nonneg (μ : Measure Ω) (F : Ω → Site → ℝ) :
    0 ≤ lawDefect μ F := integral_nonneg (fun ω => defectAt_nonneg (F ω) _)

theorem unit_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ) :
    (∫ _ω : Ω, r ∂μ) = r := by simp

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem coord_integrable (p : Site) : Integrable (fun ω => F ω p) μ := by
  refine (integrable_const (1:ℝ)).mono' (h.coord p).aestronglyMeasurable ?_
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg ((h.binary ω).bounds _).1]
  exact ((h.binary ω).bounds p).2

theorem pair_integrable (p q : Site) : Integrable (fun ω => F ω p * F ω q) μ := by
  refine (integrable_const (1:ℝ)).mono' ((h.coord p).mul (h.coord q)).aestronglyMeasurable ?_
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg ((h.binary ω).product _ _).1]
  exact ((h.binary ω).product p q).2

theorem pair_bounds (v : Site) : 0 ≤ lawPair μ F v ∧ lawPair μ F v ≤ 1 := by
  constructor
  · exact integral_nonneg fun ω => ((h.binary ω).product _ _).1
  · exact (integral_mono (h.pair_integrable 0 v) (integrable_const (1:ℝ))
      (fun ω => ((h.binary ω).product _ _).2)).trans_eq (unit_integral μ 1)

theorem pair_summable (hs : Summable V) : Summable (fun v => V v * lawPair μ F v) :=
  summable_weighted h.pair_bounds hs

theorem density_integrable (n : ℕ) : Integrable (fun ω => openDensity n (F ω)) μ :=
  (integrable_finset_sum (boxSites n) (fun x _ => h.coord_integrable x)).div_const _

theorem density_expectation (n : ℕ) :
    (∫ ω, openDensity n (F ω) ∂μ) = lawDensity μ F := by
  simp only [openDensity,boxMean]
  rw [integral_div,integral_finset_sum _ (fun x _ => h.coord_integrable x)]
  simp only [h.mean,Finset.sum_const,nsmul_eq_mul,← boxVolume_eq,
    mul_div_cancel_left₀ _ (boxVolume_pos n).ne']

theorem open_integrable (V : Site → ℝ) (n : ℕ) :
    Integrable (fun ω => openEnergy n V (F ω)) μ :=
  (integrable_finset_sum (boxSites n) fun x _ =>
    integrable_finset_sum (boxSites n) (fun y _ =>
      (h.pair_integrable x y).const_mul (V (y-x)))).div_const _

theorem energy_expectation (V : Site → ℝ) (n : ℕ) :
    (∫ ω, openEnergy n V (F ω) ∂μ) =
      openEnergy n (fun v => V v * lawPair μ F v) (fun _ => 1) := by
  unfold openEnergy
  rw [integral_div,integral_finset_sum _ (fun x _ =>
    integrable_finset_sum _ (fun y _ => (h.pair_integrable x y).const_mul (V (y-x))))]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finset_sum _ (fun y _ => (h.pair_integrable x y).const_mul (V (y-x)))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_const_mul,h.pair,one_mul,mul_one]

theorem energy_limit (hs : Summable V) :
    Tendsto (fun n => ∫ ω, openEnergy n V (F ω) ∂μ) atTop (𝓝 (lawEnergy μ F V)) := by
  let g : Cell 1 → ℝ := fun _ => 1
  have hg : IsBinary g := fun _ => Or.inr rfl
  have he := periodic_openEnergy (h.pair_summable hs) hg
  have hv : volume 1 = 1 := by rw [volume_eq]; norm_num
  have hc (v : Cell 1) : corr g v = 1 := by
    simp only [g,corr,mul_one,Finset.sum_const,card_univ,nsmul_eq_mul]
    rw [show (Fintype.card (Cell 1) : ℝ) = 1 from hv]
  simp only [energy,hc,mul_one,hv,div_one] at he
  refine he.congr ?_
  exact fun n => (h.energy_expectation _ n).symm

end StationaryBinary
end Stripe
