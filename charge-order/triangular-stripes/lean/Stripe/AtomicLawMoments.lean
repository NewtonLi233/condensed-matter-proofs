import Stripe.AtomicLawCorr

/-!
# Quadratic penalties and expected multiplicity

The torus restriction preserves expected density and ordered on-site
pair count exactly. Double-step and triangle observables have the same
mean in every translate, using only moment stationarity.
-/
noncomputable section
namespace Stripe.IntegerStationary
open MeasureTheory Filter Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → Site → ℝ} (h : IntegerStationary μ F)
include h

theorem density_int (n : ℕ) :
    Integrable (fun ω => density (restrictBox n (F ω))) μ :=
  (integrable_finset_sum univ fun q _ => h.coord_integrable (boxPoint n q)).div_const _

theorem density_mean (n : ℕ) :
    (∫ ω, density (restrictBox n (F ω)) ∂μ) = lawDensity μ F := by
  simp only [density,restrictBox,Function.comp_apply]
  rw [integral_div,integral_finset_sum _ (fun _ _ => h.coord_integrable _)]
  simp only [h.mean,Finset.sum_const,nsmul_eq_mul,card_univ]
  exact mul_div_cancel_left₀ _ (volume_pos _).ne'

theorem pairs_int (n : ℕ) :
    Integrable (fun ω => doublons (restrictBox n (F ω)) / boxVolume n) μ :=
  (integrable_finset_sum univ fun q _ => Integrable.sub (h.second (boxPoint n q))
    (h.coord_integrable (boxPoint n q))).div_const _

theorem pairs_mean (n : ℕ) :
    (∫ ω, doublons (restrictBox n (F ω)) / boxVolume n ∂μ) = lawDoublons μ F := by
  simp only [doublons,restrictBox,Function.comp_apply]
  have hi (x : Site) : Integrable (fun ω => F ω x ^ 2 - F ω x) μ :=
    Integrable.sub (h.second x) (h.coord_integrable x)
  rw [integral_div,integral_finset_sum _ (fun _ _ => hi _)]
  simp only [h.count_mean,Finset.sum_const,nsmul_eq_mul,card_univ]
  exact mul_div_cancel_left₀ _ (volume_pos _).ne'

theorem shifted_mean (x : Site) : SameAverage μ (fun p ω => F ω (p+x)) :=
  ⟨fun _ => h.coord_integrable _,fun p => (h.mean (p+x)).trans (h.mean (0+x)).symm⟩

theorem shifted_product (x y : Site) :
    SameProduct μ (fun p ω => F ω (p+x)) (fun p ω => F ω (p+y)) := by
  refine ⟨fun _ => h.pair_integrable _ _,?_⟩
  intro p
  rw [h.pair,h.pair,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

theorem jump_square (v : Site) :
    SameAverage μ (fun p ω => (F ω (p+v) - F ω p)^2) := by
  have hh := ((h.shifted_product v v).subLeft (h.shifted_product 0 v)).subRight
    ((h.shifted_product v 0).subLeft (h.shifted_product 0 0))
  simpa only [add_zero] using hh.sq

theorem defect_mean : SameAverage μ (fun p ω => defectAt (F ω) p) :=
  ((h.jump_square (2,0)).add (h.jump_square (0,2))).add (h.jump_square (2,-2))

theorem three_product (x y z u : Site) (m : ℕ) :
    SameProduct μ (fun p ω => threeField (F ω) x y z m p) (fun p ω => F ω (p+u)) := by
  have hc : SameProduct μ (fun _ _ => (m:ℝ)) (fun p ω => F ω (p+u)) :=
    (h.shifted_mean u).scale _
  exact (((h.shifted_product x u).addLeft (h.shifted_product y u)).addLeft
    (h.shifted_product z u)).subLeft hc

variable [IsProbabilityMeasure μ]

theorem three_mean (x y z : Site) (m : ℕ) :
    SameAverage μ (fun p ω => threeField (F ω) x y z m p) := by
  have hc : SameAverage μ (fun _ _ => (m:ℝ)) := ⟨fun _ => integrable_const _,fun _ => rfl⟩
  exact (((h.shifted_mean x).add (h.shifted_mean y)).add (h.shifted_mean z)).sub hc

theorem three_square (x y z : Site) (m : ℕ) :
    SameAverage μ (fun p ω => (threeField (F ω) x y z m p)^2) := by
  have hc : SameProduct μ (fun p ω => threeField (F ω) x y z m p) (fun _ _ => (m:ℝ)) :=
    SameProduct.swap ((h.three_mean x y z m).scale _)
  exact ((((h.three_product x y z x m).addRight (h.three_product x y z y m)).addRight
    (h.three_product x y z z m)).subRight hc).sq

theorem triangle_mean (m : ℕ) :
    SameAverage μ (fun p ω => triLoss (F ω) (1,0) (0,1) m p) := by
  have he := (h.three_square 0 (1,0) (0,1) m).add
    (h.three_square (((1,0):Site)+(0,1)) (1,0) (0,1) m)
  simpa only [triLoss,triUp,triDown,threeField,add_zero,
    add_assoc _ ((1,0):Site) (0,1)] using he

end Stripe.IntegerStationary
