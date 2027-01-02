import Stripe.LawDefs

/-!
# Translation covariance of the block and double-step penalties

Only moments of degree at most two are used. All equalities of
expectations include an integrability proof.
-/
noncomputable section
namespace Stripe
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → Site → ℝ}
variable {X Y Z : Site → Ω → ℝ}

structure SameAverage (μ : Measure Ω) (X : Site → Ω → ℝ) : Prop where
  integrable : ∀ p, Integrable (X p) μ
  mean : ∀ p, (∫ ω, X p ω ∂μ) = ∫ ω, X 0 ω ∂μ

theorem SameAverage.add (hx : SameAverage μ X) (hy : SameAverage μ Y) :
    SameAverage μ (fun p ω => X p ω + Y p ω) := by
  refine ⟨fun p => (hx.integrable p).add (hy.integrable p),?_⟩
  intro p
  rw [integral_add (hx.integrable p) (hy.integrable p), hx.mean p,hy.mean p,
    integral_add (hx.integrable 0) (hy.integrable 0)]

theorem SameAverage.sub (hx : SameAverage μ X) (hy : SameAverage μ Y) :
    SameAverage μ (fun p ω => X p ω - Y p ω) := by
  refine ⟨fun p => (hx.integrable p).sub (hy.integrable p),?_⟩
  intro p
  rw [integral_sub (hx.integrable p) (hy.integrable p), hx.mean p,hy.mean p,
    integral_sub (hx.integrable 0) (hy.integrable 0)]

theorem SameAverage.scale (hx : SameAverage μ X) (r : ℝ) :
    SameAverage μ (fun p ω => r * X p ω) := by
  refine ⟨fun p => (hx.integrable p).const_mul _,?_⟩
  intro p
  rw [integral_const_mul, integral_const_mul,hx.mean p]

def SameProduct (μ : Measure Ω) (X Y : Site → Ω → ℝ) : Prop :=
  SameAverage μ (fun p ω => X p ω * Y p ω)

namespace SameProduct

theorem swap (h : SameProduct μ X Y) : SameProduct μ Y X := by
  unfold SameProduct at *
  simpa only [mul_comm] using h

theorem addLeft (hx : SameProduct μ X Z) (hy : SameProduct μ Y Z) :
    SameProduct μ (fun p ω => X p ω + Y p ω) Z := by
  unfold SameProduct at *
  simp only [add_mul]
  exact hx.add hy

theorem subLeft (hx : SameProduct μ X Z) (hy : SameProduct μ Y Z) :
    SameProduct μ (fun p ω => X p ω - Y p ω) Z := by
  unfold SameProduct at *
  simp only [sub_mul]
  exact hx.sub hy

theorem addRight (hx : SameProduct μ X Y) (hz : SameProduct μ X Z) :
    SameProduct μ X (fun p ω => Y p ω + Z p ω) := (hx.swap.addLeft hz.swap).swap

theorem subRight (hx : SameProduct μ X Y) (hz : SameProduct μ X Z) :
    SameProduct μ X (fun p ω => Y p ω - Z p ω) := (hx.swap.subLeft hz.swap).swap

theorem sq (h : SameProduct μ X X) : SameAverage μ (fun p ω => (X p ω)^2) := by
  simp only [pow_two]
  exact h

end SameProduct

namespace StationaryBinary
variable [IsProbabilityMeasure μ]
variable (h : StationaryBinary μ F)
include h

theorem shifted_mean (x : Site) : SameAverage μ (fun p ω => F ω (p+x)) := by
  exact ⟨fun _ => h.coord_integrable _,fun p =>
    (h.mean (p+x)).trans (h.mean (0+x)).symm⟩

theorem shifted_product (x y : Site) :
    SameProduct μ (fun p ω => F ω (p+x)) (fun p ω => F ω (p+y)) := by
  refine ⟨fun p => h.pair_integrable _ _,?_⟩
  intro p
  rw [h.pair,h.pair,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

theorem shifted_block_product (m : ℕ) (x : Site) :
    SameProduct μ (fun p ω => blockAt (F ω) p - m) (fun p ω => F ω (p+x)) := by
  have hc : SameProduct μ (fun _ _ => (m:ℝ)) (fun p ω => F ω (p+x)) :=
    (h.shifted_mean x).scale _
  have hq := ((((h.shifted_product 0 x).addLeft (h.shifted_product (1,0) x)).addLeft
    (h.shifted_product (0,1) x)).addLeft (h.shifted_product (1,1) x)).subLeft hc
  simpa only [add_zero,blockAt] using hq

theorem block_mean (m : ℕ) : SameAverage μ (fun p ω => blockAt (F ω) p - (m:ℝ)) := by
  have hc : SameAverage μ (fun _ _ => (m:ℝ)) := ⟨fun _ => integrable_const _, fun _ => rfl⟩
  have hq := ((((h.shifted_mean 0).add (h.shifted_mean (1,0))).add
    (h.shifted_mean (0,1))).add (h.shifted_mean (1,1))).sub hc
  simpa only [add_zero,blockAt] using hq

theorem block_square (m : ℕ) :
    SameAverage μ (fun p ω => (blockAt (F ω) p - (m:ℝ))^2) := by
  have hc : SameProduct μ (fun p ω => blockAt (F ω) p - m) (fun _ _ => (m:ℝ)) :=
    SameProduct.swap ((h.block_mean m).scale _)
  have hq := ((((h.shifted_block_product m 0).addRight (h.shifted_block_product m (1,0))).addRight
    (h.shifted_block_product m (0,1))).addRight (h.shifted_block_product m (1,1))).subRight hc
  apply SameProduct.sq
  simpa only [add_zero,blockAt] using hq

theorem jump_square (v : Site) :
    SameAverage μ (fun p ω => (F ω (p+v) - F ω p)^2) := by
  have hq := ((h.shifted_product v v).subLeft (h.shifted_product 0 v)).subRight
    ((h.shifted_product v 0).subLeft (h.shifted_product 0 0))
  simpa only [add_zero] using hq.sq

theorem defect_mean : SameAverage μ (fun p ω => defectAt (F ω) p) :=
  ((h.jump_square (2,0)).add (h.jump_square (0,2))).add (h.jump_square (2,-2))

end StationaryBinary

end Stripe
