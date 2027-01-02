import Stripe.Full
import Stripe.Law
import Stripe.KLaw

/-!
# Integer-valued fields with stationary first and second moments

A deterministic cap is sufficient. The argument in fact requires only
a finite second moment at each site. Neither stationarity of higher
moments nor convergence of the density in individual samples is needed.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → Site → ℝ} {R : ℕ}

structure IntegerStationary (μ : Measure Ω) (F : Ω → Site → ℝ) : Prop where
  nat : ∀ ω x, ∃ i : ℕ, F ω x = (i:ℝ)
  coord : ∀ x, Measurable (fun ω => F ω x)
  second : ∀ x, Integrable (fun ω => F ω x ^ 2) μ
  mean : ∀ p, (∫ ω, F ω p ∂μ) = lawDensity μ F
  pair : ∀ p q, (∫ ω, F ω p * F ω q ∂μ) = lawPair μ F (q-p)

structure OccupationLaw (μ : Measure Ω) (F : Ω → Site → ℝ) (R : ℕ) : Prop where
  positive : 1 ≤ R
  nat : ∀ ω x, ∃ i : ℕ, F ω x = (i:ℝ)
  cap : ∀ ω x, F ω x ≤ (R:ℝ)
  coord : ∀ x, Measurable (fun ω => F ω x)
  mean : ∀ p, (∫ ω, F ω p ∂μ) = lawDensity μ F
  pair : ∀ p q, (∫ ω, F ω p * F ω q ∂μ) = lawPair μ F (q-p)

theorem OccupationLaw.integer [IsProbabilityMeasure μ] (h : OccupationLaw μ F R) :
    IntegerStationary μ F := by
  refine ⟨h.nat,h.coord,?_,h.mean,h.pair⟩
  intro p
  refine (integrable_const ((R:ℝ)^2)).mono'
    ((h.coord p).pow_const (2:ℕ)).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hn : 0 ≤ F ω p := by
    obtain ⟨i,hi⟩ := h.nat ω p
    rw [hi]; positivity
  exact pow_le_pow_left₀ hn (h.cap ω p) _

def lawDoublons (μ : Measure Ω) (F : Ω → Site → ℝ) := lawPair μ F 0 - lawDensity μ F

namespace IntegerStationary
variable (h : IntegerStationary μ F)
include h

theorem nonneg (ω : Ω) (p : Site) : 0 ≤ F ω p := by
  obtain ⟨i,hi⟩ := h.nat ω p
  rw [hi]; positivity

theorem pair_count (ω : Ω) (p : Site) : 0 ≤ F ω p ^ 2 - F ω p := by
  obtain ⟨i,hi⟩ := h.nat ω p
  rw [hi,sub_nonneg]
  exact_mod_cast Int.le_self_sq (i:ℤ)

theorem restriction (n : ℕ) (ω : Ω) : IsOccupation (restrictBox n (F ω)) :=
  fun x => h.nat ω (boxPoint n x)

theorem coord_integrable (p : Site) : Integrable (fun ω => F ω p) μ := by
  refine (h.second p).mono' (h.coord p).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_of_nonneg (h.nonneg ω p)]
  exact sub_nonneg.mp (h.pair_count ω p)

theorem pair_integrable (p q : Site) : Integrable (fun ω => F ω p * F ω q) μ := by
  refine ((h.second p).add (h.second q)).mono' ((h.coord p).mul
    (h.coord q)).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg ω p) (h.nonneg ω q))]
  change _ ≤ F ω p ^ 2 + F ω q ^ 2
  nlinarith only [sq_nonneg (F ω p-F ω q),sq_nonneg (F ω p),sq_nonneg (F ω q)]

theorem second_mean (x : Site) : (∫ ω, F ω x ^ 2 ∂μ) = lawPair μ F 0 := by
  simpa only [sq,sub_self] using h.pair x x

theorem pair_range (v : Site) : 0 ≤ lawPair μ F v ∧ lawPair μ F v ≤ lawPair μ F 0 := by
  refine ⟨integral_nonneg (fun ω => mul_nonneg (h.nonneg ω 0) (h.nonneg ω v)),?_⟩
  have hu := integral_mono ((h.pair_integrable 0 v).const_mul 2)
    ((h.second 0).add (h.second v)) (by
      intro ω
      change 2 * (F ω 0 * F ω v) ≤ F ω 0 ^ 2 + F ω v ^ 2
      nlinarith only [sq_nonneg (F ω 0-F ω v)])
  rw [integral_const_mul,integral_add' (h.second 0) (h.second v),h.second_mean,h.second_mean] at hu
  unfold lawPair at *
  linarith only [hu]

theorem count_mean (p : Site) :
    (∫ ω, (F ω p ^ 2 - F ω p) ∂μ) = lawDoublons μ F := by
  rw [integral_sub (h.second p) (h.coord_integrable p),h.second_mean,h.mean]
  rfl

theorem count_nonneg : 0 ≤ lawDoublons μ F :=
  (integral_nonneg (fun ω => h.pair_count ω 0)).trans_eq (h.count_mean 0)

theorem ae_binary (hc : lawDoublons μ F = 0) : ∀ᵐ ω ∂μ, BinaryField (F ω) := by
  unfold BinaryField
  rw [ae_all_iff]
  intro x
  have he : ∀ᵐ ω ∂μ, F ω x ^ 2 - F ω x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => h.pair_count ω x)
      ((h.second x).sub (h.coord_integrable x))).mp ((h.count_mean x).trans hc)
  filter_upwards [he] with ω hω
  have hz : F ω x * (F ω x - 1) = 0 := by linarith only [hω]
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

theorem binary_version (hb : ∀ᵐ ω ∂μ, BinaryField (F ω)) :
    ∃ G : Ω → Site → ℝ, StationaryBinary μ G ∧ F =ᵐ[μ] G ∧
      lawDensity μ G = lawDensity μ F ∧ ∀ V, lawEnergy μ G V = lawEnergy μ F V := by
  let G := fun (ω : Ω) (x : Site) => if F ω x = 1 then (1:ℝ) else 0
  have he : F =ᵐ[μ] G := by
    filter_upwards [hb] with ω hw
    funext x
    rcases hw x with h1|h1 <;> simp [G,h1]
  have hd (x : Site) : (∫ ω, G ω x ∂μ) = ∫ ω, F ω x ∂μ :=
    integral_congr_ae (he.mono fun _ he' => congrFun he'.symm x)
  have hp (x y : Site) : (∫ ω, G ω x * G ω y ∂μ) = ∫ ω, F ω x * F ω y ∂μ :=
    integral_congr_ae (he.mono fun _ he' => congrArg (fun f : Site → ℝ => f x * f y) he'.symm)
  have hm (x : Site) : Measurable (fun ω => G ω x) :=
    Measurable.ite (measurableSet_eq_fun (h.coord x) measurable_const)
      measurable_const measurable_const
  refine ⟨G,⟨?_,hm,?_,?_⟩,he,hd 0,?_⟩
  · intro ω x
    unfold G
    split <;> simp
  · intro x
    exact (hd x).trans ((h.mean x).trans (hd 0).symm)
  · intro x y
    exact (hp x y).trans ((h.pair x y).trans (hp 0 _).symm)
  · intro V
    exact tsum_congr fun v => congrArg (V v * ·) (hp 0 v)

end IntegerStationary
end Stripe
