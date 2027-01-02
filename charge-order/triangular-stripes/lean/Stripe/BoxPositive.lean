import Stripe.LocalEmbed
import Stripe.KUnified
import Stripe.BoxComparisons

/-!
# Positivity of the finite open Gaussian form on real-valued fields

Embed any fixed finite field by adding the values in each congruence
class. Collisions disappear for the field and for each fixed translate
as the period grows. A summable majorant controls the correlation sum.
The positive K-point minimum gives a quantitative bound for every box.
-/
noncomputable section
namespace Stripe
namespace BoxPositive
open Finset Filter Topology Local

def embed (n : ℕ) (η : Site → ℝ) (m : ℕ) (q : Cell (size m)) : ℝ :=
  ∑ x ∈ boxSites n, if red (size m) x = q then η x else 0

def totalAbs (n : ℕ) (η : Site → ℝ) : ℝ := ∑ x ∈ boxSites n, |η x|

theorem embed_bound (n : ℕ) (η : Site → ℝ) (m : ℕ) (q : Cell (size m)) :
    |embed n η m q| ≤ totalAbs n η := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem embed_corr (n : ℕ) (η : Site → ℝ) (m : ℕ) (v : Site) :
    corr (embed n η m) (red (size m) v) =
      ∑ x ∈ boxSites n, η x * embed n η m (red (size m) (x+v)) := by
  let f := fun q => embed n η m (q + red (size m) v)
  change (∑ q, (∑ x ∈ boxSites n, if red (size m) x = q then η x else 0)*f q) = _
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Fintype.sum_ite_eq,red_plus]

theorem corr_bound (n : ℕ) (η : Site → ℝ) (m : ℕ) (v : Site) :
    |corr (embed n η m) (red (size m) v)| ≤ totalAbs n η ^ 2 := by
  rw [embed_corr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ boxSites n, |η x| * totalAbs n η :=
      sum_le_sum (fun _ _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (embed_bound _ _ _ _) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,pow_two]; rfl

theorem corr_eventually (n : ℕ) (η : Site → ℝ) (v : Site) :
    ∀ᶠ m in atTop, corr (embed n η m) (red (size m) v) = openCorr n η v := by
  let B := boxSites n
  let S := B ∪ B.image (fun x => x+v)
  filter_upwards [eventual_injective S] with m hi
  rw [embed_corr,openCorr]
  apply sum_congr rfl
  intro x hx
  have hm : x+v ∈ S := mem_union_right _ (mem_image_of_mem (fun x => x+v) hx)
  have hq : embed n η m (red (size m) (x+v)) =
      if x+v ∈ boxSites n then η (x+v) else 0 := by
    unfold embed
    have he (y : Site) (hy : y ∈ boxSites n) :
        red (size m) y = red (size m) (x+v) ↔ y=x+v :=
      ⟨fun h => hi (mem_union_left _ hy) hm h, fun e => congrArg _ e⟩
    rw [sum_congr rfl (g := fun y => if y = x+v then η y else 0)
      (fun y hy => if_congr (he y hy) rfl rfl), Finset.sum_ite_eq']
  rw [hq,mul_ite_zero]

theorem energy_limit (n : ℕ) (η : Site → ℝ) {V : Site → ℝ} (hs : Summable V) :
    Tendsto (fun m => energy V (embed n η m) / boxVolume n) atTop
      (𝓝 (openEnergy n V η)) := by
  rw [openEnergy_tsum]
  simp_rw [← mul_div_assoc]
  have he : Tendsto (fun m => energy V (embed n η m)) atTop
      (𝓝 (∑' v, V v * openCorr n η v)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun m v =>
      V v * corr (embed n η m) (red (size m) v)) (g := fun v => V v * openCorr n η v)
      (hs.abs.mul_right (totalAbs n η ^ 2)) ?_ ?_
    · intro v
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [corr_eventually n η v] with m hm
      rw [hm]
    · apply Eventually.of_forall
      intro m v
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (corr_bound _ _ _ _) (abs_nonneg _)
  rw [tsum_div_const]
  exact he.div_const _

theorem torus_lower {t : ℝ} (ht : 0 < t) {L : ℕ} [NeZero L] (f : Cell L → ℝ) :
    theta t Kx Ky * corr f 0 ≤ energy (gauss t) f := by
  rw [energy_fourier (gauss_summable ht),← total_mass,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have h := (le_add_of_nonneg_right (mul_nonneg (cornerMargin_pos ht).le
    (K.X_nonneg (mode k.1) (mode k.2)))).trans (corner_supports ht (mode k.1) (mode k.2))
  rw [mul_comm (theta _ _ _)]
  exact mul_le_mul_of_nonneg_left h (mass_nonneg _ _)

end BoxPositive

open Finset Filter Topology BoxPositive Local

theorem open_gaussian_lower (n : ℕ) {t : ℝ} (ht : 0 < t) (η : Site → ℝ) :
    theta t Kx Ky * (∑ x ∈ boxSites n, η x ^ 2) / boxVolume n ≤
      openEnergy n (gauss t) η := by
  refine ge_of_tendsto (BoxPositive.energy_limit n η (gauss_summable ht)) ?_
  filter_upwards [corr_eventually n η 0] with m hm
  simp only [show red (size m) 0 = 0 by simp [red],openCorr,add_zero] at hm
  have h0 : corr (embed n η m) 0 = ∑ x ∈ boxSites n, η x ^ 2 := by
    refine hm.trans ?_
    apply sum_congr rfl
    intro x hx
    rw [if_pos hx,pow_two]
  rw [← h0]
  exact div_le_div_of_nonneg_right (torus_lower ht _) (boxVolume_pos n).le

theorem open_gaussian_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) (η : Site → ℝ) :
    0 ≤ openEnergy n (gauss t) η :=
  le_trans (div_nonneg
    (mul_nonneg (K.thetaK_pos ht).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (boxVolume_pos n).le) (open_gaussian_lower n ht η)

end Stripe
