import Stripe.NeutralBoxSupport

/-!
# Finite-size bounds for open neutralized inverse powers

The only surface loss comes from nearest- and second-neighbour bonds
across the artificial seams of the restricted torus.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set
namespace NeutralBox
variable {s t : ℝ} {η : Site → ℝ}

def var (n : ℕ) (η : Site → ℝ) := openDensity n η * (1-openDensity n η)

def slack (n : ℕ) (η : Site → ℝ) (k : ℝ) := NN (restrictBox n η) / boxVolume n -
  3 * (openDensity n η)^2 + k * var n η / 2 - edge n 1

def mismatch (n : ℕ) (η : Site → ℝ) := defects (restrictBox n η) / (4*boxVolume n) - edge n 2/2

theorem contrast_nn {L : ℕ} [NeZero L] (f : Cell L → ℝ) :
    NN (contrast f) = NN f - 3*volume L*density f^2 := by
  simp only [NN,contrast_corr]
  ring

theorem contrast_defects {L : ℕ} [NeZero L] (f : Cell L → ℝ) :
    defects (contrast f) = defects f := by
  simp only [defects,diffSq_eq,contrast_corr,sub_sub_sub_cancel_right]

theorem free_heat {x y k a b : ℝ} (ht : 0 < t)
    (hc : ∀ u v, theta t x y + a*(nn u v + k) + b*defect u v ≤ theta t u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : BinaryField η) (n : ℕ) :
    (theta t x y - 1) * var n η + a * (2*slack n η k) +
      b * (2*mismatch n η) ≤ heat n η t := by
  have hsup (u v : ℝ) : theta t x y + a*k + a*nn u v + b*defect u v ≤
      symbol (gauss t) u v := by
    refine le_trans ?_ (hc u v)
    exact le_of_eq (by ring)
  have hu := centered_free (gauss_summable ht) hsup ha hb h n
  rw [contrast_corr,(h.restrict n).corr_zero,contrast_nn,contrast_defects,density_restrict] at hu
  rw [heat_eq h,le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) hu
  unfold slack mismatch var boxVolume
  have hv := volume_pos (n+1)
  field_simp
  ring

theorem free_bound {x y k : ℝ} {A B : ℝ → ℝ} (hs : 0 < s)
    (hxy : Neutral.away x y)
    (ha : IntegrableOn (fun t => powerWeight s t * A t) (Ioi 0))
    (hb : IntegrableOn (fun t => powerWeight s t * B t) (Ioi 0))
    (hpa : ∀ t, 0 < t → 0 ≤ A t) (hpb : ∀ t, 0 < t → 0 ≤ B t)
    (hc : ∀ t, 0 < t → ∀ u v, theta t x y + A t*(nn u v + k) +
      B t*defect u v ≤ theta t u v)
    (h : BinaryField η) (n : ℕ) :
    neutralSymbol s x y * var n η / 2 + neutralAverage s A * slack n η k +
      neutralAverage s B * mismatch n η ≤ neutralOpenEnergy s n η := by
  have hm := Integrable.mul_const (Neutral.integrable_mode hs hxy) (var n η)
  have h1 := Integrable.mul_const ha (2*slack n η k)
  have h2 := Integrable.mul_const hb (2*mismatch n η)
  have hu := setIntegral_mono_on ((hm.add h1).add h2) (heat_transform hs n η).1
    measurableSet_Ioi (by
      intro t ht
      have hx := mul_le_mul_of_nonneg_left
        (free_heat ht (hc t ht) (hpa t ht) (hpb t ht) h n) (powerWeight_pos hs ht).le
      simpa only [mul_add,mul_assoc] using hx)
  rw [integral_add' (hm.add h1) h2,integral_add' hm h1,integral_mul_const,integral_mul_const,
    integral_mul_const,(heat_transform hs n η).2] at hu
  unfold neutralSymbol neutralAverage
  linarith only [hu]

theorem edge_one (n : ℕ) : edge n 1 ≤ 4 / ((n+1:ℕ):ℝ) := by
  simpa using edge_le n 1

theorem edge_two (n : ℕ) : edge n 2 ≤ 8 / ((n+1:ℕ):ℝ) := by
  have he := edge_le n 2
  norm_num at he ⊢
  exact he

end NeutralBox
open NeutralBox
variable {s : ℝ} {η : Site → ℝ}

/-- Explicit O(1/L) surface correction, valid for every side and every field. -/
theorem neutral_box_bound (hs : 0 < s) (h : BinaryField η) (n : ℕ) :
    neutralFloor s (openDensity n η) +
    neutralSlope s * (NN (restrictBox n η) / boxVolume n + openDensity n η -
      4*(openDensity n η)^2) +
    neutralConstant s * defects (restrictBox n η) / boxVolume n ≤
      neutralOpenEnergy s n η + (4*neutralSlope s + 16*neutralConstant s) / ((n+1:ℕ):ℝ) := by
  have hu := free_bound (k := 2) hs Neutral.away_M
    (A := gaussianSlope) (B := gaussianMargin) (Neutral.slope_weight hs).1
    (Neutral.margin_weight hs).1 (fun _ ht => (gaussianSlope_pos ht).le)
    (fun _ ht => (gaussianMargin_pos ht).le) (fun _ ht => gaussian_supports ht) h n
  have h1 := mul_le_mul_of_nonneg_left (edge_one n) (neutralSlope_pos hs).le
  have h2 := mul_le_mul_of_nonneg_left (edge_two n) (neutralConstant_pos hs).le
  unfold slack mismatch var at hu
  rw [div_mul_eq_div_div] at hu
  unfold neutralFloor neutralSlope neutralConstant at *
  linear_combination hu + h1 + 2*h2

end Stripe
