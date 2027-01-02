import Stripe.LocalNeutralDiff
import Stripe.NeutralCoefficients

/-!
# Neutral finite rearrangements for all inverse powers

The heat integral of the Gaussian energy change is finite for every
s>0, including 1/r at s=1/2. At fixed charge the constant background
cancels. The formula reduces to a finite quadratic form and one scalar
M-point integral. The physical energy counts each pair once.
-/

noncomputable section
namespace Stripe
namespace Local
open Real MeasureTheory Set Finset

def neutralCost (s : ℝ) (A : Motif) (d : Site → ℝ) : ℝ :=
  (∫ t : ℝ in Ioi 0, powerWeight s t * deltaEnergy (gauss t) A d) / 2

variable {s : ℝ} {A : Motif} {d : Site → ℝ}

private def atom (s : ℝ) (p : Site) (t : ℝ) : ℝ := powerWeight s t * offsite (gauss t) p

private theorem atom_integral (hs : 0 < s) (p : Site) :
    IntegrableOn (atom s p) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), atom s p t) = powerLaw s p := by
  unfold atom
  by_cases h : p = 0
  · subst p
    simp [offsite,powerLaw_zero hs]
  · simpa only [offsite,if_neg h] using
      And.intro (power_offsite hs p h).1 (power_offsite hs p h).2.symm

private def row (s : ℝ) (S : Finset Site) (d : Site → ℝ) (p : Site) (t : ℝ) : ℝ :=
  d p * (∑ q ∈ S, d q * atom s (q-p) t)

private theorem row_integral (hs : 0 < s) (S : Finset Site) (d : Site → ℝ) (p : Site) :
    IntegrableOn (row s S d p) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, row s S d p t) = d p * (∑ q ∈ S, d q * powerLaw s (q-p)) := by
  let f := fun q t => d q * atom s (q-p) t
  have h (q : Site) (_ : q ∈ S) : IntegrableOn (f q) (Ioi 0) :=
    Integrable.const_mul (atom_integral hs (q-p)).1 _
  refine ⟨Integrable.const_mul (integrable_finset_sum S h) _,?_⟩
  change (∫ t : ℝ in Ioi 0, d p * ∑ q ∈ S, f q t) = _
  rw [integral_const_mul, integral_finset_sum S h]
  simp only [f,integral_const_mul,fun x => (atom_integral hs x).2]

theorem quadratic_integral (hs : 0 < s) (S : Finset Site) (d : Site → ℝ) :
    IntegrableOn (fun t => powerWeight s t * editQuadratic S d (offsite (gauss t))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, powerWeight s t * editQuadratic S d (offsite (gauss t))) =
      editQuadratic S d (powerLaw s) := by
  have h (p : Site) (_ : p ∈ S) : IntegrableOn (row s S d p) (Ioi 0) :=
    (row_integral hs S d p).1
  have he : (fun t => powerWeight s t * editQuadratic S d (offsite (gauss t))) =
      (fun t => ∑ p ∈ S, row s S d p t) := by
    funext t
    unfold editQuadratic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_left_comm,Finset.mul_sum]
    unfold row atom
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he]
  refine ⟨integrable_finset_sum S h,?_⟩
  rw [integral_finset_sum S h]
  exact Finset.sum_congr rfl (fun p _ => (row_integral hs S d p).2)

theorem Edit.neutral_integral (hd : Edit A d) (hz : (∑' p, d p) = 0) (hs : 0 < s) :
    IntegrableOn (fun t => powerWeight s t * deltaEnergy (gauss t) A d) (Ioi 0) ∧
    neutralCost s A d =
      (editQuadratic hd.sites d (powerLaw s) -
        neutralSymbol s π 0 * editSquare hd.sites d) / 2 := by
  let q := fun t => powerWeight s t * editQuadratic hd.sites d (offsite (gauss t))
  let r := fun t => powerWeight s t * (theta t π 0 - 1) * editSquare hd.sites d
  have hq : IntegrableOn q (Ioi 0) := (quadratic_integral hs hd.sites d).1
  have hr : IntegrableOn r (Ioi 0) :=
    Integrable.mul_const (Neutral.integrable_mode hs Neutral.away_M) _
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      powerWeight s t * deltaEnergy (gauss t) A d = q t - r t := by
    unfold q r
    rw [hd.gaussian_difference hz ht,mul_sub,mul_assoc]
  constructor
  · refine (Integrable.sub hq hr).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (he t ht).symm
  · unfold neutralCost
    have he' : (∫ t : ℝ in Ioi 0, powerWeight s t * deltaEnergy (gauss t) A d) =
        ∫ t : ℝ in Ioi 0, (q t - r t) :=
      setIntegral_congr_fun measurableSet_Ioi he
    rw [he',integral_sub hq hr]
    unfold q r
    rw [(quadratic_integral hs hd.sites d).2,integral_mul_const]
    rfl

theorem Edit.neutral_excess (hd : Edit A d) (hz : (∑' p, d p) = 0)
    (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3) (hs : 0 < s) :
    neutralConstant s * totalDefect A d ≤ neutralCost s A d := by
  let u := totalDefect A d / 2
  have hm : IntegrableOn (fun t => powerWeight s t * gaussianMargin t * u) (Ioi 0) :=
    Integrable.mul_const (Neutral.margin_weight hs).1 _
  have he := setIntegral_mono_on hm (hd.neutral_integral hz hs).1 measurableSet_Ioi (by
    intro t ht
    have hx := hd.excess hz h1 h3 (gauss_summable ht) (gauss_equalM _)
      (gaussianSlope_pos ht).le (gaussian_supports ht)
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hx (powerWeight_pos hs ht).le])
  rw [integral_mul_const] at he
  unfold u at he
  unfold neutralConstant neutralAverage neutralCost
  linarith only [he]

end Local

theorem local_neutral_stability {s : ℝ} (hs : 0 < s) {A : Motif} {d : Site → ℝ}
    (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3) (hd : Local.Edit A d) (hz : (∑' p, d p) = 0)
    (hne : d ≠ 0) :
    12 * neutralConstant s ≤ Local.neutralCost s A d ∧ 0 < Local.neutralCost s A d := by
  have h := (mul_le_mul_of_nonneg_left (hd.total_lower hz hne)
    (neutralConstant_pos hs).le).trans (hd.neutral_excess hz h1 h3 hs)
  rw [mul_comm _ (12:ℝ)] at h
  exact ⟨h,lt_of_lt_of_le (mul_pos (by norm_num) (neutralConstant_pos hs)) h⟩

end Stripe
