import Stripe.Power

/-!
# Screening by one conducting plane

An image at separation d contributes the same Riesz kernel with
squared distance Q + d².  The difference gains one inverse power
of Q and becomes summable in two dimensions for every s > 0.
In particular the Coulomb exponent s = 1/2 is allowed.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Set

def imagePower (s d : ℝ) (w : Site) : ℝ :=
  if w = 0 then 0 else (Q w : ℝ)^(-s) - ((Q w : ℝ)+d^2)^(-s)

def imageWeight (s d t : ℝ) : ℝ :=
  powerWeight s t * (1 - exp (-(d^2*t)))

theorem imageWeight_pos {s d t : ℝ} (hs : 0 < s) (hd : 0 < d) (ht : 0 < t) :
    0 < imageWeight s d t := by
  apply mul_pos (powerWeight_pos hs ht)
  exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

theorem imageWeight_le {s t : ℝ} (d : ℝ) (hs : 0 < s) (ht : 0 < t) :
    imageWeight s d t ≤ (s*d^2)*powerWeight (s+1) t := by
  have hw : 1 - exp (-(d^2*t)) ≤ d^2*t := by linarith [add_one_le_exp (-(d^2*t))]
  refine (mul_le_mul_of_nonneg_left hw (powerWeight_pos hs ht).le).trans_eq ?_
  simp only [powerWeight, add_sub_cancel_right, Real.rpow_sub_one ht.ne',
    Real.Gamma_add_one hs.ne']
  have hg := Real.Gamma_pos_of_pos hs
  field_simp
  ring

theorem imageWeight_diff (s d t : ℝ) (w : Site) :
    imageWeight s d t * gauss t w =
    powerWeight s t * exp (-t*(Q w : ℝ)) -
    powerWeight s t * exp (-t*((Q w:ℝ)+d^2)) := by
  rw [imageWeight, gauss, show -t*((Q w:ℝ)+d^2) =
    -(d^2*t) + -t*(Q w:ℝ) by ring, Real.exp_add]
  ring

theorem image_offsite {s : ℝ} (d : ℝ) (hs : 0 < s) (w : Site) (hw : w ≠ 0) :
    IntegrableOn (fun t => imageWeight s d t * gauss t w) (Ioi 0) ∧
    imagePower s d w = ∫ t in Ioi (0:ℝ), imageWeight s d t * gauss t w := by
  have hr := lattice_Q_pos_real hw
  have hr' : 0 < (Q w:ℝ)+d^2 := add_pos_of_pos_of_nonneg hr (sq_nonneg _)
  have hi := power_integrable hs hr
  have hi' := power_integrable hs hr'
  simp_rw [imageWeight_diff]
  constructor
  · exact Integrable.sub hi hi'
  · rw [imagePower,if_neg hw,integral_sub hi hi',power_laplace hs hr,power_laplace hs hr']

theorem imagePower_pos {s d : ℝ} {w : Site} (hs : 0 < s) (hd : 0 < d) (hw : w ≠ 0) :
    0 < imagePower s d w := by
  rw [imagePower,if_neg hw]
  exact sub_pos.mpr (rpow_lt_rpow_of_neg (lattice_Q_pos_real hw)
    (lt_add_of_pos_right _ (by positivity)) (by linarith))

theorem imagePower_le {s : ℝ} (d : ℝ) (hs : 0 < s) (w : Site) :
    imagePower s d w ≤ s*d^2 * powerLaw (s+1) w := by
  have hs' : 0 < s+1 := by positivity
  by_cases hw : w = 0
  · rw [hw,imagePower,if_pos rfl,powerLaw_zero hs',mul_zero]
  obtain ⟨hi,he⟩ := image_offsite d hs w hw
  obtain ⟨hj,hf⟩ := power_offsite hs' w hw
  rw [he,hf,← integral_const_mul]
  apply setIntegral_mono_on hi (Integrable.const_mul hj _) measurableSet_Ioi
  intro t ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (imageWeight_le d hs ht) (Real.exp_pos _).le

theorem imagePower_blend {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    GaussianBlend (imagePower s d) := by
  have hn (w : Site) : 0 ≤ imagePower s d w := by
    by_cases hw : w = 0
    · rw [hw,imagePower,if_pos rfl]
    exact (imagePower_pos hs hd hw).le
  have hsum := Summable.of_nonneg_of_le hn (imagePower_le d hs)
    ((power_summable (show 1 < s+1 by linarith)).mul_left (s*d^2))
  exact ⟨hsum,imagePower_pos hs hd (by decide),imageWeight s d,
    fun _ ht => (imageWeight_pos hs hd ht).le,image_offsite d hs⟩

/-- Single conducting plane. The distance of the charge to the plane is d/2. -/
def singleGate (d : ℝ) : Site → ℝ := imagePower (1/2) d

theorem singleGate_value (d : ℝ) (w : Site) (hw : w ≠ 0) :
    singleGate d w = 1 / √(Q w : ℝ) - 1 / √((Q w : ℝ) + d^2) := by
  have hq : 0 ≤ (Q w : ℝ) := lattice_Q_nonneg _
  simp only [singleGate,imagePower,if_neg hw,Real.rpow_neg hq,
    Real.rpow_neg (add_nonneg hq (sq_nonneg d)),Real.sqrt_eq_rpow,one_div]

theorem singleGate_blend {d : ℝ} (hd : 0 < d) : GaussianBlend (singleGate d) :=
  imagePower_blend (by norm_num) hd

theorem singleGate_summable {d : ℝ} (hd : 0 < d) : Summable (singleGate d) :=
  (singleGate_blend hd).1

end Stripe

