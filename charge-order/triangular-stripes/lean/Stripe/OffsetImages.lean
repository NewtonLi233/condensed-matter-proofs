import Stripe.OffsetPoisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Paired Coulomb images for an off-center sheet

Each summand is one positive image minus a negative image of the same
cell. The absolute integral of each pair is controlled by a telescoping
difference on its half-axis. No unpaired divergent series is evaluated.
-/

noncomputable section
namespace Stripe
open Real MeasureTheory Set Filter Finset

def offsetImage (d ξ : ℝ) (w : Site) (n : ℤ) : ℝ :=
  1 / √((Q w:ℝ) + 4*d^2*(n:ℝ)^2) -
  1 / √((Q w:ℝ) + 4*d^2*((n:ℝ)-ξ)^2)

namespace Offset

def leg (d : ℝ) (w : Site) (x t : ℝ) : ℝ :=
  powerWeight (1/2) t * exp (-t*((Q w:ℝ)+4*d^2*x^2))

def pair (d ξ : ℝ) (w : Site) (n : ℤ) (t : ℝ) : ℝ :=
  leg d w n t - leg d w ((n:ℝ)-ξ) t

def jump (d : ℝ) (w : Site) (n : ℕ) (t : ℝ) : ℝ :=
  leg d w n t - leg d w ((n:ℝ)+1) t

variable {d ξ t : ℝ} {w : Site}

theorem leg_integrable (hw : w ≠ 0) (d x : ℝ) :
    IntegrableOn (leg d w x) (Ioi 0) := by
  have hr := lattice_Q_pos_real hw
  exact power_integrable (by norm_num : (0:ℝ) < 1/2)
    (by positivity : 0 < (Q w:ℝ)+4*d^2*x^2)

theorem leg_integral (hw : w ≠ 0) (d x : ℝ) :
    (∫ t in Ioi 0, leg d w x t) = 1 / √((Q w:ℝ)+4*d^2*x^2) := by
  have hr := lattice_Q_pos_real hw
  have hs : 0 < (Q w:ℝ)+4*d^2*x^2 := by positivity
  unfold leg
  rw [power_laplace (by norm_num) hs, Real.sqrt_eq_rpow,Real.rpow_neg hs.le]
  simp only [one_div]

theorem pair_integrable (hw : w ≠ 0) (d ξ : ℝ) (n : ℤ) :
    IntegrableOn (pair d ξ w n) (Ioi 0) :=
  Integrable.sub (leg_integrable hw _ _) (leg_integrable hw _ _)

theorem pair_integral (hw : w ≠ 0) (d ξ : ℝ) (n : ℤ) :
    (∫ t in Ioi 0, pair d ξ w n t) = offsetImage d ξ w n := by
  unfold pair offsetImage
  rw [integral_sub (leg_integrable hw _ _) (leg_integrable hw _ _),
    leg_integral hw,leg_integral hw]

theorem leg_mono {a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    leg d w b t ≤ leg d w a t := by
  apply mul_le_mul_of_nonneg_left _ (powerWeight_pos (by norm_num) ht).le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by positivity))

theorem pair_right (h0 : 0 < ξ) (h1 : ξ < 1) (ht : 0 < t) (n : ℕ) :
    ‖pair d ξ w ((n:ℤ)+1) t‖ ≤ jump d w n t := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ha := leg_mono (d:=d) (w:=w) ht hn (by linarith : (n:ℝ) ≤ n+1-ξ)
  have hb := leg_mono (d:=d) (w:=w) ht (by linarith : 0 ≤ (n:ℝ)+1-ξ)
    (by linarith : (n:ℝ)+1-ξ ≤ n+1)
  rw [Real.norm_eq_abs,pair,Int.cast_add,Int.cast_natCast,Int.cast_one,jump]
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  linarith only [ha]

theorem pair_left (h0 : 0 < ξ) (h1 : ξ < 1) (ht : 0 < t) (n : ℕ) :
    ‖pair d ξ w (-(n:ℤ)) t‖ ≤ jump d w n t := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have he (x : ℝ) : leg d w (-x) t = leg d w x t := by simp [leg]
  have ha := leg_mono (d:=d) (w:=w) ht hn (by linarith : (n:ℝ) ≤ n+ξ)
  have hb := leg_mono (d:=d) (w:=w) ht (by linarith : 0 ≤ (n:ℝ)+ξ)
    (by linarith : (n:ℝ)+ξ ≤ n+1)
  rw [Real.norm_eq_abs,pair,Int.cast_neg,Int.cast_natCast,
    show -(n:ℝ)-ξ = -((n:ℝ)+ξ) by ring,he,he,jump,abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith only [hb]

theorem jump_integrable (hw : w ≠ 0) (d : ℝ) (n : ℕ) :
    IntegrableOn (jump d w n) (Ioi 0) :=
  Integrable.sub (leg_integrable hw _ _) (leg_integrable hw _ _)

theorem jump_summable (hw : w ≠ 0) (d : ℝ) :
    Summable (fun n : ℕ => ∫ t in Ioi 0, jump d w n t) := by
  let b (n : ℕ) := 1 / √((Q w : ℝ)+4*d^2*(n:ℝ)^2)
  have he (n : ℕ) : (∫ t in Ioi 0, jump d w n t) = b n - b (n+1) := by
    unfold jump b
    rw [integral_sub (leg_integrable hw _ _) (leg_integrable hw _ _),
      leg_integral hw,leg_integral hw,Nat.cast_add,Nat.cast_one]
  refine summable_of_sum_range_le (c:=b 0) (fun n => ?_) (fun N => ?_)
  · apply integral_nonneg_of_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    exact sub_nonneg.mpr (leg_mono ht (Nat.cast_nonneg n) (by linarith))
  · simp_rw [he]
    rw [sum_range_sub']
    exact sub_le_self _ (by unfold b; positivity)

theorem pair_summable (hw : w ≠ 0) (d : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1) :
    Summable (fun n : ℤ => ∫ t in Ioi 0, ‖pair d ξ w n t‖) := by
  have hb := jump_summable hw d
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [←summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hb
    intro n
    simp only [Nat.cast_add,Nat.cast_one]
    exact setIntegral_mono_on (Integrable.norm (pair_integrable hw _ _ _)) (jump_integrable hw _ _)
      measurableSet_Ioi (fun _ ht => pair_right h0 h1 ht n)
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hb
    intro n
    exact setIntegral_mono_on (Integrable.norm (pair_integrable hw _ _ _)) (jump_integrable hw _ _)
      measurableSet_Ioi (fun _ ht => pair_left h0 h1 ht n)

theorem pair_heat (d ξ t : ℝ) (w : Site) (n : ℤ) :
    pair d ξ w n t = (powerWeight (1/2) t * gauss t w) *
      (offsetPulse d 0 t n - offsetPulse d ξ t n) := by
  unfold pair leg gauss offsetPulse
  simp only [sub_zero, mul_sub, mul_assoc, ← exp_add]
  congr 3 <;> ring

end Offset

theorem offsetImage_summable (d : ℝ) {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1)
    (w : Site) (hw : w ≠ 0) : Summable (offsetImage d ξ w) := by
  refine Summable.of_norm_bounded _ (Offset.pair_summable hw d h0 h1) (fun n => ?_)
  rw [← Offset.pair_integral hw]
  exact norm_integral_le_integral_norm _

theorem offsetGate_images {d ξ : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (w : Site) (hw : w ≠ 0) :
    offsetGate d ξ w = ∑' n : ℤ, offsetImage d ξ w n := by
  have hh := integral_tsum_of_summable_integral_norm
    (Offset.pair_integrable hw d ξ) (Offset.pair_summable hw d h0 h1)
  simp_rw [Offset.pair_integral hw] at hh
  rw [offsetGate,if_neg hw,hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [Offset.pair_heat,tsum_mul_left,offsetWeight_poisson hd ht]
  ring

end Stripe

