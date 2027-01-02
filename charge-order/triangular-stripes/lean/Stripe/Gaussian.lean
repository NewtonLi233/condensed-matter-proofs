import Stripe.GasDefs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Absolute convergence and lattice symmetries. -/
noncomputable section
namespace Stripe
open Real

theorem zexp_summable {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℤ => exp (-u * (n:ℝ)^2)) := by
  have h : Summable (fun n : ℕ => exp (-u * (n:ℝ)^2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
      (summable_geometric_of_lt_one (exp_pos (-u)).le (exp_lt_one_iff.mpr (by linarith)))
    intro n
    rw [← exp_nat_mul, exp_le_exp]
    have hs : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Int.le_self_sq (n:ℤ)
    nlinarith [mul_le_mul_of_nonneg_left hs hu.le]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_neg,Int.cast_natCast,neg_sq] using h

theorem q_cast (w : Site) : (Q w : ℝ) =
    (w.1 : ℝ)^2 + (w.1 : ℝ)*w.2 + (w.2 : ℝ)^2 := by simp [Q]

theorem gauss_summable {t : ℝ} (ht : 0 < t) : Summable (gauss t) := by
  have h := zexp_summable (show 0 < t/2 by positivity)
  refine Summable.of_nonneg_of_le (fun w => (exp_pos _).le) ?_
    (h.mul_of_nonneg h (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))
  intro w
  simp only [gauss,← exp_add,exp_le_exp,q_cast]
  nlinarith [mul_nonneg ht.le (sq_nonneg ((w.1 : ℝ)+w.2))]

theorem weighted_summable {ι : Type*} {V : ι → ℝ} (hV : Summable V) (k : ι → ℝ) :
    Summable (fun w => V w * cos (k w)) := by
  refine Summable.of_norm_bounded _ hV.abs (fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem theta_summable {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Summable (fun w => gauss t w * cos (phase w x y)) :=
  weighted_summable (gauss_summable ht) _

def thirdPerm : Equiv.Perm Site where
  toFun w := (w.1+w.2,-w.2)
  invFun w := (w.1+w.2,-w.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem theta_swap (t x y : ℝ) : theta t y x = theta t x y := by
  unfold theta symbol
  conv_rhs => rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  apply tsum_congr
  intro w
  have hv : Q (Prod.swap w) = Q w := by simp only [Q,Prod.fst_swap,Prod.snd_swap]; ring
  have hp : phase (Prod.swap w) x y = phase w y x := by
    simp only [phase,Prod.fst_swap,Prod.snd_swap]; ring
  simp only [Equiv.prodComm_apply,gauss,hv,hp]

theorem theta_third (t x y : ℝ) : theta t x (x-y) = theta t x y := by
  unfold theta symbol
  conv_rhs => rw [← thirdPerm.tsum_eq]
  apply tsum_congr
  intro w
  have hv : Q (thirdPerm w) = Q w := by
    change (w.1+w.2)^2+(w.1+w.2)*(-w.2)+(-w.2)^2 = _
    unfold Q
    ring
  have hp : phase (thirdPerm w) x y = phase w x (x-y) := by
    change ((w.1+w.2:ℤ):ℝ)*x + ((-w.2:ℤ):ℝ)*y = _
    simp only [Int.cast_add,Int.cast_neg,phase]
    ring
  rw [gauss,gauss,hv,hp]

theorem gauss_equalM (t : ℝ) : equalM (gauss t) := by
  constructor
  · exact theta_swap t π 0
  · simpa only [sub_zero] using theta_third t π 0

end Stripe
