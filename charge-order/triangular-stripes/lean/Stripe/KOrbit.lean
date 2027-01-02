import Stripe.KTrig
import Stripe.Power

/-! A threefold orbit decomposition at K. The divisor 1+R has norm three. -/
noncomputable section
namespace Stripe.K
open Real

def R : Equiv.Perm Site where
  toFun v := (-v.2,v.1+v.2)
  invFun v := (v.1+v.2,-v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

def T (v : Site) : Site := (v.1-v.2,v.1+2*v.2)

def bad (v : Site) : Prop := (v.1-v.2) % 3 = 0

instance (v : Site) : Decidable (bad v) := inferInstanceAs (Decidable ((v.1-v.2)%3=0))

theorem qr (w : Site) : Q (R w) = Q w := by
  simp only [Q,R,Equiv.coe_fn_mk]
  ring

theorem qt (w : Site) : Q (T w) = 3*Q w := by unfold Q T; dsimp; ring

theorem t_inj : Function.Injective T := by
  rintro ⟨x,y⟩ ⟨a,b⟩ he
  simp only [T,Prod.mk.injEq] at he ⊢
  omega

theorem t_bad (w : Site) : bad (T w) := by
  simp only [bad,T]
  omega

theorem bad_t {w : Site} (h : bad w) : ∃ v, T v = w := by
  refine ⟨(w.1+(w.2-w.1)/3,(w.2-w.1)/3),?_⟩
  unfold bad at h
  simp only [T,Prod.ext_iff]
  omega

theorem t_zero : T 0 = 0 := by simp [T]

theorem gr (t : ℝ) (w : Site) : gauss t (R w) = gauss t w := by rw [gauss,gauss,qr]
theorem gt_cube (t : ℝ) (w : Site) : gauss t (T w) = gauss t w ^ 3 := by
  rw [gauss,gauss,qt,Int.cast_mul,Int.cast_ofNat,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem kphase (w : Site) :
    phase w Kx Ky = Ky * (2*(w.1:ℝ)+w.2) := by unfold phase Kx Ky; ring

theorem third_cos (n : ℤ) : cos (Ky * n) = if n % 3 = 0 then 1 else -(1/2) := by
  have he (m k : ℤ) (h : n = m + k*3) :
      cos (Ky * n) = cos (Ky*m) := by
    rw [h,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    rw [show Ky*(m+k*3) = Ky*m+k*(2*π) by unfold Ky; ring,cos_add_int_mul_two_pi]
  by_cases h : n % 3 = 0
  · rw [if_pos h,he 0 (n/3) (by omega)]
    simp
  rw [if_neg h]
  by_cases h1 : n % 3 = 1
  · rw [he 1 (n/3) (by omega),Int.cast_one,mul_one,cos_third]
  · rw [he (-1) (n/3+1) (by omega),Int.cast_neg,Int.cast_one,mul_neg_one,cos_neg,cos_third]

theorem kcos (w : Site) :
    cos (phase w Kx Ky) = if bad w then 1 else -(1/2) := by
  rw [kphase,show 2*(w.1:ℝ)+w.2 = ((2*w.1+w.2:ℤ):ℝ) by push_cast;ring,
    third_cos]
  unfold bad
  split_ifs <;> first | rfl | omega

theorem rot_bad (w : Site) : bad (R w) ↔ bad w := by
  simp only [R,Equiv.coe_fn_mk,bad]
  omega

theorem phrot (w : Site) (x y : ℝ) :
    phase (R (R w)) x y = -(phase w x y-phase (R w) x y) := by
  simp only [phase,R,Equiv.coe_fn_mk,Int.cast_add,Int.cast_neg]
  ring

theorem phT (w : Site) (x y : ℝ) :
    phase (T w) x y = phase w x y + phase (R w) x y := by
  simp only [phase,R,T,Equiv.coe_fn_mk]
  push_cast
  ring

theorem phRT (w : Site) (x y : ℝ) :
    phase (R (T w)) x y = 2 * phase (R w) x y - phase w x y := by
  simp only [phase,R,T,Equiv.coe_fn_mk]
  push_cast
  ring

def goodTerm (t x y : ℝ) (w : Site) : ℝ :=
  if bad w then 0 else gauss t w * X (phase w x y) (phase (R w) x y)

def badTerm (t x y : ℝ) (w : Site) : ℝ :=
  if bad w then gauss t w * D (phase w x y) (phase (R w) x y) else 0

theorem good_nn (t x y : ℝ) (w : Site) : 0 ≤ goodTerm t x y w := by
  unfold goodTerm
  split
  · exact le_rfl
  · exact mul_nonneg (exp_pos _).le (X_nonneg _ _)

theorem bad_nn (t x y : ℝ) (w : Site) : 0 ≤ badTerm t x y w := by
  unfold badTerm
  split
  · exact mul_nonneg (exp_pos _).le (D_nonneg _ _)
  · exact le_rfl

theorem good_sum {t : ℝ} (ht : 0 < t) (x y : ℝ) : Summable (goodTerm t x y) := by
  refine Summable.of_nonneg_of_le (good_nn t x y) ?_ ((gauss_summable ht).mul_right 9)
  intro w
  unfold goodTerm
  split
  · exact mul_nonneg (exp_pos _).le (by norm_num)
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have h := D_nonneg (phase w x y) (phase (R w) x y)
    unfold D at h
    unfold X
    linarith

theorem bad_sum {t : ℝ} (ht : 0 < t) (x y : ℝ) : Summable (badTerm t x y) := by
  refine Summable.of_nonneg_of_le (bad_nn t x y) ?_ ((gauss_summable ht).mul_right 9)
  intro w
  unfold badTerm
  split
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have h := X_nonneg (phase w x y) (phase (R w) x y)
    unfold X at h
    unfold D
    linarith
  · exact mul_nonneg (exp_pos _).le (by norm_num)

theorem orbit_sum {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∑' w, goodTerm t x y w) - (∑' w, badTerm t x y w) =
      6 * (theta t x y - theta t Kx Ky) := by
  let f := fun w : Site => gauss t w*cos (phase w x y) - gauss t w*cos (phase w Kx Ky)
  have hf : Summable f := (theta_summable ht x y).sub (theta_summable ht Kx Ky)
  have hr : Summable (fun w => f (R w)) := hf.comp_injective R.injective
  have hrr : Summable (fun w => f (R (R w))) := hr.comp_injective R.injective
  have hsplit (w : Site) :
      goodTerm t x y w - badTerm t x y w = 2 * (f w + f (R w) + f (R (R w))) := by
    simp only [f,goodTerm,badTerm,X,D,nn,gr,kcos,rot_bad,phrot w x y,cos_neg]
    split <;> ring
  have hF : ∑' w, f w = theta t x y - theta t Kx Ky :=
    (theta_summable ht x y).tsum_sub (theta_summable ht Kx Ky)
  rw [← (good_sum ht x y).tsum_sub (bad_sum ht x y)]
  simp_rw [hsplit]
  rw [tsum_mul_left,(hf.add hr).tsum_add hrr, hf.tsum_add hr,
    R.tsum_eq (fun w => f (R w)), R.tsum_eq f,hF]
  ring

end Stripe.K
