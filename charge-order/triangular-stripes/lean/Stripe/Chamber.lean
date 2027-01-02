import Stripe.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Reduction of a triangular-lattice supporting inequality to Γ–M–K

Reduce the two frequencies modulo 2π and sort them. The three circular
gaps p,q,r between 0,y,x and 2π satisfy p+q+r=2π. Swapping p,q
and swapping p,r preserve the full score. Arranging q≤p≤r gives
h=(r-p)/2, v=q/2 and a point (π-h+v,π-h-v) with h+3v≤π.
-/
noncomputable section
namespace Stripe
open Real

namespace Chamber

def score (t a b x y : ℝ) : ℝ :=
  theta t x y - a * (nn x y + 2) - b * defect x y

theorem score_swap (t a b x y : ℝ) : score t a b y x = score t a b x y := by
  unfold score nn defect
  rw [theta_swap,show y-x = -(x-y) by ring,cos_neg,mul_neg,cos_neg]
  ring

theorem score_third (t a b x y : ℝ) :
    score t a b x (x-y) = score t a b x y := by
  unfold score nn defect
  rw [theta_third, show x-(x-y) = y by ring]
  ring

theorem score_neg (t a b x y : ℝ) : score t a b (-x) (-y) = score t a b x y := by
  have ht : theta t (-x) (-y) = theta t x y := by
    apply tsum_congr
    intro w
    rw [show phase w (-x) (-y) = -(phase w x y) by unfold phase; ring,cos_neg]
  unfold score nn defect
  rw [ht,show -x - -y = -(x-y) by ring]
  simp only [cos_neg,mul_neg]

theorem cos_shift2 (x : ℝ) (m : ℤ) : cos (2*(x-m*(2*π))) = cos (2*x) := by
  rw [show 2*(x-m*(2*π)) = 2*x - (((2:ℤ)*m:ℤ):ℝ)*(2*π) by push_cast; ring]
  exact cos_sub_int_mul_two_pi _ _

theorem score_shift (t a b x y : ℝ) (m n : ℤ) :
    score t a b (x-m*(2*π)) (y-n*(2*π)) = score t a b x y := by
  have ht : theta t (x-m*(2*π)) (y-n*(2*π)) = theta t x y := by
    apply tsum_congr
    intro w
    rw [show phase w (x-m*(2*π)) (y-n*(2*π)) =
      phase w x y - ((w.1*m+w.2*n:ℤ):ℝ)*(2*π) by
        unfold phase
        push_cast
        ring,cos_sub_int_mul_two_pi]
  unfold score nn defect
  rw [ht,show x-m*(2*π)-(y-n*(2*π)) = (x-y)-((m-n:ℤ):ℝ)*(2*π) by push_cast; ring]
  simp only [cos_shift2,cos_sub_int_mul_two_pi]

theorem score_reflect (t a b x y : ℝ) :
    score t a b (2*π-y) (2*π-x) = score t a b x y := by
  have h := score_shift t a b (-y) (-x) (-1) (-1)
  rw [score_neg, score_swap t a b x y] at h
  rw [← h]
  push_cast
  congr 1 <;> ring

theorem gaps_ab (t a b p q : ℝ) :
    score t a b (p+q) p = score t a b (q+p) q := by
  rw [← score_third t a b (p+q) p,add_sub_cancel_left,add_comm p q]

theorem gaps_ac (t a b p q r : ℝ) (hc : p+q+r = 2*π) :
    score t a b (p+q) p = score t a b (r+q) r := by
  rw [← score_reflect t a b (p+q) p]
  congr 1 <;> linarith only [hc]

theorem gaps_lower (t a b : ℝ) {threshold : ℝ}
    (hs : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      threshold ≤ score t a b (π-h+v) (π-h-v)) :
    ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p+q+r = 2*π →
      threshold ≤ score t a b (p+q) p := by
  have sorted (p q r : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p) (hpr : p ≤ r)
      (hc : p+q+r=2*π) : threshold ≤ score t a b (p+q) p := by
    have h := hs ((r-p)/2) (q/2) (by linarith) (by linarith) (by linarith)
    rwa [show π-(r-p)/2+q/2=p+q by linarith,
         show π-(r-p)/2-q/2=p by linarith] at h
  have rest (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpr : p ≤ r) (hqr : q ≤ r)
      (hc : p+q+r=2*π) : threshold ≤ score t a b (p+q) p := by
    rcases le_total q p with h|h
    · exact sorted p q r hq h hpr hc
    · rw [gaps_ab]
      exact sorted q p r hp h hqr (by linarith)
  intro p q r hp hq hr hc
  rcases le_total p q with h|h
  · rcases le_total q r with k|k
    · exact rest p q r hp hq (h.trans k) k hc
    · rw [gaps_ab,gaps_ac t a b q p r (by linarith)]
      exact rest r p q hr hp k h (by linarith)
  · rcases le_total p r with k|k
    · exact rest p q r hp hq k (h.trans k) hc
    · rw [gaps_ac t a b p q r hc]
      exact rest r q p hr hq k h (by linarith)

theorem global_lower (t a b : ℝ) {threshold : ℝ}
    (hs : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      threshold ≤ score t a b (π-h+v) (π-h-v)) :
    ∀ x y : ℝ, threshold ≤ score t a b x y := by
  have rect (x y : ℝ) (hy : 0 ≤ y) (h : y ≤ x) (hx : x ≤ 2*π) :
      threshold ≤ score t a b x y := by
    have h0 := gaps_lower t a b hs y (x-y) (2*π-x) hy
      (by linarith) (by linarith) (by ring)
    rwa [show y+(x-y)=x by ring] at h0
  intro x y
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) x 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) y 0
  simp only [zsmul_eq_mul,Set.mem_Ico,zero_add] at hm hn
  rw [← score_shift t a b x y m n]
  rcases le_total (y-(n:ℝ)*(2*π)) (x-(m:ℝ)*(2*π)) with h|h
  · exact rect _ _ hn.1 h hm.2.le
  · rw [score_swap]
    exact rect _ _ hm.1 h hn.2.le

theorem defect_bound (h v : ℝ) : defect (π-h+v) (π-h-v) ≤ 12*(h^2/3 + v^2) := by
  unfold defect
  rw [show 2*(π-h+v) = 2*π-2*(h-v) by ring,
      show 2*(π-h-v) = 2*π-2*(h+v) by ring,
      show 2*(π-h+v-(π-h-v)) = 4*v by ring,
      cos_two_pi_sub,cos_two_pi_sub]
  linarith only [one_sub_sq_div_two_le_cos (x := 2*(h-v)),
    one_sub_sq_div_two_le_cos (x := 2*(h+v)),one_sub_sq_div_two_le_cos (x := 4*v)]

theorem sector_supports (t a b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t π 0 + (a * (nn (π-h+v) (π-h-v) + 2) + b * (h^2/3 + v^2)) ≤
        theta t (π-h+v) (π-h-v)) :
    Supports (gauss t) a (b/12) := by
  have hs : ∀ h v : ℝ, 0 ≤ h → 0 ≤ v → h+3*v ≤ π →
      theta t π 0 ≤ score t a (b/12) (π-h+v) (π-h-v) := by
    intro h v hh hv ht
    unfold score
    linarith only [hi h v hh hv ht, mul_le_mul_of_nonneg_left (defect_bound h v) hb]
  intro x y
  have he := global_lower t a (b/12) hs x y
  unfold score theta at he
  linarith only [he]

theorem exp_cutoff {t : ℝ} (ht : 11/10 ≤ t) : exp (-t) ≤ 1/3 := by
  have he : 3 ≤ exp (11/10) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
  exact he.trans (exp_le_exp.mpr ht)

end Chamber
end Stripe
