import Stripe.KOrbit
import Stripe.Chamber

/-! High-t lower bound at the two corners. -/
noncomputable section
namespace Stripe.K
open Real

theorem gaussian_at_step {t : ℝ} (ht : 0 < t) {w : Site} (hw : w ≠ 0) :
    gauss t w ≤ exp (-t) := by
  have hq : (1:ℝ) ≤ (Q w : ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ Q w from lattice_Q_pos hw)
  rw [gauss,exp_le_exp]
  nlinarith

theorem transported (t x y : ℝ) (ht : 0 < t) (hq : exp (-t) ≤ 1/3) (w : Site) :
    badTerm t x y (T w) ≤ (8 * (exp (-t))^2)*goodTerm t x y w + (4/729)*badTerm t x y w := by
  by_cases hz : w = 0
  · subst w
    norm_num [goodTerm,badTerm,t_zero,bad,D,R,nn,phase]
  have hn : 0 < gauss t w := exp_pos _
  simp only [badTerm,goodTerm,t_bad,if_true,gt_cube,phT,phRT]
  by_cases h : bad w
  · obtain ⟨v,hv⟩ := bad_t h
    have hv0 : v ≠ 0 := fun e => hz (by rw [← hv,e,t_zero])
    have hx : gauss t w ≤ 1/27 := by
      rw [← hv,gt_cube]
      exact le_trans (pow_le_pow_left₀ (exp_pos _).le
        ((gaussian_at_step ht hv0).trans hq) 3) (by norm_num)
    rw [if_pos h,if_pos h,mul_zero,zero_add]
    have bound : gauss t w ^ 2 ≤ 1/729 := by nlinarith
    generalize phase w x y = a
    generalize phase (R w) x y = b
    calc
      _ ≤ gauss t w ^ 3 * (4 * D a b) :=
        mul_le_mul_of_nonneg_left (orbit_four a b) (by positivity)
      _ ≤ _ := by
        have hi := mul_le_mul_of_nonneg_right bound (mul_nonneg hn.le (D_nonneg a b))
        linarith only [hi]
  · rw [if_neg h,if_neg h,mul_zero,add_zero]
    have bound : gauss t w ^ 2 ≤ exp (-t)^2 := pow_le_pow_left₀ hn.le (gaussian_at_step ht hz) _
    generalize phase w x y = a
    generalize phase (R w) x y = b
    calc
      _ ≤ gauss t w ^ 3 * (8 * X a b) :=
        mul_le_mul_of_nonneg_left (orbit_eight a b) (by positivity)
      _ ≤ _ := by
        have hi := mul_le_mul_of_nonneg_right bound (mul_nonneg hn.le (X_nonneg a b))
        linarith only [hi]

theorem bad_total (t x y : ℝ) (ht : 0 < t) (hq : exp (-t) ≤ 1/3) :
    (∑' w, badTerm t x y w) ≤ (8 * (exp (-t))^2)*(∑' w, goodTerm t x y w) +
      (4/729)*(∑' w, badTerm t x y w) := by
  have hs : Function.support (badTerm t x y) ⊆ Set.range T := by
    intro v hv
    by_cases hh : bad v
    · exact bad_t hh
    · exact False.elim (hv (by rw [badTerm,if_neg hh]))
  have hA := (good_sum ht x y).mul_left (8 * (exp (-t))^2)
  have hB := (bad_sum ht x y).mul_left (4/729)
  have hL : Summable (fun w => badTerm t x y (T w)) := (bad_sum ht x y).comp_injective t_inj
  have h := hL.tsum_le_tsum (transported t x y ht hq) (hA.add hB)
  rwa [t_inj.tsum_eq hs,hA.tsum_add hB,tsum_mul_left,tsum_mul_left] at h

def rate (q : ℝ) := q*(1 - (81/10)*q^2)

theorem rate_lower {q : ℝ} (hq : 0 < q) (hs : q ≤ 1/3) :
    q/10 ≤ rate q := by
  have h : q^2 ≤ 1/9 := by nlinarith
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_left h hq.le]

theorem good_rotate (t x y : ℝ) (z : Site) :
    goodTerm t x y (R z) = goodTerm t x y z := by
  simp only [goodTerm,rot_bad,gr,X,nn,phrot z x y,cos_neg,
    show phase (R z) x y - -(phase z x y - phase (R z) x y) =
      phase z x y by ring]
  split <;> ring

def ray (n : ℕ) : Site := (R^[n]) (1,0)

theorem ray_value (t x y : ℝ) (n : ℕ) :
    goodTerm t x y (ray n) = exp (-t) * (nn x y + 3) := by
  induction n with
  | zero =>
    change goodTerm t x y (1,0) = _
    rw [goodTerm,if_neg (by decide : ¬bad (1,0))]
    simp [gauss,Q,R,phase,X]
  | succ n ih =>
    rw [show ray (n+1) = R (ray n) from Function.iterate_succ_apply' R n (1,0),
      good_rotate,ih]

theorem six_ray (t x y : ℝ) (ht : 0 < t) :
    6*(exp (-t)*(nn x y+3)) ≤ ∑' w, goodTerm t x y w := by
  let F := (Finset.range 6).image ray
  have hF : F.card = 6 := by decide
  have eq (w : Site) (hw : w ∈ F) : goodTerm t x y w = exp (-t) * (nn x y + 3) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact ray_value _ _ _ _
  have h := (good_sum ht x y).sum_le_tsum F (fun _ _ => good_nn _ _ _ _)
  rw [Finset.sum_congr rfl eq,Finset.sum_const,hF,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h

theorem direct (t : ℝ) (ht : 0 < t) (hq : exp (-t) ≤ 1/3) :
    KSupports (gauss t) (rate (exp (-t))) := by
  intro x y
  have hq2 : (exp (-t))^2 ≤ 1/9 := by nlinarith [exp_pos (-t)]
  have hn := tsum_nonneg (good_nn t x y)
  have ho := mul_le_mul_of_nonneg_right (sq_nonneg (exp (-t))) hn
  have hd := mul_le_mul_of_nonneg_left (six_ray t x y ht)
    (show 0 ≤ 1-81/10*exp (-t)^2 by linarith)
  change theta t Kx Ky + _ ≤ theta t x y
  unfold rate
  linarith only [hd,ho,orbit_sum ht x y,bad_total t x y ht hq]

end Stripe.K
