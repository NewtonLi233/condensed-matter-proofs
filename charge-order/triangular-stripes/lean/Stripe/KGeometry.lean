import Stripe.KMesh

/-!
# Threefold stars of the reciprocal lattice about K

All except the three nearest sites are far enough for the radial
three-point comparison. In the nearest orbit the direction toward Γ
gives the extra bound needed close to Γ.
-/
noncomputable section
namespace Stripe.K
open Real

theorem turn_a (z : Site) : pa (turn z) = -(pa z + pb z)/2 := by
  simp only [turn,Equiv.coe_fn_mk,pa,pb]
  push_cast
  ring

theorem turn_b (z : Site) : pb (turn z) = (3*pa z - pb z)/2 := by
  simp only [turn,Equiv.coe_fn_mk,pa,pb]
  push_cast
  ring

theorem turn_dist (z : Site) : distK (turn z) = distK z := by
  rw [distK,distK,turn_a,turn_b]
  ring

theorem turn_sum (z : Site) (h w : ℝ) :
    linearK z h w + linearK (turn z) h w + linearK (turn (turn z)) h w = 0 := by
  simp only [linearK,turn_a,turn_b]
  ring

theorem turn_square (z : Site) (h w : ℝ) :
    linearK z h w ^ 2 + linearK (turn z) h w ^ 2 + linearK (turn (turn z)) h w ^ 2 =
      6 * distK z * dd h w := by
  simp only [linearK,turn_a,turn_b,distK,dd]
  ring

theorem distance_min (z : Site) :
    43/10 ≤ distK z ∧ (12*(π^2)/9 ≤ distK z ∨ z = (0,0) ∨ z = (1,1) ∨ z = (1,0)) := by
  let a : ℤ := 1-z.1-z.2
  let b : ℤ := 1-3*(z.1-z.2)
  have box (i : ℤ) (k : ℕ) (h : i^2 < (k:ℤ)^2) : -(k:ℤ) < i ∧ i < (k:ℤ) := by
    constructor <;> nlinarith
  have halt : 12 ≤ 3*a^2 + b^2 ∨ z = (0,0) ∨ z = (1,1) ∨ z = (1,0) := by
    by_cases e : 12 ≤ 3*a^2+b^2
    · exact Or.inl e
    have ha := box a 2 (by norm_num; nlinarith [sq_nonneg b])
    have hb := box b 4 (by norm_num; nlinarith [sq_nonneg a])
    simp only [a,b,Prod.ext_iff] at ha hb ⊢
    omega
  have hp : 43/10 ≤ 4*π^2/9 := by nlinarith [pi_gt_d2]
  rcases halt with het|rfl|rfl|rfl
  · have h0 : (12 : ℝ) ≤ 3*(a:ℝ)^2+(b:ℝ)^2 := by exact_mod_cast het
    have ha : (a:ℝ) = pa z := by simp [a,pa]
    have hb : (b:ℝ) = pb z := by simp [b,pb]
    rw [ha,hb] at h0
    have hg : 12*π^2/9 ≤ distK z := by
      unfold distK
      linarith only [mul_le_mul_of_nonneg_left h0 (sq_nonneg π)]
    exact ⟨by linarith,Or.inl hg⟩
  all_goals
    constructor
    · unfold distK
      simp only [pa,pb,Int.cast_zero,Int.cast_one]
      linarith only [hp]
    · simp

theorem sector_dist {h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hc : h+3*v ≤ π) :
    0 ≤ dd h (π/3-v) ∧ dd h (π/3-v) ≤ 4*π^2/9 ∧
      2*dd h (π/3-v) ≤ linearK (0,0) h (π/3-v) := by
  have hh' : h ≤ π := by linarith
  have hv' : 0 ≤ π/3-v := by linarith
  have hv'' : π/3-v ≤ π/3 := by linarith
  unfold dd
  refine ⟨by positivity,?_,?_⟩
  · nlinarith [sq_le_sq' (show -π ≤ h by linarith [pi_pos]) hh',
      sq_le_sq' (show -(π/3) ≤ π/3-v by linarith [pi_pos]) hv'']
  · simp only [linearK,pa,pb,Int.cast_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hh,mul_le_mul_of_nonneg_right hv'' hv']

theorem sector_condition (z : Site) {h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hc : h+3*v ≤ π) :
    let w := π/3 - v
    25*dd h w ≤ 9*distK z ∨ 2*dd h w ≤ linearK z h w ∨
      2*dd h w ≤ linearK (turn z) h w ∨ 2*dd h w ≤ linearK (turn (turn z)) h w := by
  obtain ⟨_,hd,hp⟩ := sector_dist hh hv hc
  rcases (distance_min z).2 with hr | rfl | rfl | rfl
  · exact Or.inl (by nlinarith [sq_nonneg π])
  · exact Or.inr (Or.inl hp)
  · rw [show turn (turn (1,1)) = ((0,0) : Site) by decide]
    exact Or.inr (Or.inr (Or.inr hp))
  · rw [show turn (1,0) = ((0,0) : Site) by decide]
    exact Or.inr (Or.inr (Or.inl hp))

theorem nn_upper (h v : ℝ) :
    nn (π-h+v) (π-h-v) + 3 ≤ 6 * dd h (π/3-v) := by
  have hl : |cos (π/3) - cos v| ≤ |π/3-v| := by
    rw [cos_sub_cos,abs_mul,abs_mul]
    have he := mul_le_mul (abs_sin_le_one ((π/3+v)/2))
      (abs_sin_le_abs (x := (π/3-v)/2)) (abs_nonneg _) (by norm_num)
    rw [abs_div,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    rw [mul_assoc]
    norm_num
    linarith only [he]
  rw [cos_pi_div_three] at hl
  have hb : (1/2-cos v)^2 ≤ (π/3-v)^2 := sq_le_sq.mpr hl
  have hm := mul_le_mul (cos_le_one v)
    (show 1-cos h ≤ h^2/2 by linarith only [one_sub_sq_div_two_le_cos (x:=h)])
    (sub_nonneg.mpr (cos_le_one h)) zero_le_one
  rw [nn_mid,cos_pi_sub,dd]
  linarith only [hb,hm,sq_nonneg (π/3-v)]

end Stripe.K
