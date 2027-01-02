import Stripe.DirectBound

/-!
# Power-sum control and a uniform shell bound

The mass sequence starts at 3 and is 4^n thereafter.
The base and slope are generated algebraically by the same recurrence
as the power sum, evaluated to first order on the real axis at -1.
-/
noncomputable section
namespace Stripe.Direct

def mass (n : ℕ) : ℝ := if n = 0 then 3 else 4^n

def centerP : ℕ → ℝ
  | 0 => 3
  | 1 => -1
  | 2 => 3
  | n+3 => -centerP (n+2) + centerP (n+1) + centerP n

def derivP : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -4
  | n+3 => derivP n + (centerP (n+2) - derivP (n+2)) -
                     (centerP (n+1) - derivP (n+1))

theorem mass_le (n : ℕ) : mass n ≤ 3 * 4^n := by
  unfold mass
  split
  next h => subst n; norm_num
  next => linarith [show (0:ℝ) < 4^n by positivity]

theorem mass_big (n : ℕ) (hn : 0 < n) : mass n = 4^n := if_neg hn.ne'

theorem mass_step (n : ℕ) :
    3 * mass (n+2) + 3 * mass (n+1) + mass n ≤ mass (n+3) := by
  rw [mass_big _ (by omega),mass_big _ (by omega), mass_big (n+3) (by omega),
    pow_add,pow_add,pow_add]
  linarith [mass_le n,show (0:ℝ) < 4^n by positivity]

theorem bound_P {z : ℂ} (hz : ‖z‖ ≤ 3) (n : ℕ) :
    Bound z (P z n) (centerP n) (derivP n) n (mass n) := by
  have h := Bound.arg hz
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [P,centerP,derivP,mass] using Bound.ofReal z 3
    | 1 =>
      rw [P,centerP,derivP,Nat.cast_one]
      exact h.weaken le_rfl (by norm_num [mass])
    | 2 =>
      have k := ((Bound.ofReal z 2).mul h.conjugate).weaken
        (show (0:ℝ)+1 ≤ 1+1 by norm_num) le_rfl
      have b := ((h.mul h).sub k).weaken le_rfl (show
        (3:ℝ)*3+|2| * 3 ≤ mass 2 by norm_num [mass])
      norm_num [P,centerP,derivP,pow_two] at b ⊢
      exact b
    | n+3 =>
      have u := h.mul (ih (n+2) (by omega))
      have v := h.conjugate.mul (ih (n+1) (by omega))
      have w := (ih n (by omega)).weaken
        (show (n:ℝ) ≤ 1 + ((n+2:ℕ) : ℝ) by push_cast; linarith) le_rfl
      have b := ((u.sub (v.weaken (by push_cast; linarith) le_rfl)).add w).weaken
        (show 1+((n+2:ℕ):ℝ) ≤ ((n+3:ℕ):ℝ) by push_cast; linarith) (mass_step n)
      rw [P,centerP,derivP]
      convert b using 1 <;> ring

def centerH (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 0 else centerP j
  else if j = 0 then centerP i
  else centerP i * centerP j -
    (if j ≤ i then centerP (i-j) else centerP (j-i))

def derivH (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 0 else derivP j
  else if j = 0 then derivP i
  else derivP i * centerP j + centerP i * derivP j -
    (if j ≤ i then derivP (i-j) else derivP (j-i))

private theorem mass_diff (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    mass (i-j) ≤ (4:ℝ)^(i+j) := by
  refine (mass_le _).trans ?_
  have k : i-j+1 ≤ i+j := by omega
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) k
  rw [pow_succ] at h
  linarith [show (0:ℝ) < 4^(i-j) by positivity]

theorem bound_H {z : ℂ} (hz : ‖z‖ ≤ 3) (i j : ℕ) :
    Bound z (H z i j) (centerH i j) (derivH i j) (i+j : ℕ) (2*4^(i+j)) := by
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      have k := (Bound.ofReal z 0).weaken le_rfl (show |(0:ℝ)| ≤ 2 by norm_num)
      simpa [H,centerH,derivH] using k
    · simp only [H,centerH,derivH,if_pos rfl,if_true,if_neg hj,zero_add]
      exact (bound_P hz j).conjugate.weaken le_rfl (by
        rw [mass_big _ (Nat.pos_of_ne_zero hj)]
        linarith [show (0:ℝ) < 4^j by positivity])
  by_cases hj : j=0
  · subst j
    simp only [H,centerH,derivH,if_neg hi,if_pos rfl,if_true,add_zero]
    exact (bound_P hz i).weaken le_rfl (by
      rw [mass_big _ (Nat.pos_of_ne_zero hi)]
      linarith [show (0:ℝ) < 4^i by positivity])
  have ip := Nat.pos_of_ne_zero hi
  have jp := Nat.pos_of_ne_zero hj
  have h := (bound_P hz i).mul (bound_P hz j).conjugate
  rw [mass_big i ip,mass_big j jp,← pow_add,← Nat.cast_add] at h
  simp only [H,centerH,derivH,if_neg hi,if_neg hj]
  by_cases hij : j ≤ i
  · simp only [if_pos hij]
    have l := (bound_P hz (i-j)).weaken
      (Nat.cast_le.mpr (show i-j ≤ i+j by omega)) (mass_diff i j ip jp)
    exact (h.sub l).weaken le_rfl (by rw [two_mul])
  · simp only [if_neg hij]
    have hm := mass_diff j i jp ip
    rw [Nat.add_comm j i] at hm
    have l := (bound_P hz (j-i)).conjugate.weaken
      (Nat.cast_le.mpr (show j-i ≤ i+j by omega)) hm
    exact (h.sub l).weaken le_rfl (by rw [two_mul])

theorem H_center (i j : ℕ) : (H (-1) i j).re = centerH i j := by
  have e := (bound_H (by norm_num : ‖(-1:ℂ)‖ ≤ 3) i j).err
  simpa [sub_eq_zero] using e

end Stripe.Direct
