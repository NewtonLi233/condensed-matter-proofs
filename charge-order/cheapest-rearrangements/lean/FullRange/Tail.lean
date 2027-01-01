import FullRange.Basic

namespace FullRange

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℝ}

/-- Occupied sites whose translate by a is vacant. -/
noncomputable def loss (f : G → ℝ) (a : G) : ℝ := count f - pair f a

/-- Pair sum over three formal directions, one from each opposite pair.
If distinct directions agree in a quotient, the summands are retained. -/
noncomputable def orbit (f : G → ℝ) (a b : G) : ℝ :=
  pair f a + pair f b + pair f (b-a)

theorem loss_nonnegative (hf : Binary f) (a : G) : 0 ≤ loss f a := by
  unfold loss count pair
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro x _
  rcases hf x with hx | hx <;> rcases hf (x+a) with hy | hy <;>
    rw [hx, hy] <;> norm_num

theorem loss_neg (f : G → ℝ) (a : G) : loss f (-a) = loss f a := by
  simp only [loss, pair_neg]

theorem loss_zero (hf : Binary f) : loss f 0 = 0 := by
  unfold loss count pair
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro x _
  rw [add_zero]
  rcases hf x with hx | hx <;> simp [hx]

/-- Any occupied-to-vacant transition along a two-step path already
occurs on at least one step. Translation invariance removes the offset. -/
theorem loss_add (hf : Binary f) (a b : G) :
    loss f (a+b) ≤ loss f a + loss f b := by
  have h : (∑ x, (f x * f (x+a) + f (x+a) * f (x+(a+b)))) ≤
      ∑ x, (f (x+a) + f x * f (x+(a+b))) := by
    apply Finset.sum_le_sum
    intro x _
    rcases hf x with hx | hx <;> rcases hf (x+a) with hy | hy <;>
      rcases hf (x+(a+b)) with hz | hz <;> rw [hx, hy, hz] <;> norm_num
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shift, pair_shift,
    show a+b-a=b by abel] at h
  change pair f a + pair f b ≤ count f + pair f (a+b) at h
  unfold loss
  linarith

theorem loss_nsmul (hf : Binary f) (a : G) (m : ℕ) :
    loss f (m • a) ≤ (m : ℝ) * loss f a := by
  induction m with
  | zero => simp [loss_zero hf]
  | succ m ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact le_trans (loss_add hf _ _) (add_le_add_right ih _)

theorem loss_path (hf : Binary f) (a b : G) (m n : ℕ) :
    loss f (m • a + n • b) ≤ (m : ℝ) * loss f a + (n : ℝ) * loss f b :=
  le_trans (loss_add hf _ _) (add_le_add (loss_nsmul hf a m) (loss_nsmul hf b n))

theorem orbit_loss (f : G → ℝ) (a b : G) :
    3*count f - orbit f a b = loss f a + loss f b + loss f (b-a) := by
  unfold orbit loss
  ring

/-- Three rotated paths use each elementary direction m+n times altogether.
The estimate holds on any finite quotient, even when displacements coincide. -/
theorem orbit_tail (hf : Binary f) (u v : G) (m n : ℕ) :
    3*count f - orbit f (m • u + n • v) (m • v + n • (v-u)) ≤
      ((m : ℝ) + (n : ℝ)) * (3*count f - orbit f u v) := by
  have hd : (m • v + n • (v-u)) - (m • u + n • v) =
      m • (v-u) + n • (-u) := by
    simp only [smul_sub, smul_neg]
    abel
  rw [orbit_loss, orbit_loss, hd]
  have h := loss_path hf (v-u) (-u) m n
  rw [loss_neg] at h
  exact le_trans (add_le_add (add_le_add (loss_path hf u v m n)
    (loss_path hf v (v-u) m n)) h) (le_of_eq (by ring))

theorem orbit_nonnegative (hf : Binary f) (a b : G) : 0 ≤ orbit f a b := by
  have hp (d : G) : 0 ≤ pair f d := by
    apply Finset.sum_nonneg
    intro x _
    rcases hf x with hx | hx <;> rcases hf (x+d) with hy | hy <;>
      rw [hx, hy] <;> norm_num
  exact add_nonneg (add_nonneg (hp a) (hp b)) (hp (b-a))

/-- Every translated triple contributes at least its particle number
minus one to the pair sum. This is useful above one-third filling. -/
theorem orbit_filling (hf : Binary f) (a b : G) :
    3*count f - (Fintype.card G : ℝ) ≤ orbit f a b := by
  have h : (∑ x, (f x + f (x+a) + f (x+b) - 1)) ≤
      ∑ x, (f x * f (x+a) + f x * f (x+b) + f (x+a) * f (x+b)) := by
    apply Finset.sum_le_sum
    intro x _
    rcases hf x with hx | hx <;> rcases hf (x+a) with hy | hy <;>
      rcases hf (x+b) with hz | hz <;> rw [hx, hy, hz] <;> norm_num
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shift,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, pair_shift] at h
  change count f + count f + count f - (Fintype.card G : ℝ) ≤ orbit f a b at h
  linarith

end FullRange

