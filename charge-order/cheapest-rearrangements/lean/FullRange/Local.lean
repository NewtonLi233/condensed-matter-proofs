import FullRange.Basic

namespace FullRange

/- The four-site and six-neighbor counts specialize the finite-group
arguments from TriMoire.Bounds and TriMoire.Third. -/

variable {G : Type} [AddCommGroup G] {f : G → ℝ}

noncomputable def around (f : G → ℝ) (u v x : G) : ℝ :=
  f (x+u) + f (x+v) + f (x+(v-u)) + f (x+(-u)) + f (x+(-v)) + f (x+(u-v))

section

variable [Fintype G]

noncomputable def second (f : G → ℝ) (u v : G) : ℝ :=
  pair f (u+v) + pair f (v+v-u) + pair f (u+u-v)

noncomputable def third (f : G → ℝ) (u v : G) : ℝ :=
  pair f (u+u) + pair f (v+v) + pair f ((v-u)+(v-u))

/-- With binary occupations every elementary triangle contributes
at least its number of occupied sites minus one in occupied edges. -/
theorem nn_filling (hf : Binary f) (u v : G) :
    3*count f - (Fintype.card G : ℝ) ≤ nn f u v := by
  have h (x : G) : f x + f (x+u) + f (x+v) - 1 ≤
      f x*f (x+u) + f x*f (x+v) + f (x+u)*f (x+v) := by
    rcases hf x with h₀ | h₀ <;> rcases hf (x+u) with h₁ | h₁ <;>
      rcases hf (x+v) with h₂ | h₂ <;> rw [h₀,h₁,h₂] <;> norm_num
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shift, pair_shift,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  unfold nn count
  unfold count pair at hs
  unfold pair
  linarith only [hs]

theorem triangle_square_sum (hf : Binary f) (u v : G) :
    (∑ x, (f x + f (x+u) + f (x+v) - 1)^2) =
      2 * nn f u v - 3 * count f + (Fintype.card G : ℝ) := by
  have hb (x : G) : f x ^ 2 = f x := by rcases hf x with h | h <;> rw [h] <;> norm_num
  have he (x : G) :
      (f x + f (x+u) + f (x+v) - 1)^2 =
        2*(f x*f (x+u) + f x*f (x+v) + f (x+u)*f (x+v)) -
        (f x + f (x+u) + f (x+v)) + 1 := by
    linear_combination hb x + hb (x+u) + hb (x+v)
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_shift, pair_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold nn count pair
  ring

theorem nn_zero_forward (hf : Binary f) (u v : G)
    (hm : 3*count f = (Fintype.card G : ℝ)) :
    nn f u v = 0 ↔ ∀ x, f x + f (x+u) + f (x+v) = 1 := by
  have hs := triangle_square_sum hf u v
  rw [hm, sub_add_cancel] at hs
  constructor
  · intro hz x
    rw [hz, mul_zero] at hs
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y (_ : y ∈ Finset.univ) => sq_nonneg (f y + f (y+u) + f (y+v) - 1))).mp
        hs x (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro h
    simp only [h, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hs
    linarith only [hs]

/-- At filling one third, no occupied first-neighbor pair is equivalent
to one particle on each triangle, in both orientations. -/
theorem nn_zero_perfect (hf : Binary f) (u v : G)
    (hm : 3*count f = (Fintype.card G : ℝ)) :
    nn f u v = 0 ↔ Perfect f u v := by
  constructor
  · intro hz
    have hm' : nn f (-u) (-v) = 0 := by
      unfold nn
      rw [show -v - -u = -(v-u) by abel, pair_neg, pair_neg, pair_neg]
      exact hz
    have hrev := (nn_zero_forward hf (-u) (-v) hm).mp hm'
    intro x
    exact ⟨(nn_zero_forward hf u v hm).mp hz x,
      by simpa only [sub_eq_add_neg] using hrev x⟩
  · intro h
    exact (nn_zero_forward hf u v hm).mpr fun x => (h x).1

/-- The number of occupied pairs among four binary occupations is at
least the occupied count minus one, with equality at counts one and two. -/
theorem quad_local {d x y z : ℝ}
    (hd : d = 0 ∨ d = 1) (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    d + x + y + z - 1 ≤ d*x + d*y + d*z + x*y + x*z + y*z := by
  rcases hd with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- Sum over the translates of the four positions 0, a, b, c.
Each translated pair contributes a correlation at its displacement. -/
theorem quad_translates (hf : Binary f) (a b c : G) :
    4*count f - (Fintype.card G : ℝ) ≤
      pair f a + pair f b + pair f c + pair f (b-a) + pair f (c-a) + pair f (c-b) := by
  have h : (∑ x, (f x + f (x+a) + f (x+b) + f (x+c) - 1)) ≤
      ∑ x, (f x*f (x+a) + f x*f (x+b) + f x*f (x+c) +
        f (x+a)*f (x+b) + f (x+a)*f (x+c) + f (x+b)*f (x+c)) :=
    Finset.sum_le_sum fun x _ => quad_local (hf x) (hf (x+a)) (hf (x+b)) (hf (x+c))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sum_shift, pair_shift] at h
  unfold count pair at h ⊢
  linarith only [h]

theorem one_rhombus (hf : Binary f) (u v : G) :
    4*count f - (Fintype.card G : ℝ) ≤
      2*pair f u + 2*pair f v + pair f (v-u) + pair f (u+v) := by
  have h := quad_translates hf u v (u+v)
  rw [show u+v-u=v by abel, show u+v-v=u by abel] at h
  linarith only [h]

/-- Three orientations of the unit rhombus give each nearest-neighbor
direction multiplicity five and each second-neighbor direction one. -/
theorem rhombus_bound (hf : Binary f) (u v : G) :
    12*count f - 3*(Fintype.card G : ℝ) ≤ 5*nn f u v + second f u v := by
  have h₁ := one_rhombus hf u v
  have h₂ := one_rhombus hf v (v-u)
  have h₃ := one_rhombus hf u (u-v)
  rw [show v-u-v = -u by abel, pair_neg, show v+(v-u)=v+v-u by abel] at h₂
  rw [show u-v-u = -v by abel, pair_neg, show u+(u-v)=u+u-v by abel,
      show u-v = -(v-u) by abel, pair_neg] at h₃
  unfold nn second
  linarith only [h₁, h₂, h₃]

end

/-- The number of occupied pairs among m occupied neighbour slots. -/
noncomputable def shellPairs (m : ℝ) : ℝ := m * (m - 1) / 2

theorem shell_natural (hf : Binary f) (u v x : G) :
    ∃ k : ℕ, around f u v x = (k : ℝ) := by
  have h (y : G) : ∃ j : ℕ, f y = (j : ℝ) := by
    rcases hf y with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨a, ha⟩ := h (x+u)
  obtain ⟨b, hb⟩ := h (x+v)
  obtain ⟨c, hc⟩ := h (x+(v-u))
  obtain ⟨d, hd⟩ := h (x+(-u))
  obtain ⟨e, he⟩ := h (x+(-v))
  obtain ⟨g, hg⟩ := h (x+(u-v))
  refine ⟨a+b+c+d+e+g, ?_⟩
  simp only [around, ha, hb, hc, hd, he, hg, Nat.cast_add]

theorem shell_consecutive (m k : ℕ) :
    0 ≤ ((m : ℝ) - k) * ((m : ℝ) - (k + 1 : ℝ)) := by
  by_cases h : k+1 ≤ m
  · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have h' : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

noncomputable def defectSix (d m : ℝ) : ℝ :=
  shellPairs m - 2*m + 3 + 2*(d*m) - 3*d

theorem shell_defect_six (hf : Binary f) (u v x : G) :
    0 ≤ defectSix (f x) (around f u v x) := by
  obtain ⟨k, hk⟩ := shell_natural hf u v x
  have h0 := shell_consecutive k 0
  have h1 := shell_consecutive k 1
  have h2 := shell_consecutive k 2
  norm_num at h0 h1 h2
  rw [hk]
  unfold defectSix shellPairs
  rcases hf x with h | h <;> rw [h] <;> linarith

noncomputable def defectFour (d m : ℝ) : ℝ :=
  shellPairs m - 2*m + 3 + d*m - 2*d

theorem shell_defect_four (hf : Binary f) (u v x : G) :
    0 ≤ defectFour (f x) (around f u v x) := by
  obtain ⟨k, hk⟩ := shell_natural hf u v x
  have h1 := shell_consecutive k 1
  have h2 := shell_consecutive k 2
  norm_num at h1 h2
  rw [hk]
  unfold defectFour shellPairs
  rcases hf x with h | h <;> rw [h] <;> linarith

/-- The three lines of the expansion are the 60°, 120° and 180° pairs
around the central site. This counts neighbour slots with multiplicity. -/
theorem shell_expand (hf : Binary f) (u v x : G) :
    shellPairs (around f u v x) =
      (f (x+u) * f (x+v) + f (x+(v-u)) * f (x+v) + f (x+(-u)) * f (x+(v-u)) +
       f (x+(-v)) * f (x+(-u)) + f (x+(-v)) * f (x+(u-v)) + f (x+(u-v)) * f (x+u)) +
      (f (x+(v-u)) * f (x+u) + f (x+(-u)) * f (x+v) + f (x+(-v)) * f (x+(v-u)) +
       f (x+(-u)) * f (x+(u-v)) + f (x+(-v)) * f (x+u) + f (x+(u-v)) * f (x+v)) +
      (f (x+(-u)) * f (x+u) + f (x+(-v)) * f (x+v) + f (x+(u-v)) * f (x+(v-u))) := by
  have h (y : G) : f y ^ 2 = f y := by rcases hf y with hy | hy <;> simp [hy]
  unfold shellPairs around
  linear_combination (h (x+u) + h (x+v) + h (x+(v-u)) + h (x+(-u)) +
    h (x+(-v)) + h (x+(u-v))) / 2

variable [Fintype G]

theorem sum_shell_pairs (hf : Binary f) (u v : G) :
    (∑ x, shellPairs (around f u v x)) =
      2*nn f u v + 2*second f u v + third f u v := by
  simp only [shell_expand hf, Finset.sum_add_distrib, pair_shift]
  rw [show v-(v-u) = u by abel,
      show v-u-(-u) = v by abel,
      show -u-(-v) = v-u by abel,
      show u-v-(-v) = u by abel,
      show u-(u-v) = v by abel,
      show u-(v-u) = u+u-v by abel,
      show v-(-u) = u+v by abel,
      show v-u-(-v) = v+v-u by abel,
      show u-v-(-u) = u+u-v by abel,
      show u-(-v) = u+v by abel,
      show v-(u-v) = v+v-u by abel,
      show u-(-u) = u+u by abel,
      show v-(-v) = v+v by abel,
      show v-u-(u-v) = v-u+(v-u) by abel]
  unfold nn second third
  ring

theorem sum_shell_count (f : G → ℝ) (u v : G) :
    (∑ x, around f u v x) = 6 * count f := by
  simp only [around, Finset.sum_add_distrib, sum_shift]
  ring

theorem sum_shell_incidence (f : G → ℝ) (u v : G) :
    (∑ x, f x * around f u v x) = 2 * nn f u v := by
  simp only [around, mul_add, Finset.sum_add_distrib]
  change pair f u + pair f v + pair f (v-u) + pair f (-u) +
    pair f (-v) + pair f (u-v) = 2 * nn f u v
  rw [pair_neg, pair_neg, show u - v = -(v-u) by abel, pair_neg]
  unfold nn
  ring

theorem sum_defectFour (hf : Binary f) (u v : G) :
    (∑ x, defectFour (f x) (around f u v x)) =
      (4*nn f u v + 2*second f u v + third f u v) -
        (14*count f - 3*(Fintype.card G : ℝ)) := by
  simp only [defectFour, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_shell_pairs hf, sum_shell_count, sum_shell_incidence,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold count
  ring

theorem third_four (hf : Binary f) (u v : G) :
    14*count f - 3*(Fintype.card G : ℝ) ≤ 4*nn f u v + 2*second f u v + third f u v := by
  rw [← sub_nonneg, ← sum_defectFour hf]
  exact Finset.sum_nonneg fun x _ => shell_defect_four hf u v x

theorem sum_defectSix (hf : Binary f) (u v : G) :
    (∑ x, defectSix (f x) (around f u v x)) =
      (6*nn f u v + 2*second f u v + third f u v) -
        (15*count f - 3*(Fintype.card G : ℝ)) := by
  simp only [defectSix, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_shell_pairs hf, sum_shell_count, sum_shell_incidence,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold count
  ring

theorem third_six (hf : Binary f) (u v : G) :
    15*count f - 3*(Fintype.card G : ℝ) ≤ 6*nn f u v + 2*second f u v + third f u v := by
  rw [← sub_nonneg, ← sum_defectSix hf]
  exact Finset.sum_nonneg fun x _ => shell_defect_six hf u v x

end FullRange

