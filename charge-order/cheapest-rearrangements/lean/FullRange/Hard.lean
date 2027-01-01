import FullRange.Local
import FullRange.Tail
import FullRange.Rigidity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace FullRange

/-- The two nonnegative integer sector coordinates of a same-colour orbit.
The application puts weight zero at m=0. -/
abbrev Sector := ℕ × ℕ

noncomputable def length6 (i : Sector) : ℝ := (i.1 : ℝ) + i.2

structure Core where
  A : ℝ
  C : ℝ
  w : Sector → ℝ
  S : ℝ
  T : ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : HasSum w S
  moment : HasSum (fun i => w i * length6 i) T
  hC : 0 ≤ C
  hT : 2*C ≤ T

noncomputable def Core.kappa (H : Core) := H.A - 5*H.T + 4*H.C
noncomputable def Core.mu (H : Core) := 3*H.S + 9*H.T - 9*H.C

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℝ}

noncomputable def rotated (f : G → ℝ) (U V : G) (i : Sector) : ℝ :=
  orbit f (i.1 • U + i.2 • V) (i.1 • V + i.2 • (V-U))

noncomputable def sameSum (H : Core) (f : G → ℝ) (U V : G) : ℝ :=
  ∑' i, H.w i * rotated f U V i

theorem same_bounds (H : Core) (hf : Binary f) (U V : G) :
    H.S*(3*count f) - H.T*(3*count f-orbit f U V) ≤ sameSum H f U V ∧
    sameSum H f U V ≤ H.S*(3*count f) := by
  have h0 (i : Sector) : 0 ≤ H.w i * rotated f U V i :=
    mul_nonneg (H.nonneg i) (orbit_nonnegative hf _ _)
  have h1 (i : Sector) : H.w i * rotated f U V i ≤ H.w i * (3*count f) := by
    apply mul_le_mul_of_nonneg_left _ (H.nonneg i)
    have h (a b : G) : orbit f a b ≤ 3*count f := by
      rw [← sub_nonneg,orbit_loss]
      exact add_nonneg (add_nonneg (loss_nonnegative hf _) (loss_nonnegative hf _))
        (loss_nonnegative hf _)
    exact h _ _
  have top := H.mass.mul_right (3*count f)
  have conv := Summable.of_nonneg_of_le h0 h1 top.summable
  refine ⟨?_,hasSum_le h1 conv.hasSum top⟩
  apply hasSum_le _ (top.sub (H.moment.mul_right (3*count f-orbit f U V))) conv.hasSum
  intro i
  have ht := mul_le_mul_of_nonneg_left (orbit_tail hf U V i.1 i.2) (H.nonneg i)
  unfold length6 rotated
  linarith only [ht]

theorem orbit_second (f : G → ℝ) (u v : G) :
    orbit f (u+v) (v+v-u) = second f u v := by
  unfold orbit second
  rw [show v+v-u-(u+v) = -(u+u-v) by abel,pair_neg]

noncomputable def hard (H : Core) (f : G → ℝ) (u v : G) : ℝ :=
  H.A*nn f u v + H.C*third f u v + sameSum H f (u+v) (v+v-u)

/-- Real-space coercivity after summing infinitely many same-colour shells. -/
theorem hard_floor (H : Core) (hf : Binary f) (u v : G) :
    let N := (Fintype.card G : ℝ)
    H.S*N + H.mu*(count f-N/3) + H.kappa*nn f u v ≤ hard H f u v := by
  have hs := (same_bounds H hf (u+v) (v+v-u)).1
  rw [orbit_second] at hs
  have hr := mul_le_mul_of_nonneg_left (rhombus_bound hf u v) (sub_nonneg.mpr H.hT)
  have hd := mul_le_mul_of_nonneg_left (third_six hf u v) H.hC
  dsimp only [hard, Core.mu, Core.kappa]
  linarith only [hs,hr,hd]

variable {q : ℕ} [NeZero q]

theorem crystal_pair (r : ZMod 3) (d : Torus q) (hd : color d = 0) :
    pair (crystal r) d = count (crystal (q:=q) r) := by
  apply Finset.sum_congr rfl
  intro x _
  unfold crystal
  rw [color_add,hd,add_zero]
  split <;> norm_num

theorem crystal_off (r : ZMod 3) (d : Torus q) (hd : color d ≠ 0) :
    pair (crystal r) d = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  unfold crystal
  rw [color_add]
  by_cases h : color x = r
  · simp [h,hd]
  · simp [h]

theorem crystal_shells (r : ZMod 3) :
    let f := crystal (q:=q) r
    nn f (1,0) (0,1) = 0 ∧
      second f (1,0) (0,1) = Fintype.card (Torus q) ∧
      third f (1,0) (0,1) = 0 := by
  obtain ⟨hu,hv⟩ := color_units (q:=q)
  refine ⟨(nn_zero_perfect (crystal_binary r) _ _ (crystal_count r)).mpr (crystal_perfect r),?_,?_⟩
  · unfold second
    rw [crystal_pair,crystal_pair,crystal_pair]
    · linarith only [crystal_count (q:=q) r]
    all_goals simp only [color_add,color_sub,hu,hv]; decide
  · unfold third
    rw [crystal_off,crystal_off,crystal_off]
    · norm_num
    all_goals simp only [color_add,color_sub,hu,hv]; decide

theorem crystal_hard (H : Core) (r : ZMod 3) :
    hard H (crystal (q:=q) r) (1,0) (0,1) = H.S * Fintype.card (Torus q) := by
  obtain ⟨ha,hb,hc⟩ := crystal_shells (q:=q) r
  have hs := same_bounds H (crystal_binary (q:=q) r) ((1,0)+(0,1)) ((0,1)+(0,1)-(1,0))
  rw [orbit_second,hb,crystal_count,sub_self,mul_zero,sub_zero] at hs
  unfold hard
  rw [ha,hc,mul_zero,mul_zero,zero_add,zero_add]
  exact le_antisymm hs.2 hs.1

end FullRange
