import Stripe.GasDefs
import Mathlib.Tactic.NormNum

/-!
# The nearest-neighbour constraint and the translation defect

Each upward elementary triangle contains three possible occupied bonds.
The convex lower envelope in the mean occupation is the maximum of three
affine functions. Its kinks at one and two particles per triangle are
independent of any period-cell assumption.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

theorem sum_shift (f : Cell L → ℝ) (v : Cell L) :
    (∑ p, f (p+v)) = ∑ p, f p :=
  Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)

theorem total_population (f : Cell L → ℝ) :
    (∑ p, f p) = volume L * density f := by
  rw [density,mul_div_cancel₀ _ (volume_pos L).ne']

omit [NeZero L] in
theorem IsBinary.sq (hf : IsBinary f) (p : Cell L) : f p ^ 2 = f p := by
  rcases hf p with h|h <;> rw [h] <;> norm_num

omit [NeZero L] in
theorem IsBinary.nonneg (hf : IsBinary f) (p : Cell L) : 0 ≤ f p := by
  exact (hf p).elim (fun h => h.ge) (fun h => h.symm ▸ zero_le_one)

omit [NeZero L] in
theorem IsBinary.le_one (hf : IsBinary f) (p : Cell L) : f p ≤ 1 := by
  exact (hf p).elim (fun h => h.symm ▸ zero_le_one) (fun h => h.le)

theorem IsBinary.corr_zero (hf : IsBinary f) :
    corr f 0 = volume L * density f := by
  unfold corr
  simp only [add_zero]
  refine (Finset.sum_congr rfl ?_).trans (total_population f)
  intro x _
  simpa only [pow_two] using hf.sq x

theorem diffSq_eq (f : Cell L → ℝ) (v : Cell L) :
    diffSq f v = 2 * (corr f 0 - corr f v) := by
  unfold diffSq corr
  simp only [add_zero, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, ← sq]
  rw [sum_shift (fun p => f p^2) v]
  rw [Finset.sum_congr rfl (fun x _ => mul_comm (f (x+v)) (f x))]
  ring

theorem diffSq_nonneg (f : Cell L → ℝ) (v : Cell L) : 0 ≤ diffSq f v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem diffSq_zero_iff (f : Cell L → ℝ) (v : Cell L) :
    diffSq f v = 0 ↔ ∀ p, f (p+v) = f p := by
  rw [diffSq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [mem_univ,forall_const,sq_eq_zero_iff,sub_eq_zero]

theorem defects_nonneg (f : Cell L → ℝ) : 0 ≤ defects f :=
  add_nonneg (add_nonneg (diffSq_nonneg _ _) (diffSq_nonneg _ _)) (diffSq_nonneg _ _)

theorem defects_zero_iff (f : Cell L → ℝ) : defects f = 0 ↔ periodTwo f := by
  rw [defects,add_eq_zero_iff_of_nonneg (add_nonneg (diffSq_nonneg _ _) (diffSq_nonneg _ _))
    (diffSq_nonneg _ _), add_eq_zero_iff_of_nonneg (diffSq_nonneg _ _) (diffSq_nonneg _ _)]
  simp only [diffSq_zero_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro p
  have e : p + ((2,-2) : Cell L) + (0,2) = p + (2,0) := by
    rw [add_assoc]
    congr 1
    apply Prod.ext <;> simp
  exact (h.2 (p + (2,-2))).symm.trans ((congrArg f e).trans (h.1 p))

def triangleBonds (f : Cell L → ℝ) (p : Cell L) : ℝ :=
  f p * f (p+(1,0)) + f p * f (p+(0,1)) + f (p+(0,1)) * f (p+(1,0))

def triangleN (f : Cell L → ℝ) (p : Cell L) : ℝ :=
  f p + f (p+(1,0)) + f (p+(0,1))

theorem NN_triangle (f : Cell L → ℝ) : NN f = ∑ p, triangleBonds f p := by
  unfold NN corr triangleBonds
  simp only [Finset.sum_add_distrib]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.addRight (0,1))
  intro p
  have e : p + ((0,1) : Cell L) + (1,-1) = p + (1,0) := by
    rw [add_assoc]
    congr 1
    apply Prod.ext <;> simp
  change f (p+(0,1)) * f (p+(1,0)) = f (p+(0,1)) * f (p+(0,1)+(1,-1))
  rw [e]

theorem triangleN_sum (f : Cell L → ℝ) :
    (∑ p, triangleN f p) = 3 * (volume L * density f) := by
  unfold triangleN
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_shift f (1,0),
    sum_shift f (0,1),total_population f]
  ring

omit [NeZero L] in
theorem IsBinary.triangle_bounds (hf : IsBinary f) (p : Cell L) :
    0 ≤ triangleBonds f p ∧ triangleN f p - 1 ≤ triangleBonds f p ∧
      2 * triangleN f p - 3 ≤ triangleBonds f p := by
  unfold triangleBonds triangleN
  rcases hf p with hp|hp <;> rcases hf (p+(1,0)) with hx|hx <;>
    rcases hf (p+(0,1)) with hy|hy <;> rw [hp,hx,hy] <;> norm_num

theorem NN_bound (hf : IsBinary f) : volume L * nnFloor (density f) ≤ NN f := by
  have h0 := Finset.sum_nonneg (s := univ) (fun p _ => (hf.triangle_bounds p).1)
  have h1 := Finset.sum_le_sum (s := univ) (fun p _ => (hf.triangle_bounds p).2.1)
  have h2 := Finset.sum_le_sum (s := univ) (fun p _ => (hf.triangle_bounds p).2.2)
  have hV : ((Fintype.card (Cell L) : ℕ):ℝ) = volume L := rfl
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, triangleN_sum, Finset.sum_const,
    card_univ,nsmul_eq_mul,hV,mul_one] at h1 h2
  rw [NN_triangle,nnFloor,mul_max_of_nonneg _ _ (volume_pos L).le,
    mul_max_of_nonneg _ _ (volume_pos L).le, mul_zero]
  exact max_le (max_le h0 (by linarith)) (by linarith)

end Stripe
