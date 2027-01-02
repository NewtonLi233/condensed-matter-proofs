import Stripe.NeutralBoxHeat
import Stripe.NeutralRelationTheta

/-!
# Uniform low-parameter estimate for an interior dipole field

A Gaussian second difference has an elementary one-sided bound from
the tangent to the exponential. Every dipole has the same orientation
and a nonnegative coefficient, so this one-sided estimate suffices.
-/
noncomputable section
namespace Stripe.NeutralBox
open Real Finset

private theorem zero_range {t : ℝ} (ht : 0 < t) (hu : t ≤ 4) (k : ℕ) (hk : 1 ≤ 4^k*t) :
    t * theta t 0 0 ≤ 4 * theta 1 0 0 := by
  have high {t : ℝ} (h : 1 ≤ t) (hu : t ≤ 4) : t * theta t 0 0 ≤ 4 * theta 1 0 0 := by
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one h
    have hm : theta t 0 0 ≤ theta 1 0 0 := by
      rw [theta_origin,theta_origin]
      refine Summable.tsum_le_tsum ?_ (gauss_summable ht) (gauss_summable zero_lt_one)
      intro v
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (lattice_Q_nonneg v))
    exact mul_le_mul hu hm (Neutral.theta_pos _ _ ht).le (by norm_num)
  induction k generalizing t with
  | zero => exact high (by simpa using hk) hu
  | succ k ih =>
    rcases le_total 1 t with h|h
    · exact high h hu
    have hi := ih (t := 4*t) (by positivity) (by linarith) (by rw [pow_succ,mul_assoc] at hk; exact hk)
    have he := NeutralRelation.heat_M ht
    have hp := Neutral.theta_pos π 0 ht
    linarith only [hi,mul_pos ht hp,congrArg (t * ·) he]

theorem zero_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * theta t 0 0 ≤ 4 * theta 1 0 0 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : (1:ℝ)<4)
  exact zero_range ht (by linarith) k ((div_lt_iff₀ ht).mp hk).le

theorem gaussian_diff (t : ℝ) (z v : Site) :
    2*gauss t z - gauss t (z+v) - gauss t (z-v) ≤
      2*t*(Q v:ℝ)*gauss t z := by
  have ht (w : Site) : (-t * (Q w:ℝ) + t*(Q z:ℝ) + 1) * gauss t z ≤ gauss t w := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [gauss,←exp_add]
    congr 1
    ring
  have hq : (Q (z+v):ℝ) + (Q (z-v):ℝ) = 2*(Q z:ℝ) + 2*(Q v:ℝ) := by
    simp only [q_cast,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Int.cast_add,
      Int.cast_sub]
    ring
  linear_combination ht (z+v) + ht (z-v) + t * gauss t z * hq

def head (n : ℕ) (η : Site → ℝ) (v x : Site) :=
  if x-v ∈ boxSites n then η x else 0

def dipole (n : ℕ) (η : Site → ℝ) (v x : Site) :=
  head n η v x - if x+v ∈ boxSites n then η (x+v) else 0

theorem dipole_pairing (n : ℕ) (η : Site → ℝ) (v : Site) (F : Site → ℝ) :
    ∑ x ∈ boxSites n, dipole n η v x * F x =
      ∑ x ∈ boxSites n, head n η v x * (F x - F (x-v)) := by
  simp only [dipole,sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  simp only [head,ite_mul,zero_mul,←Finset.sum_filter]
  apply sum_bij' (fun x _ => x+v) (fun x _ => x-v)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [add_sub_cancel_right]; exact (mem_filter.mp hx).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [sub_add_cancel]; exact (mem_filter.mp hx).1⟩
  · exact fun x _ => add_sub_cancel_right _ _
  · exact fun x _ => sub_add_cancel _ _
  · intro x _
    rw [add_sub_cancel_right]

theorem dipole_energy (n : ℕ) (η : Site → ℝ) (v : Site) (g : Site → ℝ) :
    openEnergy n g (dipole n η v) =
      (∑ x ∈ boxSites n, ∑ y ∈ boxSites n,
        (2*g (y-x) - g (y-x+v) - g (y-x-v)) * (head n η v x * head n η v y)) / boxVolume n := by
  let D := dipole n η v
  let H := head n η v
  let F := fun x => ∑ y ∈ boxSites n, H y * (g (y-x) - g (y-v-x))
  have he (x : Site) :
      ∑ y ∈ boxSites n, g (y-x) * (D x * D y) = D x * F x := by
    unfold F
    rw [show (∑ y ∈ boxSites n, H y * (g (y-x) - g (y-v-x))) =
      ∑ y ∈ boxSites n, D y * g (y-x) from (dipole_pairing n η v (fun y => g (y-x))).symm,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [openEnergy,Finset.sum_congr rfl (fun x _ => he x),dipole_pairing]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold F
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show y-v-x = y-x-v by abel,show y-(x-v) = y-x+v by abel,
    show y-v-(x-v) = y-x by abel]
  unfold H
  ring

theorem dipole_bound {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    openEnergy n (gauss t) (dipole n η v) ≤ 8*(Q v:ℝ)*theta 1 0 0 := by
  have hh (x : Site) : 0 ≤ head n η v x ∧ head n η v x ≤ 1 := by
    unfold head
    split
    · exact h.bounds _
    · norm_num
  have hq := lattice_Q_nonneg v
  have hp (z : Site) : 0 ≤ gauss t z := (exp_pos _).le
  have he : openEnergy n (gauss t) (dipole n η v) ≤
      2*t*(Q v:ℝ) * openEnergy n (gauss t) (head n η v) := by
    rw [dipole_energy,openEnergy,←mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (boxVolume_pos _).le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [←mul_assoc (2*t*(Q v:ℝ))]
    exact mul_le_mul_of_nonneg_right (gaussian_diff t (y-x) v)
      (mul_nonneg (hh _).1 (hh _).1)
  have hb := bounded_energy (gauss_summable ht) hp (f := head n η v)
    (fun x => by rw [abs_of_nonneg (hh x).1]; exact (hh x).2) n
  rw [←theta_origin] at hb
  exact he.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb)
    (by positivity : 0 ≤ 2*t*(Q v:ℝ))).trans
    (by linarith only [mul_le_mul_of_nonneg_left (zero_bound ht hu) hq]))

end Stripe.NeutralBox
