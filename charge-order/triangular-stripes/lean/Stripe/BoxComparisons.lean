import Stripe.BoxDefs
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The open pair sum and its periodic comparison

The bound depends only on the kernel and the side. It is valid for signed
interactions and does not require a finite first moment.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology

variable {η V : Site → ℝ}

theorem openEnergy_tsum (n : ℕ) (V η : Site → ℝ) :
    openEnergy n V η = ∑' v, V v * (openCorr n η v / boxVolume n) := by
  let D := (boxSites n).biUnion (fun x => (boxSites n).image (fun y => y-x))
  have hm (x : Site) (hx : x ∈ boxSites n) (v : Site) (hv : x+v ∈ boxSites n) :
      v ∈ D :=
    mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨_,hv,add_sub_cancel_left x v⟩⟩
  have h0 (v : Site) (hv : v ∉ D) : openCorr n η v = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact if_neg (fun h => hv (hm x hx v h))
  rw [tsum_eq_sum (s := D) (fun v hv => by rw [h0 v hv,zero_div,mul_zero])]
  simp only [openEnergy,← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [openCorr,Finset.mul_sum,mul_ite_zero]
  rw [Finset.sum_comm (s := D)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← sum_filter]
  apply sum_bij' (fun y _ => y-x) (fun v _ => x+v)
  · intro y hy
    have hxy : x + (y-x) ∈ boxSites n := by rwa [add_sub_cancel]
    exact mem_filter.mpr ⟨hm x hx _ hxy,hxy⟩
  · exact fun _ hv => (mem_filter.mp hv).2
  · exact fun _ _ => add_sub_cancel _ _
  · exact fun _ _ => add_sub_cancel_left _ _
  · intro y _
    rw [add_sub_cancel]

theorem boxBound_frac (n : ℕ) (v : Site) : 0 ≤ boundaryFrac n v ∧ boundaryFrac n v ≤ 1 :=
  ⟨le_min (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),min_le_left _ _⟩

theorem boundaryFrac_limit (v : Site) :
    Tendsto (fun n => boundaryFrac n v) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  unfold boundaryFrac
  simpa only [min_eq_right (zero_le_one : (0:ℝ) ≤ 1)] using
    (tendsto_const_nhds (x := (1:ℝ))).min
      ((tendsto_const_nhds (x := ((v.1.natAbs+v.2.natAbs:ℕ):ℝ))).div_atTop hn)

theorem boxError_summable (hs : Summable V) (n : ℕ) :
    Summable (fun v => |V v| * boundaryFrac n v) :=
  Summable.of_nonneg_of_le (fun v => mul_nonneg (abs_nonneg _) (boxBound_frac n v).1)
    (fun v => mul_le_of_le_one_right (abs_nonneg _) (boxBound_frac n v).2) hs.abs

theorem boxError_limit (hs : Summable V) : Tendsto (fun n => boxError n V) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun n v => |V v| * boundaryFrac n v)
    (g := fun _ => 0) (𝓕 := atTop) hs.abs (by
      intro v
      simpa only [mul_zero] using (boundaryFrac_limit v).const_mul |V v|) (by
      apply Eventually.of_forall
      intro n v
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (boxBound_frac n v).1)]
      exact mul_le_of_le_one_right (abs_nonneg _) (boxBound_frac n v).2)
  simpa only [tsum_zero] using h

theorem boxMean_nonneg (n : ℕ) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ boxMean n f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (boxVolume_pos n).le

theorem boxMean_le_one (n : ℕ) {f : Site → ℝ} (hf : ∀ x, f x ≤ 1) : boxMean n f ≤ 1 := by
  rw [boxMean,div_le_iff₀ (boxVolume_pos n),one_mul,boxVolume_eq]
  refine (Finset.sum_le_sum (s := boxSites n) (fun x _ => hf x)).trans ?_
  simp

theorem boxMean_boundary (n : ℕ) (v : Site) (f g : Site → ℝ)
    (hc : ∀ x ∈ boxSites n, x+v ∈ boxSites n → f x = g x)
    (hb : ∀ x ∈ boxSites n, |f x - g x| ≤ 1) :
    |boxMean n f - boxMean n g| ≤ boundaryFrac n v := by
  rw [boxMean,boxMean,← sub_div,abs_div,abs_of_pos (boxVolume_pos n),← sum_sub_distrib]
  refine le_trans (div_le_div_of_nonneg_right ?_ (boxVolume_pos n).le) (box_miss_fraction n v)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold boxMiss
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : x+v ∈ boxSites n
  · rw [if_neg (not_not.mpr h),hc x hx h,sub_self,abs_zero]
  · rw [if_pos h]
    exact hb x hx

theorem BinaryField.product {η : Site → ℝ} (h : BinaryField η) (x y : Site) :
    0 ≤ η x * η y ∧ η x * η y ≤ 1 := by
  rcases h x with hx|hx <;> rcases h y with hy|hy <;> simp [hx,hy]

theorem BinaryField.openCorr_bounds (h : BinaryField η) (n : ℕ) (v : Site) :
    0 ≤ openCorr n η v / boxVolume n ∧ openCorr n η v / boxVolume n ≤ 1 := by
  let g := fun x => if x+v ∈ boxSites n then η x * η (x+v) else 0
  have hb (x : Site) : 0 ≤ g x ∧ g x ≤ 1 := by
    unfold g
    split
    · exact h.product _ _
    · norm_num
  exact ⟨boxMean_nonneg n (f := g) (fun x => (hb x).1),
    boxMean_le_one n (f := g) (fun x => (hb x).2)⟩

theorem BinaryField.corr_boundary (h : BinaryField η) (n : ℕ) (v : Site) :
    |openCorr n η v / boxVolume n - corr (restrictBox n η) (red (n+1) v) / boxVolume n| ≤
      boundaryFrac n v := by
  unfold corr
  rw [sum_on_box n]
  let F := fun x => if x+v ∈ boxSites n then η x * η (x+v) else 0
  let G := fun x => restrictBox n η (red (n+1) x) *
      restrictBox n η (red (n+1) x + red (n+1) v)
  apply boxMean_boundary n v F G
  · intro x hx hv
    simp only [F,G,if_pos hv,← red_add_box,restrictBox,Function.comp_apply,
      boxPoint_red n hx, boxPoint_red n hv]
  · intro x hx
    unfold F G
    simp only [restrictBox,Function.comp_apply,boxPoint_red n hx]
    split
    · rename_i hv
      rw [← red_add_box,boxPoint_red n hv,sub_self,abs_zero]
      norm_num
    · rw [zero_sub,abs_neg,abs_of_nonneg (h.product _ _).1]
      exact (h.product _ _).2

theorem BinaryField.periodicCorr_bounds (h : BinaryField η) (n : ℕ) (v : Site) :
    0 ≤ corr (restrictBox n η) (red (n+1) v) / boxVolume n ∧
    corr (restrictBox n η) (red (n+1) v) / boxVolume n ≤ 1 := by
  unfold corr
  rw [sum_on_box n]
  let g := fun x => restrictBox n η (red (n+1) x) *
      restrictBox n η (red (n+1) x + red (n+1) v)
  have hb (x : Site) : 0 ≤ g x ∧ g x ≤ 1 := h.product _ _
  exact ⟨boxMean_nonneg n (f := g) (fun x => (hb x).1),
    boxMean_le_one n (f := g) (fun x => (hb x).2)⟩

theorem abs_weighted_le {P : Site → ℝ} (hp : ∀ v, 0 ≤ P v ∧ P v ≤ 1) (V : Site → ℝ)
    (v : Site) : |V v * P v| ≤ |V v| := by
  rw [abs_mul,abs_of_nonneg (hp v).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp v).2

theorem summable_weighted {P : Site → ℝ} (hp : ∀ v, 0 ≤ P v ∧ P v ≤ 1) (hs : Summable V) :
    Summable fun v => V v * P v :=
  Summable.of_norm_bounded _ hs.abs (fun v => by
    rw [Real.norm_eq_abs]
    exact abs_weighted_le hp V v)

theorem openEnergy_le (hs : Summable V) (h : BinaryField η) (n : ℕ) :
    openEnergy n V η ≤ ∑' v, |V v| := by
  rw [openEnergy_tsum]
  exact Summable.tsum_le_tsum (fun v =>
    (le_abs_self _).trans (abs_weighted_le (h.openCorr_bounds n) V v))
      (summable_weighted (h.openCorr_bounds n) hs) hs.abs

theorem box_energy_error (hs : Summable V) (h : BinaryField η) (n : ℕ) :
    |openEnergy n V η - energy V (restrictBox n η) / boxVolume n| ≤ boxError n V := by
  let P := fun v => openCorr n η v / boxVolume n
  let U := fun v => corr (restrictBox n η) (red (n+1) v) / boxVolume n
  have hP : Summable (fun v => V v * P v) := summable_weighted (h.openCorr_bounds n) hs
  have hU : Summable (fun v => V v * U v) := summable_weighted (h.periodicCorr_bounds n) hs
  have hu : energy V (restrictBox n η) / boxVolume n = ∑' v, V v * U v := by
    simp only [U,energy,← mul_div_assoc,tsum_div_const]
  rw [openEnergy_tsum,hu,← hP.tsum_sub hU,← Real.norm_eq_abs]
  have hd := (hP.sub hU).norm
  refine (norm_tsum_le_tsum_norm hd).trans
    (Summable.tsum_le_tsum ?_ hd (boxError_summable hs n))
  intro v
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.corr_boundary n v) (abs_nonneg _)

end Stripe
