import Stripe.AtomicLawDefs

/-!
# Periodized restrictions converge in mean energy

For a displacement v, the only changed pairs cross a seam. Their mean
is bounded by the diagonal second moment, uniformly in the displacement
and the size. This gives convergence by summability of |V| alone.
-/
noncomputable section
namespace Stripe.IntegerStationary
open MeasureTheory Finset Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → Site → ℝ} {V : Site → ℝ}

private def wrap (n : ℕ) (V : Site → ℝ) (q : Cell (n+1)) (v : Site) :=
  if q = red (n+1) v then V v else 0

private theorem wrap_sum (hs : Summable V) (n : ℕ) (g : Cell (n+1) → ℝ) :
    (∑' v, V v * g (red (n+1) v)) =
      ∑ q : Cell (n+1), (∑' v, wrap n V q v) * g q := by
  have hi (q : Cell (n+1)) : Summable (wrap n V q) := by
    refine Summable.of_norm_bounded _ hs.abs fun v => ?_
    rw [Real.norm_eq_abs,wrap]
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  simp_rw [←tsum_mul_right]
  rw [←Summable.tsum_finsetSum (fun q _ => (hi q).mul_right (g q))]
  apply tsum_congr
  intro v
  simp [wrap,ite_mul]

def expected (μ : Measure Ω) (F : Ω → Site → ℝ) (n : ℕ) (q : Cell (n+1)) :=
  ∫ ω, corr (restrictBox n (F ω)) q / boxVolume n ∂μ

def sample (F : Ω → Site → ℝ) (V : Site → ℝ) (n : ℕ) (ω : Ω) :=
  energy V (restrictBox n (F ω)) / boxVolume n

omit [MeasurableSpace Ω] in
private theorem sample_repr (F : Ω → Site → ℝ) (hs : Summable V) (n : ℕ) (ω : Ω) :
    sample F V n ω = ∑ q : Cell (n+1), (∑' v, wrap n V q v) *
      (corr (restrictBox n (F ω)) q / boxVolume n) := by
  rw [sample,energy,wrap_sum hs n,Finset.sum_div]
  simp only [mul_div_assoc]

variable (h : IntegerStationary μ F)
include h

theorem corr_int (n : ℕ) (q : Cell (n+1)) :
    Integrable (fun ω => corr (restrictBox n (F ω)) q / boxVolume n) μ :=
  (integrable_finset_sum univ fun x _ =>
    h.pair_integrable (boxPoint n x) (boxPoint n (x+q))).div_const _

theorem sample_int (hs : Summable V) (n : ℕ) : Integrable (sample F V n) μ := by
  have he : sample F V n = fun ω => ∑ q : Cell (n+1), (∑' v, wrap n V q v) *
      (corr (restrictBox n (F ω)) q / boxVolume n) := funext (sample_repr F hs n)
  rw [he]
  exact integrable_finset_sum univ fun q _ => (h.corr_int n q).const_mul _

theorem sample_mean (hs : Summable V) (n : ℕ) :
    (∫ ω, sample F V n ω ∂μ) = ∑' v, V v * expected μ F n (red (n+1) v) := by
  simp_rw [sample_repr F hs]
  rw [integral_finset_sum _ (fun q _ => (h.corr_int n q).const_mul _),wrap_sum hs n]
  simp only [integral_const_mul,expected]

theorem expected_repr (n : ℕ) (q : Cell (n+1)) :
    expected μ F n q =
      (∑ x : Cell (n+1), lawPair μ F (boxPoint n (x+q) - boxPoint n x)) / boxVolume n := by
  simp only [expected,corr,restrictBox,Function.comp_apply]
  rw [integral_div,integral_finset_sum _ (fun x _ => h.pair_integrable _ _)]
  simp only [h.pair]

theorem expected_bound (n : ℕ) (q : Cell (n+1)) :
    0 ≤ expected μ F n q ∧ expected μ F n q ≤ lawPair μ F 0 := by
  rw [h.expected_repr]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (h.pair_range _).1) (boxVolume_pos n).le,?_⟩
  rw [div_le_iff₀ (boxVolume_pos n),mul_comm _ (boxVolume n),boxVolume,volume,
    ←card_univ,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => (h.pair_range _).2

theorem expected_error (n : ℕ) (v : Site) :
    |expected μ F n (red (n+1) v) - lawPair μ F v| ≤ lawPair μ F 0 * boundaryFrac n v := by
  let g := fun x => lawPair μ F (boxPoint n (red (n+1) x + red (n+1) v) - boxPoint n (red (n+1) x))
  have he : expected μ F n (red (n+1) v) = (∑ x ∈ boxSites n, g x) / boxVolume n := by
    rw [h.expected_repr,sum_on_box n]
  have hc : (∑ _x ∈ boxSites n, lawPair μ F v) / boxVolume n = lawPair μ F v := by
    rw [Finset.sum_const,nsmul_eq_mul,←boxVolume_eq,mul_div_cancel_left₀ _ (boxVolume_pos n).ne']
  have hb (x : Site) (hx : x ∈ boxSites n) : |g x - lawPair μ F v| ≤
      if x+v ∉ boxSites n then lawPair μ F 0 else 0 := by
    by_cases hv : x+v ∈ boxSites n
    · rw [if_neg (not_not.mpr hv)]
      simp only [g,←red_add_box,boxPoint_red n hv,boxPoint_red n hx,add_sub_cancel_left,
        sub_self,abs_zero,le_refl]
    · rw [if_pos hv,abs_le]
      have hg : 0 ≤ g x ∧ g x ≤ lawPair μ F 0 := h.pair_range _
      have hh := h.pair_range v
      constructor <;> linarith only [hg.1,hg.2,hh.1,hh.2]
  have hm := mul_le_mul_of_nonneg_left (box_miss_fraction n v) (h.pair_range 0).1
  rw [←mul_div_assoc,mul_comm (lawPair _ _ _),boxMiss,←nsmul_eq_mul,←Finset.sum_const,
    Finset.sum_filter] at hm
  rw [he,←hc,←sub_div,abs_div,abs_of_pos (boxVolume_pos n),←Finset.sum_sub_distrib]
  exact (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb))
    (boxVolume_pos n).le).trans hm

theorem expected_limit (v : Site) :
    Tendsto (fun n => expected μ F n (red (n+1) v)) atTop (𝓝 (lawPair μ F v)) := by
  rw [←tendsto_sub_nhds_zero_iff]
  have hz := (boundaryFrac_limit v).const_mul (lawPair μ F 0)
  rw [mul_zero] at hz
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact h.expected_error n v) hz

theorem energy_limit (hs : Summable V) :
    Tendsto (fun n => ∫ ω, sample F V n ω ∂μ) atTop (𝓝 (lawEnergy μ F V)) := by
  simp_rw [h.sample_mean hs]
  refine tendsto_tsum_of_dominated_convergence (f := fun n v => V v * expected μ F n (red (n+1) v))
    (g := fun v => V v * lawPair μ F v) (hs.abs.mul_right (lawPair μ F 0)) ?_ ?_
  · intro v
    exact (h.expected_limit v).const_mul _
  · apply Eventually.of_forall
    intro n v
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.expected_bound n _).1]
    exact mul_le_mul_of_nonneg_left (h.expected_bound n _).2 (abs_nonneg _)

end Stripe.IntegerStationary
