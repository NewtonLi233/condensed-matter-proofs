import Stripe.TripleIntegral

/-!
# A positive uniform margin under mixing

No measurable choice of local slopes or constants is needed. If there
were no uniform positive margin after integration, a sequence of tests
would contradict the positive integral of their pointwise infimum. Only
this countable family is used, even for an uncountable set of tests.
-/
noncomputable section
namespace Stripe.Widths
open MeasureTheory Filter
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}

theorem uniform_family (r : Widths V μ W) {X : Type*} (P : X → ℝ) (F : X → ℝ → ℝ)
    (hp : ∀ x, 0 ≤ P x)
    (hi : ∀ x, Integrable (fun t => W t * F x t) μ)
    (hl : ∀ t, 0 < t → ∃ c : ℝ, 0 < c ∧ ∀ x, c * P x ≤ F x t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * P x ≤ ∫ t, W t * F x t ∂μ := by
  have hnon (x : X) : 0 ≤ ∫ t, W t * F x t ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [r.dom] with t ht
    obtain ⟨c,hc,hx⟩ := hl t ht.1
    exact mul_nonneg ht.2 ((mul_nonneg hc.le (hp x)).trans (hx x))
  by_contra h
  push_neg at h
  have ha (n : ℕ) := h (1 / ((n:ℝ) + 1)) (by positivity)
  choose a ha using ha
  have hpos (n : ℕ) : 0 < P (a n) := by
    by_contra! hn
    exact (not_le.mpr (ha n)) ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (hnon _))
  let G := fun n t => W t * F (a n) t / P (a n)
  let g := fun t => ⨅ n, G n t
  have hg (n : ℕ) : Integrable (G n) μ := (hi (a n)).div_const _
  have hgL (t : ℝ) (ht : 0 < t ∧ 0 ≤ W t) :
      0 ≤ g t ∧ (0 < W t → 0 < g t) ∧ ∀ n, g t ≤ G n t := by
    obtain ⟨c,hc,hx⟩ := hl t ht.1
    have hlow (n : ℕ) : W t * c ≤ G n t := by
      rw [show G n t = W t * F (a n) t / P (a n) from rfl,le_div_iff₀ (hpos n),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hx _) ht.2
    have hh : W t * c ≤ g t := le_ciInf hlow
    refine ⟨(mul_nonneg ht.2 hc.le).trans hh,fun hw => (mul_pos hw hc).trans_le hh,?_⟩
    intro n
    have hb : BddBelow (Set.range (fun j => G j t)) :=
      ⟨W t * c,by rintro _ ⟨j,rfl⟩; exact hlow j⟩
    exact ciInf_le hb n
  have hgi : Integrable g μ := by
    refine (hg 0).mono' (AEMeasurable.iInf (fun n => (hg n).aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [r.dom] with t ht
    rw [Real.norm_of_nonneg (hgL t ht).1]
    exact (hgL t ht).2.2 0
  have hgp : 0 < ∫ t, g t ∂μ := by
    have hnn : 0 ≤ᵐ[μ] g := by
      filter_upwards [r.dom] with t ht using (hgL t ht).1
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hnn hgi).mp hz.symm
    have hw : ∀ᵐ t ∂μ, W t = 0 := by
      filter_upwards [r.dom,he] with t ht he
      exact le_antisymm (le_of_not_gt fun hp => ((hgL t ht).2.1 hp).ne' he) ht.2
    have hv := r.near
    rw [(r.rep (1,0) (by decide)).2] at hv
    apply hv.ne'
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    filter_upwards [hw] with t ht
    simp [ht]
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hgp
  have hle : (∫ t, g t ∂μ) ≤ ∫ t, G n t ∂μ := by
    apply integral_mono_ae hgi (hg n)
    filter_upwards [r.dom] with t ht using (hgL t ht).2.2 n
  unfold G at hle
  rw [integral_div] at hle
  exact (not_le.mpr hn) (hle.trans ((div_lt_iff₀ (hpos n)).mpr (ha n)).le)

end Stripe.Widths
