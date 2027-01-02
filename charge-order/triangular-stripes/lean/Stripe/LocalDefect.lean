import Stripe.LocalDefs

/-!
# Integer cost of a nonempty neutral perturbation

An edit has both a positive and a negative entry. Along every double
step, each sign has a forward endpoint. Each contributes at least one
unit to the directed loss, or two units to the squared translation
defect. The three axes therefore cost at least twelve.
-/

noncomputable section
namespace Stripe.Local.Edit
open Finset

variable {A : Motif} {d : Site → ℝ} {v : Site} (hd : Edit A d)
include hd

theorem jump_hasSum (hv : red 2 v = 0) :
    HasSum (jump A d v) (2 * ((∑' p, d p) - deltaCorr A d v)) := by
  have h := hd.d_summable.hasSum
  have h' : HasSum (fun p => d (p+v)) (∑' p, d p) := (Equiv.addRight v).hasSum_iff.mpr h
  have hp : HasSum (pairChange A d v) (deltaCorr A d v) := (hd.change_hasSum v).summable.hasSum
  have hs := (h'.add h).sub (hp.mul_left 2)
  rw [← two_mul,← mul_sub] at hs
  apply hs.congr_fun
  intro p
  rw [jump,sub_sq,hd.sq,hd.sq]
  simp only [pairChange,edited,reference_shift A hv]
  nlinarith only [reference_sq A p]

theorem axis_eq (hv : red 2 v = 0) :
    axisDefect A d v = 2*((∑' p, d p) - deltaCorr A d v) := (hd.jump_hasSum hv).tsum_eq

theorem loss_eq (hv : red 2 v = 0) : (∑' p, d p) - deltaCorr A d v =
    ∑ p ∈ hd.sites, d p * (d p - d (p+v)) := by
  calc
    _ = (∑ p ∈ hd.sites, d p) -
        ∑ p ∈ hd.sites, d p * (edited A d (p+v) + reference A (p-v)) := by
          rw [hd.count,hd.deltaCorr_eq]
    _ = _ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      simp only [edited,reference_shift A hv,reference_unshift A hv]
      have h := hd.sq p
      unfold edited at h
      nlinarith only [h,reference_sq A p]

theorem exists_signs (hzero : (∑' p, d p) = 0) (hne : d ≠ 0) :
    (∃ p ∈ hd.sites, d p = 1) ∧ (∃ p ∈ hd.sites, d p = -1) := by
  have nontriv : ¬ (∀ p ∈ hd.sites, d p = 0) := by
    intro hn
    apply hne
    funext p
    by_cases hp : p ∈ hd.sites
    · exact hn p hp
    · exact hd.off hp
  constructor
  · by_contra! h
    have hg : ∀ p ∈ hd.sites, 0 ≤ -d p := by
      intro p hp
      rcases hd.d_values p with e|e|e
      · rw [e]; norm_num
      · rw [e]; norm_num
      · exact (h p hp e).elim
    have eq := (sum_eq_zero_iff_of_nonneg hg).mp (by rw [sum_neg_distrib,hd.count,hzero,neg_zero])
    exact nontriv (fun p hp => neg_eq_zero.mp (eq p hp))
  · by_contra! h
    have hg : ∀ p ∈ hd.sites, 0 ≤ d p := by
      intro p hp
      rcases hd.d_values p with e|e|e
      · exact (h p hp e).elim
      · rw [e]
      · rw [e]; norm_num
    exact nontriv ((sum_eq_zero_iff_of_nonneg hg).mp (hd.count.trans hzero))

private theorem endpoint {s : ℝ} (hs : s ≠ 0) (hh : ∃ p ∈ hd.sites, d p = s)
    (dir : Site → ℤ) (hdv : ∀ p, dir p < dir (p+v)) :
    ∃ p ∈ hd.sites, d p = s ∧ d (p+v) ≠ s := by
  let B := hd.sites.filter (fun p => d p = s)
  have hb : B.Nonempty := by
    obtain ⟨p,hp,he⟩ := hh
    exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image B dir hb
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  refine ⟨p,h1,h2,?_⟩
  intro h
  exact (not_le.mpr (hdv p)) (hm _ (mem_filter.mpr ⟨(hd.mem_sites _).mpr (h.trans_ne hs),h⟩))

theorem axis_lower (hzero : (∑' p, d p) = 0) (hne : d ≠ 0) (hv : red 2 v = 0)
    (dir : Site → ℤ) (hdv : ∀ p, dir p < dir (p+v)) : 4 ≤ axisDefect A d v := by
  let f := fun p => d p * (d p-d (p+v))
  have h0 (p : Site) : 0 ≤ f p := by
    unfold f
    rcases hd.d_values p with e|e|e <;> rw [e] <;>
      linarith [(abs_le.mp (hd.d_abs (p+v))).1,(abs_le.mp (hd.d_abs (p+v))).2]
  have hsigns := hd.exists_signs hzero hne
  obtain ⟨p,hp,ep,outp⟩ := hd.endpoint (by norm_num : (1:ℝ) ≠ 0) hsigns.1 dir hdv
  obtain ⟨q,hq,eq,outq⟩ := hd.endpoint (by norm_num : (-1:ℝ) ≠ 0) hsigns.2 dir hdv
  have hpq : p ≠ q := by rintro rfl; linarith
  have fp : 1 ≤ f p := by
    unfold f
    rw [ep]
    rcases hd.d_values (p+v) with e|e|e
    · rw [e]; norm_num
    · rw [e]; norm_num
    · exact (outp e).elim
  have fq : 1 ≤ f q := by
    unfold f
    rw [eq]
    rcases hd.d_values (q+v) with e|e|e
    · exact (outq e).elim
    · rw [e]; norm_num
    · rw [e]; norm_num
  have hpq' : ({p,q} : Finset Site) ⊆ hd.sites := by
    exact insert_subset hp (singleton_subset_iff.mpr hq)
  have hsum : (∑ x ∈ ({p,q} : Finset Site), f x) ≤ ∑ x ∈ hd.sites, f x :=
    sum_le_sum_of_subset_of_nonneg hpq' (fun x _ _ => h0 x)
  rw [sum_pair hpq] at hsum
  change f p + f q ≤ ∑ x ∈ hd.sites, d x*(d x - d (x+v)) at hsum
  rw [← hd.loss_eq hv] at hsum
  rw [hd.axis_eq hv]
  linarith only [hsum,fp,fq]

theorem total_lower (hzero : (∑' p, d p) = 0) (hne : d ≠ 0) : 12 ≤ totalDefect A d := by
  have he := hd.axis_lower hzero hne (v := (2,0)) (by decide) Prod.fst
    (fun p => by simp)
  have hf := hd.axis_lower hzero hne (v := (0,2)) (by decide) Prod.snd
    (fun p => by simp)
  have hg := hd.axis_lower hzero hne (v := (2,-2)) (by decide) Prod.fst
    (fun p => by simp)
  unfold totalDefect
  linarith only [he,hf,hg]

end Stripe.Local.Edit
