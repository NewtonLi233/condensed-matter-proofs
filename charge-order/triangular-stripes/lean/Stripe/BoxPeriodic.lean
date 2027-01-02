import Stripe.BoxLimit

/-!
# Periodic configurations in arbitrary open boxes

All side lengths are included, even those incompatible with the period.
The proof averages over translates and controls the unmatched boundary.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {η V : Site → ℝ}

def periodicLift (f : Cell L → ℝ) (x : Site) : ℝ := f (red L x)

omit [NeZero L] in
theorem IsBinary.periodicLift (hf : IsBinary f) : BinaryField (Stripe.periodicLift f) :=
  fun x => hf (red L x)

theorem boxMean_shift_error (h : BinaryField η) (n : ℕ) (v : Site) :
    |boxMean n (fun x => η (x+v)) - boxMean n η| ≤ boundaryFrac n v := by
  let g := fun x => restrictBox n η (red (n+1) x + red (n+1) v)
  have he : boxMean n g = boxMean n η := by
    have hs := sum_shift (restrictBox n η) (red (n+1) v)
    rw [sum_on_box n (fun p => restrictBox n η (p+red (n+1) v)),sum_restrictBox] at hs
    unfold boxMean g
    rw [hs]
  rw [← he]
  apply boxMean_boundary n v
  · intro x _ hx
    simp only [g,restrictBox,Function.comp_apply,← red_add_box,boxPoint_red n hx]
  · intro x _
    have hg : g x = 0 ∨ g x = 1 := h _
    rcases h (x+v) with h1|h1 <;> rcases hg with h2|h2 <;> rw [h1,h2] <;> norm_num

theorem boxMean_shift_limit (h : BinaryField η) (v : Site) :
    Tendsto (fun n => boxMean n (fun x => η (x+v)) - boxMean n η) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ (boundaryFrac_limit v)
  intro n
  rw [Real.norm_eq_abs]
  exact boxMean_shift_error h n v

theorem boxAverage_all_shifts (f : Cell L → ℝ) (n : ℕ) :
    (∑ q : Cell L, boxMean n (fun x => f (red L x + q))) = ∑ q : Cell L, f q := by
  have h (x : Site) : (∑ q : Cell L, f (red L x + q)) = ∑ q, f q :=
    Fintype.sum_equiv (Equiv.addLeft (red L x)) _ _ (fun _ => rfl)
  unfold boxMean
  rw [← Finset.sum_div,Finset.sum_comm,Finset.sum_congr rfl (fun x _ => h x),
    Finset.sum_const,nsmul_eq_mul,← boxVolume_eq,mul_div_cancel_left₀ _ (boxVolume_pos _).ne']

theorem periodic_openDensity (hf : IsBinary f) :
    Tendsto (fun n => openDensity n (periodicLift f)) atTop (𝓝 (density f)) := by
  let d := fun (q : Cell L) (n : ℕ) =>
    boxMean n (fun x => f (red L x+q)) - boxMean n (periodicLift f)
  have hd (q : Cell L) : Tendsto (d q) atTop (𝓝 0) := by
    let v : Site := (q.1.val,q.2.val)
    have hv : red L v = q := by simp [red,v,ZMod.natCast_zmod_val]
    simpa only [d,periodicLift,red_add_box,hv] using boxMean_shift_limit hf.periodicLift v
  have ht := tendsto_finset_sum (f := d) (a := fun _ => (0:ℝ)) univ (fun q _ => hd q)
  have h := (tendsto_const_nhds (x := density f)).sub (ht.div_const (volume L))
  rw [Finset.sum_const_zero,zero_div,sub_zero] at h
  apply h.congr
  intro n
  simp only [d,Finset.sum_sub_distrib,boxAverage_all_shifts,Finset.sum_const,card_univ,
    nsmul_eq_mul,openDensity,density,volume]
  have hn : (Fintype.card (Cell L):ℝ) ≠ 0 := (volume_pos L).ne'
  rw [sub_div,mul_div_cancel_left₀ _ hn,sub_sub_cancel]

theorem openCorr_boundary (h : BinaryField η) (n : ℕ) (v : Site) :
    |openCorr n η v / boxVolume n - boxMean n (fun x => η x * η (x+v))| ≤
      boundaryFrac n v := by
  apply boxMean_boundary n v (fun x => if x+v ∈ boxSites n then η x * η (x+v) else 0)
  · intro x _ hx
    rw [if_pos hx]
  · intro x _
    split
    · rw [sub_self,abs_zero]
      norm_num
    · rw [zero_sub,abs_neg,abs_of_nonneg (h.product _ _).1]
      exact (h.product _ _).2

theorem periodic_openCorr (hf : IsBinary f) (v : Site) :
    Tendsto (fun n => openCorr n (periodicLift f) v / boxVolume n)
      atTop (𝓝 (corr f (red L v) / volume L)) := by
  let g := fun p => f p * f (p + red L v)
  have hg : IsBinary g := by
    intro p
    rcases hf p with h1|h1 <;> rcases hf (p+red L v) with h2|h2 <;> simp [g,h1,h2]
  have hlim : Tendsto (fun n => openCorr n (periodicLift f) v / boxVolume n -
      openDensity n (periodicLift g)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (boundaryFrac_limit v)
    intro n
    rw [Real.norm_eq_abs]
    simpa only [g,openDensity,periodicLift,red_add_box] using
      openCorr_boundary hf.periodicLift n v
  simpa only [sub_add_cancel,zero_add] using hlim.add (periodic_openDensity hg)

theorem periodic_openEnergy (hs : Summable V) (hf : IsBinary f) :
    Tendsto (fun n => openEnergy n V (periodicLift f)) atTop (𝓝 (energy V f / volume L)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n v => V v * (openCorr n (periodicLift f) v / boxVolume n))
    (g := fun v => V v * (corr f (red L v)/volume L)) hs.abs
    (fun v => (periodic_openCorr hf v).const_mul _) (by
      apply Eventually.of_forall
      intro n v
      rw [Real.norm_eq_abs]
      exact abs_weighted_le (hf.periodicLift.openCorr_bounds n) V v)
  simp only [openEnergy_tsum,energy,← mul_div_assoc,tsum_div_const] at h ⊢
  exact h

end Stripe
