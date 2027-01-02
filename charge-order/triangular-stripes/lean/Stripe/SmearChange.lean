import Stripe.SmearChangeRep

/-!
# Separating a fixed interval of projected Gaussian widths

For 0 < h < 1/4 the interval (11/10,4] lies strictly below the cutoff.
The part on this interval and its positive complement are absolutely
summable on the full lattice. Both representations include the origin.
-/
noncomputable section
namespace Stripe.SmearChange
open Real MeasureTheory Set Filter

def restDom (h : ℝ) : Set ℝ := Ioo 0 (1/h) \ Ioc (11/10) 4

def slice (d ξ h : ℝ) (w : Site) : ℝ :=
  ∫ s in Ioc (11/10:ℝ) 4, weight d ξ h s * gauss s w

def rest (d ξ h : ℝ) (w : Site) : ℝ :=
  ∫ s in restDom h, weight d ξ h s * gauss s w

variable {d ξ h : ℝ} {D : Set ℝ}

theorem slice_subset (hh : 0 < h) (hu : h < 1/4) :
    Ioc (11/10:ℝ) 4 ⊆ Ioo 0 (1/h) := by
  intro s hs
  exact ⟨lt_trans (by norm_num) hs.1,hs.2.trans_lt ((lt_div_iff₀ hh).mpr (by linarith))⟩

theorem rest_subset (h : ℝ) : restDom h ⊆ Ioo 0 (1/h) := fun _ hs => hs.1

theorem rest_measurable (h : ℝ) : MeasurableSet (restDom h) :=
  measurableSet_Ioo.diff measurableSet_Ioc

theorem slice_volume : 0 < MeasureTheory.volume (Ioc (11/10:ℝ) 4) := by
  rw [Real.volume_Ioc,ENNReal.ofReal_pos]
  norm_num

theorem rest_volume (hh : 0 < h) (hu : h < 1/4) :
    0 < MeasureTheory.volume (restDom h) := by
  have he : Ioo (0:ℝ) 1 ⊆ restDom h := by
    intro s hs
    refine ⟨⟨hs.1,hs.2.trans ((lt_div_iff₀ hh).mpr (by linarith))⟩,?_⟩
    intro hs'
    linarith only [hs.2,hs'.1]
  refine lt_of_lt_of_le ?_ (measure_mono he)
  rw [Real.volume_Ioo,ENNReal.ofReal_pos]
  norm_num

theorem part_integrable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hD : D ⊆ Ioo 0 (1/h)) (w : Site) :
    IntegrableOn (fun s => weight d ξ h s * gauss s w) D :=
  (rep hd h0 h1 hh w).1.mono_set hD

theorem part_bound (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hD : D ⊆ Ioo 0 (1/h)) (w : Site) :
    (∫ s in D, weight d ξ h s * gauss s w) ≤ smearedGate d ξ h w := by
  rw [(rep hd h0 h1 hh w).2]
  exact setIntegral_mono_set (rep hd h0 h1 hh w).1
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs =>
      (mul_pos (weight_pos hd h0 h1 hh hs) (exp_pos _)).le)
    (Eventually.of_forall fun _ hs => hD hs)

theorem part_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hD : D ⊆ Ioo 0 (1/h)) (hm : MeasurableSet D) (hv : 0 < MeasureTheory.volume D)
    (w : Site) : 0 < ∫ s in D, weight d ξ h s * gauss s w := by
  have hp (s : ℝ) (hs : s ∈ D) : 0 < weight d ξ h s * gauss s w :=
    mul_pos (weight_pos hd h0 h1 hh (hD hs)) (exp_pos _)
  have he : Function.support (fun s => weight d ξ h s * gauss s w) ∩ D = D :=
    inter_eq_right.mpr fun s hs => (hp s hs).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (part_integrable hd h0 h1 hh hD w),he]
  · exact hv
  · exact ae_restrict_of_forall_mem hm fun s hs => (hp s hs).le

theorem part_widths (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hD : D ⊆ Ioo 0 (1/h)) (hm : MeasurableSet D) (hv : 0 < MeasureTheory.volume D) :
    Widths (fun w => ∫ s in D, weight d ξ h s * gauss s w)
      (MeasureTheory.volume.restrict D) (weight d ξ h) := by
  have hp := part_pos hd h0 h1 hh hD hm hv
  refine ⟨?_,hp _,?_,fun w _ => ⟨part_integrable hd h0 h1 hh hD w,rfl⟩⟩
  · exact Summable.of_nonneg_of_le (fun w => (hp w).le) (part_bound hd h0 h1 hh hD)
      (smearedGate_summable hd h0 h1 hh)
  · exact ae_restrict_of_forall_mem hm fun _ hs =>
      ⟨(hD hs).1,(weight_pos hd h0 h1 hh (hD hs)).le⟩

theorem slice_widths (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) :
    Widths (slice d ξ h) (MeasureTheory.volume.restrict (Ioc (11/10) 4)) (weight d ξ h) :=
  part_widths hd h0 h1 hh (slice_subset hh hu) measurableSet_Ioc slice_volume

theorem slice_onsite (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) :
    IntegrableOn (weight d ξ h) (Ioc (11/10) 4) ∧
      slice d ξ h 0 = ∫ s in Ioc (11/10:ℝ) 4, weight d ξ h s := by
  exact ⟨(onsite hd h0 h1 hh).1.mono_set (slice_subset hh hu),by simp [slice,gauss,Q]⟩

theorem rest_widths (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) :
    Widths (rest d ξ h) (MeasureTheory.volume.restrict (restDom h)) (weight d ξ h) :=
  part_widths hd h0 h1 hh (rest_subset h) (rest_measurable h) (rest_volume hh hu)

theorem rest_onsite (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (_hu : h < 1/4) :
    IntegrableOn (weight d ξ h) (restDom h) ∧
      rest d ξ h 0 = ∫ s in restDom h, weight d ξ h s := by
  exact ⟨(onsite hd h0 h1 hh).1.mono_set (rest_subset h),by simp [rest,gauss,Q]⟩

theorem slice_summable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) : Summable (slice d ξ h) :=
  (slice_widths hd h0 h1 hh hu).sum

theorem rest_summable (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) : Summable (rest d ξ h) :=
  (rest_widths hd h0 h1 hh hu).sum

theorem slice_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) (w : Site) : 0 < slice d ξ h w :=
  part_pos hd h0 h1 hh (slice_subset hh hu) measurableSet_Ioc slice_volume w

theorem rest_pos (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hu : h < 1/4) (w : Site) : 0 < rest d ξ h w :=
  part_pos hd h0 h1 hh (rest_subset h) (rest_measurable h) (rest_volume hh hu) w

theorem slice_weight_lower (hd : 0 < d) (ξ : ℝ) (hh : 0 < h) (hu : h < 1/4)
    {s : ℝ} (hs : s ∈ Ioc (11/10) 4) : offsetWeight d ξ s ≤ weight d ξ h s :=
  weight_lower hd ξ hh (slice_subset hh hu hs)

theorem decomp (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h) (hu : h < 1/4) :
    smearedGate d ξ h = slice d ξ h + rest d ξ h := by
  funext w
  have he := setIntegral_union (show Disjoint (Ioc (11/10:ℝ) 4) (restDom h) from
    Set.disjoint_sdiff_right) (rest_measurable h)
    (part_integrable hd h0 h1 hh (slice_subset hh hu) w)
    (part_integrable hd h0 h1 hh (rest_subset h) w)
  have hu' : Ioc (11/10:ℝ) 4 ∪ restDom h = Ioo 0 (1/h) := union_diff_cancel (slice_subset hh hu)
  rw [hu'] at he
  exact (rep hd h0 h1 hh w).2.trans he

end Stripe.SmearChange
