import Stripe.KLaw
import Stripe.KNeutralBound
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Truncated neutral heat energies for stationary laws

The diagonal contrast term is subtracted before Mellin integration. Every
energy integral is taken over a compact interval strictly inside (0,∞).
No integrability at zero is assumed of the competitor. A common integrable
minorant gives either a finite energy or divergence to positive infinity.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory Filter Topology Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {s : ℝ}

/-- Below 1 the window is extended constantly to keep the family monotone. -/
def heatWindow (R : ℝ) : Set ℝ := Icc (max 1 R)⁻¹ (max 1 R)

theorem heatWindow_eq {R : ℝ} (hR : 1 ≤ R) :
    heatWindow R = Icc (1/R) R := by rw [heatWindow,max_eq_right hR,one_div]

theorem heatWindow_pos (R : ℝ) : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem heatWindow_subset (R : ℝ) : heatWindow R ⊆ Ioi 0 :=
  fun _ ht => lt_of_lt_of_le (inv_pos.mpr (heatWindow_pos _)) ht.1

theorem heatWindow_mono : Monotone heatWindow := by
  intro P Q h
  have hm := max_le_max (le_refl (1:ℝ)) h
  exact Icc_subset_Icc ((inv_le_inv₀ (heatWindow_pos Q) (heatWindow_pos P)).mpr hm) hm

theorem heatWindow_union : (⋃ R, heatWindow R) = Ioi 0 := by
  refine Set.Subset.antisymm (iUnion_subset heatWindow_subset) ?_
  intro t ht
  have hp : 0 < t := ht
  refine mem_iUnion.mpr ⟨max t (1/t),?_⟩
  exact ⟨(inv_le_comm₀ (heatWindow_pos _) hp).mpr
    (by rw [← one_div];exact (le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _)⟩

def heatCut (g : ℝ → ℝ) (R : ℝ) : ℝ := ∫ t in heatWindow R, g t

theorem heatCut_limit {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (heatCut g) atTop (𝓝 (∫ t in Ioi 0, g t)) := by
  have h := tendsto_setIntegral_of_monotone (s := heatWindow) (f := g)
    (μ := MeasureTheory.volume) (fun _ => measurableSet_Icc) heatWindow_mono
    (by rw [heatWindow_union];exact hg)
  rw [heatWindow_union] at h
  exact h

theorem heatCut_decomposition {f g : ℝ → ℝ}
    (hf : ∀ R, IntegrableOn f (heatWindow R)) (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ t, 0 < t → g t ≤ f t) :
    Monotone (fun R => heatCut f R - heatCut g R) := by
  intro R T h
  have e (r : ℝ) : heatCut f r - heatCut g r = ∫ t in heatWindow r, f t - g t :=
    (integral_sub (hf r) (hg.mono_set (heatWindow_subset r))).symm
  change heatCut f R - heatCut g R ≤ heatCut f T - heatCut g T
  rw [e,e]
  exact setIntegral_mono_set ((hf T).sub (hg.mono_set (heatWindow_subset T)))
    (ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht => sub_nonneg.mpr (hb _ (heatWindow_subset T ht))))
    (Eventually.of_forall fun _ h' => heatWindow_mono h h')

/-- Quantitative lower bounds that also make sense without a finite limit. -/
structure HeatLower (E : ℝ → ℝ) (c : ℝ) : Prop where
  eventually : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, c-ε ≤ E R
  finite : ∀ e : ℝ, Tendsto E atTop (𝓝 e) → c ≤ e
  alternative : Tendsto E atTop atTop ∨ ∃ e : ℝ, c ≤ e ∧ Tendsto E atTop (𝓝 e)

theorem heatCut_lower {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ R, IntegrableOn f (heatWindow R)) (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ t, 0 < t → g t ≤ f t) (hc : (∫ t in Ioi 0, g t) = c) :
    HeatLower (heatCut f) c := by
  have hgl := heatCut_limit hg
  rw [hc] at hgl
  have he (R : ℝ) : heatCut g R ≤ heatCut f R :=
    setIntegral_mono_on (hg.mono_set (heatWindow_subset _)) (hf R) measurableSet_Icc
      (fun _ ht => hb _ (heatWindow_subset _ ht))
  have hfin (e : ℝ) (h : Tendsto (heatCut f) atTop (𝓝 e)) : c ≤ e :=
    le_of_tendsto_of_tendsto hgl h (Eventually.of_forall he)
  refine ⟨?_,hfin,?_⟩
  · intro ε hε
    exact (hgl.eventually_const_lt (sub_lt_self c hε)).mono
      fun R h => h.le.trans (he R)
  · rcases tendsto_of_monotone (heatCut_decomposition hf hg hb) with hd|⟨l,hl⟩
    · left
      simpa only [sub_add_cancel] using hd.atTop_add hgl
    · have tl : Tendsto (heatCut f) atTop (𝓝 (l+c)) := by
        simpa only [sub_add_cancel] using hl.add hgl
      exact Or.inr ⟨_,hfin _ tl,tl⟩

def neutralLawIntegrand (μ : Measure Ω) (F : Ω → Site → ℝ) (s t : ℝ) : ℝ :=
  powerWeight s t * ((lawEnergy μ F (gauss t) -
    (lawDensity μ F)^2 * theta t 0 0 - lawDensity μ F * (1-lawDensity μ F)) / 2)

def neutralLawCut (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) : ℝ → ℝ :=
  heatCut (neutralLawIntegrand μ F s)

theorem neutralLawCut_eq (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    neutralLawCut μ F s R = ∫ t in Icc (1/R) R, neutralLawIntegrand μ F s t := by
  rw [neutralLawCut,heatCut,heatWindow_eq hR]

theorem neutralLaw_measurable (μ : Measure Ω) (F : Ω → Site → ℝ) (s : ℝ) :
    Measurable (neutralLawIntegrand μ F s) := by
  have he : Measurable (fun t => lawEnergy μ F (gauss t)) := by
    unfold lawEnergy
    refine Direct.real_tsum_measurable (f := fun v t => gauss t v * lawPair μ F v) ?_
    exact fun _ => ((measurable_id.neg.mul measurable_const).exp).mul_const _
  exact (Neutral.weight_meas s).mul
    (((he.sub ((Widths.theta_measurable 0 0).const_mul _)).sub_const _).div_const _)

theorem heat_zero_mode (t : ℝ) : theta t 0 0 = ∑' v, gauss t v := by
  simp [theta,symbol,phase]

theorem heat_antitone {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    theta q 0 0 ≤ theta p 0 0 := by
  rw [heat_zero_mode,heat_zero_mode]
  refine Summable.tsum_le_tsum ?_ (gauss_summable (hp.trans_le hpq)) (gauss_summable hp)
  intro v
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hpq) (lattice_Q_nonneg v))

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem heat_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ lawEnergy μ F (gauss t) ∧ lawEnergy μ F (gauss t) ≤ theta t 0 0 := by
  constructor
  · exact tsum_nonneg (fun v => mul_nonneg (Real.exp_pos _).le (h.pair_bounds v).1)
  · rw [heat_zero_mode]
    exact Summable.tsum_le_tsum
      (fun v => mul_le_of_le_one_right (Real.exp_pos _).le (h.pair_bounds v).2)
      (h.pair_summable (gauss_summable ht)) (gauss_summable ht)

theorem heat_window_integrable (hs : 0 < s) (R : ℝ) :
    IntegrableOn (neutralLawIntegrand μ F s) (heatWindow R) := by
  let c := theta (max 1 R)⁻¹ 0 0
  let ν := lawDensity μ F
  let d := c + ν^2*c + |ν*(1-ν)|
  have hp : ContinuousOn (powerWeight s) (heatWindow R) := by
    unfold powerWeight
    exact (continuousOn_id.rpow_const (fun t ht =>
      Or.inl (ne_of_gt (show 0 < t from heatWindow_subset R ht)))).div_const _
  have hi : IntegrableOn (fun t => powerWeight s t*d) (heatWindow R) :=
    (hp.mul (continuousOn_const (c := d))).integrableOn_Icc
  refine (show Integrable _ (MeasureTheory.volume.restrict (heatWindow R)) from hi).mono'
    (neutralLaw_measurable μ F s).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro t ht
  have hpos : 0 < t := heatWindow_subset R ht
  have hw := powerWeight_pos hs hpos
  have hb : theta t 0 0 ≤ c := heat_antitone (inv_pos.mpr (heatWindow_pos _)) ht.1
  have hb' := h.heat_bounds hpos
  have hc := (hb'.1.trans hb'.2).trans hb
  have hc' := mul_nonneg (sq_nonneg ν) hc
  change ‖powerWeight s t * ((lawEnergy μ F (gauss t) - ν^2 * theta t 0 0 -
      ν*(1-ν))/2)‖ ≤ powerWeight s t*d
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hw]
  apply mul_le_mul_of_nonneg_left _ hw.le
  rw [abs_le]
  unfold d
  have hs1 := mul_le_mul_of_nonneg_left hb (sq_nonneg ν)
  have hs2 := mul_nonneg (sq_nonneg ν) (hb'.1.trans hb'.2)
  have hu := le_abs_self (ν*(1-ν))
  have hl := neg_le_abs (ν*(1-ν))
  constructor <;> linarith only [hc,hc',hs1,hs2,hb'.1,hb'.2,hb,hu,hl]

end StationaryBinary
end Stripe
