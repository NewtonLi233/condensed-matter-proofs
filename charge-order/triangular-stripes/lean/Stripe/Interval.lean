import Stripe.HubbardTwoFlavor
import Stripe.TripleWindowPhysical
import Stripe.AtomicLawWindows

/-!
# A common chemical-potential interval for periodic cells and stationary fields

Retaining a strict margin in the discarded part of the positive measure
allows both closed endpoints. Stationary competitors have nonnegative
integer occupations and finite second moments. The center chosen for a
given filling is independent of the competitor law and the cell size.
-/
noncomputable section
namespace Stripe.Interval
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {ν e c w : ℝ} {m : ℕ}

theorem law_cusp (h : IntegerStationary μ F) (hs : Summable V)
    (hw : 0 ≤ w)
    (hc : ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
      Stripe.volume L * (e + c*(density f-ν) + w*|density f-ν|) ≤ energy V f) :
    e + c*(lawDensity μ F-ν) + w*|lawDensity μ F-ν| ≤ lawEnergy μ F V := by
  have ha (a : ℝ) (ha : ∀ x, a*x ≤ |x|) :
      e + (c+w*a)*(lawDensity μ F-ν) ≤ lawEnergy μ F V := by
    have ht := h.transfer hs ν e (c+w*a) 0 (h.defect_mean.scale 0) (by
      intro n ω f hf
      subst f
      have h1 := hc (h.restriction (n+4) ω)
      have h2 := mul_le_mul_of_nonneg_left (ha (density (restrictBox (n+4) (F ω)) - ν))
        (mul_nonneg hw (volume_pos (n+4+1)).le)
      simp only [zero_mul,Finset.sum_const_zero,add_zero,boxVolume]
      linarith only [h1,h2])
    simpa only [zero_mul,integral_zero,add_zero] using ht
  rcases le_total 0 (lawDensity μ F-ν) with h0|h0
  · rw [abs_of_nonneg h0]
    linarith only [ha 1 (fun x => by rw [one_mul]; exact le_abs_self x)]
  · rw [abs_of_nonpos h0]
    linarith only [ha (-1) (fun x => by rw [neg_one_mul]; exact neg_le_abs x)]

def QuarterInterval (V : Site → ℝ) (m : ℕ) (w : ℝ) : Prop :=
  ∃ center : ℝ, ∀ u : ℝ, |u-center| ≤ w/2 →
    (∀ (L : ℕ) [NeZero L] (hL : 2 ∣ L) (f : Cell L → ℝ),
      OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ candidates hL m) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {F : Ω → Site → ℝ}, IntegerStationary μ F →
      physicalSite V (refDensity m) (refEnergy V m) - u*refDensity m ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V (refDensity m) (refEnergy V m) -
        u*refDensity m ↔ LawCrystals μ F m))

def ThirdInterval (V : Site → ℝ) (m : ℕ) (w : ℝ) : Prop :=
  ∃ center : ℝ, ∀ u : ℝ, |u-center| ≤ w/2 →
    (∀ (L : ℕ) [NeZero L] (hL : 3 ∣ L) (f : Cell L → ℝ),
      OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ kCandidates hL m) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {F : Ω → Site → ℝ}, IntegerStationary μ F →
      physicalSite V (kDensity m) (kEnergy V m) - u*kDensity m ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V (kDensity m) (kEnergy V m) -
        u*kDensity m ↔ KLawCrystals μ F m))

theorem quarter_interval (hw : FourWindow V m w) (hp : 0 ≤ w)
    (hv : ClassAdmissible V) (h1 : 1 ≤ m) (h3 : m ≤ 3) : QuarterInterval V m w := by
  obtain ⟨ρ,hρ,c,hc⟩ := hw.larger
  have hg := hw.atomic hp
  refine ⟨physicalCenter V c,?_⟩
  intro u hu
  have ht : |u - physicalCenter V c| < ρ / 2 := by linarith only [hu,hρ]
  constructor
  · intro L _ hL f
    have hl (q : Cell L → ℝ) (hq : IsOccupation q) :
        Stripe.volume L * (refEnergy V m + c * (density q - refDensity m) +
          0 * (density q - refDensity m)^2 + ρ * |density q - refDensity m|) ≤ energy V q := by
      simpa only [zero_mul,add_zero] using hc hq
    have h4 : m ≤ 4 := by omega
    rw [occupation_grand_classify hl le_rfl ht (occupation_four_exists hL hv.1 hv.2.1 h4)]
    obtain ⟨a,b,hb,hb'⟩ := hg
    exact hb'.minimizes_iff hb hL hv.1 hv.2.1 h4 f
  · intro Ω _ μ _ F h
    refine law_window_transfer (law_cusp h hv.1 (hp.trans hρ.le) hc)
      ⟨?_,h.of_quarter hv.1 hv.2.1 h1 h3⟩ ht
    rintro ⟨hd,he⟩
    exact (h.quarter hv hg h1 h3 hd).2.mp he

theorem third_interval (hw : ThreeWindow V m w) (hp : 0 ≤ w)
    (hv : KAdmissible V) (h3 : m ≤ 3) : ThirdInterval V m w := by
  obtain ⟨ρ,hρ,c,hc⟩ := hw.larger
  have hg := hw.atomic hp
  refine ⟨physicalCenter V c,?_⟩
  intro u hu
  have ht : |u - physicalCenter V c| < ρ / 2 := by linarith only [hu,hρ]
  constructor
  · intro L _ hL f
    have hl (q : Cell L → ℝ) (hq : IsOccupation q) :
        Stripe.volume L * (kEnergy V m + c * (density q - kDensity m) +
          0 * (density q - kDensity m)^2 + ρ * |density q - kDensity m|) ≤ energy V q := by
      simpa only [zero_mul,add_zero] using hc hq
    rw [occupation_grand_classify hl le_rfl ht (hubbard_three_attains hL hv.1 h3)]
    obtain ⟨a,b,hb,hb'⟩ := hg
    exact hb'.minimizes_iff hb hL hv.1 h3 f
  · intro Ω _ μ _ F h
    refine law_window_transfer (law_cusp h hv.1 (hp.trans hρ.le) hc)
      ⟨?_,h.of_third hv.1⟩ ht
    rintro ⟨hd,he⟩
    exact (h.third hv hg hd).2.mp he

end Stripe.Interval
