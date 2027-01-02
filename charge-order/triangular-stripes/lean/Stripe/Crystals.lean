import Stripe.Interval
import Stripe.AtomicLaw
import Stripe.TripleCanonical
import Stripe.SmearDecaySupport
import Stripe.SmearChangeMeasure

/-!
# Main theorem in physical energy conventions

The reference energy is ordered and includes self interactions. Both
QuarterInterval / ThirdInterval and CanonicalWindow use unordered pairs
after self subtraction. A single positive bound per filling works
simultaneously for periodic systems of all compatible sizes, with any
cap, and for stationary laws on unrestricted integer occupations.
-/
noncomputable section
namespace Stripe
open Real MeasureTheory
variable {V : Site → ℝ} {m : ℕ}

theorem retained_four (h : AtomicGap V (refDensity m) (refEnergy V m)) :
    ∃ w : ℝ, 0 < w ∧ FourWindow V m w := by
  obtain ⟨c,w,hw,hs⟩ := h
  refine ⟨w/2,by positivity,c,w/2,by positivity,?_⟩
  intro L _ f hf
  have he := hs hf
  linarith only [he,mul_nonneg hw.le hf.doublons_nonneg,mul_nonneg hw.le (defects_nonneg f)]

theorem retained_three (h : KAtomicGap V m) :
    ∃ w : ℝ, 0 < w ∧ ThreeWindow V m w := by
  obtain ⟨c,w,hw,hs⟩ := h
  refine ⟨w/2,by positivity,c,w/2,by positivity,?_⟩
  intro L _ f hf
  have he := hs hf
  linarith only [he,mul_nonneg hw.le hf.doublons_nonneg,mul_nonneg hw.le (kLoss_nonneg f m)]

def CertifiedCrystals (V : Site → ℝ) : Prop :=
  FiveOrders V ∧ HubbardFive V ∧ AtomicLawFive V ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∃ w : ℝ, 0 < w ∧ Interval.QuarterInterval V m w ∧
    CanonicalWindow V (refDensity m) w (symbol V π 0) 2) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∃ w : ℝ, 0 < w ∧ Interval.ThirdInterval V m w ∧
    CanonicalWindow V (kDensity m) w (symbol V Kx Ky) 3)

theorem certify (h : BothBounds V) (hf : HubbardFive V) (hg : AtomicFiveGaps V) :
    CertifiedCrystals V := by
  refine ⟨h.five,hf,hg.laws h,?_,?_⟩
  · intro m h1 h3
    obtain ⟨w,hw,hp⟩ := retained_four (hg.1 m h1 h3)
    exact ⟨w,hw,Interval.quarter_interval hp hw.le h.1 h1 h3,hp.canonical h.1.1 h.1.2.1 h1 h3⟩
  · intro m h1 h2
    obtain ⟨w,hw,hp⟩ := retained_three (hg.2 m h1 h2)
    exact ⟨w,hw,Interval.third_interval hp hw.le h.2 (by omega),hp.canonical h.1.1 h1 h2⟩

theorem universal_crystals (μ : Measure ℝ) (hpos : ∀ᵐ t ∂μ, 0 < t)
    (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) μ ∧ V w = ∫ t, gauss t w ∂μ) :
    CertifiedCrystals V :=
  certify (measure_both μ hpos hs hne (fun w _ => hv w))
    (measure_integer_five μ hpos hs hne hv) (measure_integer_gaps μ hpos hs hne hv)

theorem projected_crystals {d ξ h : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hh : 0 < h) : CertifiedCrystals (smearedGate d ξ h) :=
  certify (smearedGate_both hd h0 h1 hh) (projected_integer_five hd h0 h1 hh)
    (projected_integer_gaps hd h0 h1 hh)

end Stripe
