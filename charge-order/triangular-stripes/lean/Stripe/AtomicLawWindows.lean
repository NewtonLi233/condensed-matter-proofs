import Stripe.AtomicLawRigidity
import Stripe.Charge

/-!
# Physical grand-potential windows for integer occupations

Subtract V(0) times the number of particles before dividing by two.
The diagonal retained by the physical potential is V(0) n(n−1)/2.
Every window is independent of the occupancy cap and the probability law.
-/
noncomputable section
namespace Stripe
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {c w u : ℝ}

def lawPhysicalGrand (μ : Measure Ω) (F : Ω → Site → ℝ) (V : Site → ℝ) (u : ℝ) :=
  physicalSite V (lawDensity μ F) (lawEnergy μ F V) - u * lawDensity μ F

omit [IsProbabilityMeasure μ] in
theorem law_window_transfer {ν e : ℝ} {P : Prop}
    (h : e + c*(lawDensity μ F-ν) + w*|lawDensity μ F-ν| ≤ lawEnergy μ F V)
    (he : (lawDensity μ F = ν ∧ lawEnergy μ F V = e) ↔ P)
    (hu : |u-physicalCenter V c| < w/2) :
    physicalSite V ν e - u*ν ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V ν e - u*ν ↔ P) := by
  have hm := mul_le_mul_of_nonneg_right hu.le (abs_nonneg (lawDensity μ F - ν))
  have ha := le_abs_self ((u-physicalCenter V c)*(lawDensity μ F-ν))
  rw [abs_mul] at ha
  unfold lawPhysicalGrand physicalSite
  unfold physicalCenter at hm ha hu
  refine ⟨by linarith only [ha,hm,h],?_,?_⟩
  · intro heq
    have hd : lawDensity μ F = ν := by
      by_contra hn
      have hl := mul_lt_mul_of_pos_right hu (abs_pos.mpr (sub_ne_zero.mpr hn))
      linarith only [ha,hl,heq,h]
    rw [hd] at heq
    exact he.mp ⟨hd,by linarith only [heq]⟩
  · intro hp
    obtain ⟨hd,hE⟩ := he.mpr hp
    rw [hd,hE]

namespace IntegerStationary
variable (h : IntegerStationary μ F)
include h

theorem quarter_window (hV : ClassAdmissible V) (hw : 0 < w)
    (hp : AtomicPlateau V (refDensity m) (refEnergy V m) c w) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hu : |u-physicalCenter V c| < w/2) :
    physicalSite V (refDensity m) (refEnergy V m) - u*refDensity m ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V (refDensity m) (refEnergy V m) -
        u*refDensity m ↔ LawCrystals μ F m) := by
  refine law_window_transfer ?_ ⟨?_,h.of_quarter hV.1 hV.2.1 h1 h3⟩ hu
  · linarith only [h.quarter_bound hV.1 hw.le hp,mul_nonneg hw.le (lawDefect_nonneg μ F),
      mul_nonneg hw.le h.count_nonneg]
  · rintro ⟨hd,he⟩
    exact (h.quarter hV ⟨c,w,hw,hp⟩ h1 h3 hd).2.mp he

theorem third_window (hV : KAdmissible V) (hw : 0 < w) (hp : KAtomicPlateau V m c w)
    (hu : |u-physicalCenter V c| < w/2) :
    physicalSite V (kDensity m) (kEnergy V m) - u*kDensity m ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V (kDensity m) (kEnergy V m) -
        u*kDensity m ↔ KLawCrystals μ F m) := by
  refine law_window_transfer ?_ ⟨?_,h.of_third hV.1⟩ hu
  · linarith only [h.third_bound hV.1 hw.le hp,mul_nonneg hw.le (kLawLoss_nonneg μ F m),
      mul_nonneg hw.le h.count_nonneg]
  · rintro ⟨hd,he⟩
    exact (h.third hV ⟨c,w,hw,hp⟩ hd).2.mp he

end IntegerStationary

def AtomicLawWindows (V : Site → ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∃ center w : ℝ, 0 < w ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {F : Ω → Site → ℝ}, IntegerStationary μ F → ∀ u : ℝ, |u-center| < w/2 →
        physicalSite V (refDensity m) (refEnergy V m) - u*refDensity m ≤ lawPhysicalGrand μ F V u ∧
        (lawPhysicalGrand μ F V u = physicalSite V (refDensity m) (refEnergy V m) -
          u*refDensity m ↔ LawCrystals μ F m)) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∃ center w : ℝ, 0 < w ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {F : Ω → Site → ℝ}, IntegerStationary μ F → ∀ u : ℝ, |u-center| < w/2 →
        physicalSite V (kDensity m) (kEnergy V m) - u*kDensity m ≤ lawPhysicalGrand μ F V u ∧
        (lawPhysicalGrand μ F V u = physicalSite V (kDensity m) (kEnergy V m) -
          u*kDensity m ↔ KLawCrystals μ F m))

theorem AtomicFiveGaps.windows (ha : AtomicFiveGaps V) (hV : BothBounds V) : AtomicLawWindows V := by
  constructor
  · intro m h1 h3
    obtain ⟨c,w,hw,hp⟩ := ha.1 m h1 h3
    refine ⟨physicalCenter V c,w,hw,?_⟩
    intro Ω _ μ _ F h _ hu
    exact h.quarter_window hV.1 hw hp h1 h3 hu
  · intro m h1 h2
    obtain ⟨c,w,hw,hp⟩ := ha.2 m h1 h2
    refine ⟨physicalCenter V c,w,hw,?_⟩
    intro Ω _ μ _ F h _ hu
    exact h.third_window hV.2 hw hp hu

end Stripe
