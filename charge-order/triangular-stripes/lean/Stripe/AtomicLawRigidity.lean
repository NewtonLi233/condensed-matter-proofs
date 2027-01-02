import Stripe.AtomicLawTransfer

/-!
# Equality for stationary integer fields

The extensive multiple-occupation penalty leaves no mass on sites
with occupation greater than one. Countability permits a single binary
representative of the random field. The earlier binary rigidity theorem
then gives the global pattern, including its fixed particle number.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F G : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {c w : ℝ}

omit [IsProbabilityMeasure μ] in
theorem lawCrystals_congr (he : F =ᵐ[μ] G) (m : ℕ) :
    LawCrystals μ F m ↔ LawCrystals μ G m := by
  constructor <;> intro h
  · filter_upwards [he,h] with ω hω hf
    rw [←hω]
    exact hf
  · filter_upwards [he,h] with ω hω hf
    rw [hω]
    exact hf

omit [IsProbabilityMeasure μ] in
theorem kLawCrystals_congr (he : F =ᵐ[μ] G) (m : ℕ) :
    KLawCrystals μ F m ↔ KLawCrystals μ G m := by
  constructor <;> intro h
  · filter_upwards [he,h] with ω hω hf
    rw [←hω]
    exact hf
  · filter_upwards [he,h] with ω hω hf
    rw [hω]
    exact hf

namespace IntegerStationary
variable (h : IntegerStationary μ F)
include h

theorem of_quarter (hs : Summable V) (hm : equalM V) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hC : LawCrystals μ F m) :
    lawDensity μ F = refDensity m ∧ lawEnergy μ F V = refEnergy V m := by
  have hb : ∀ᵐ ω ∂μ, BinaryField (F ω) := by
    filter_upwards [hC] with ω hw
    obtain ⟨A,_,he⟩ := hw
    rw [he]
    exact (localOcc_binary A).periodicLift
  obtain ⟨G,hg,he,hρ,hE⟩ := h.binary_version hb
  rw [←hρ,←hE]
  exact hg.of_crystals hs hm h1 h3 ((lawCrystals_congr he m).mp hC)

theorem of_third (hs : Summable V) (hC : KLawCrystals μ F m) :
    lawDensity μ F = kDensity m ∧ lawEnergy μ F V = kEnergy V m := by
  have hb : ∀ᵐ ω ∂μ, BinaryField (F ω) := by
    filter_upwards [hC] with ω hw
    obtain ⟨A,_,he⟩ := hw
    rw [he]
    exact kOcc_binary A
  obtain ⟨G,hg,he,hρ,hE⟩ := h.binary_version hb
  rw [←hρ,←hE]
  exact hg.kLaw_of_crystals hs ((kLawCrystals_congr he m).mp hC)

theorem quarter (hV : ClassAdmissible V)
    (ha : AtomicGap V (refDensity m) (refEnergy V m)) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hd : lawDensity μ F = refDensity m) :
    refEnergy V m ≤ lawEnergy μ F V ∧
      (lawEnergy μ F V = refEnergy V m ↔ LawCrystals μ F m) := by
  obtain ⟨hs,hm,hc⟩ := hV
  obtain ⟨c,w,hw,hp⟩ := ha
  have hl := h.quarter_bound hs hw.le hp
  rw [hd,sub_self,abs_zero,zero_add,mul_zero,add_zero] at hl
  have hq := mul_nonneg hw.le (lawDefect_nonneg μ F)
  have hu := mul_nonneg hw.le h.count_nonneg
  refine ⟨by linarith only [hl,hq,hu],?_,fun hC => (h.of_quarter hs hm h1 h3 hC).2⟩
  intro hE
  have hh : w * lawDoublons μ F = 0 := le_antisymm (by linarith only [hl,hq,hE]) hu
  obtain ⟨G,hg,he,hρ,he'⟩ := h.binary_version (h.ae_binary ((mul_eq_zero.mp hh).resolve_left hw.ne'))
  exact (lawCrystals_congr he m).mpr
    ((law_ground_state_iff hg hs hm hc h1 h3 (hρ.trans hd)).mp ((he' V).trans hE))

theorem third (hV : KAdmissible V) (ha : KAtomicGap V m)
    (hd : lawDensity μ F = kDensity m) :
    kEnergy V m ≤ lawEnergy μ F V ∧
      (lawEnergy μ F V = kEnergy V m ↔ KLawCrystals μ F m) := by
  obtain ⟨c,w,hw,hp⟩ := ha
  have hl := h.third_bound hV.1 hw.le hp
  rw [hd,sub_self,abs_zero,zero_add,mul_zero,add_zero] at hl
  have hq := mul_nonneg hw.le (kLawLoss_nonneg μ F m)
  have hu := mul_nonneg hw.le h.count_nonneg
  refine ⟨by linarith only [hl,hq,hu],?_,fun hC => (h.of_third hV.1 hC).2⟩
  intro hE
  have hh : w * lawDoublons μ F = 0 := le_antisymm (by linarith only [hl,hq,hE]) hu
  obtain ⟨G,hg,he,hρ,he'⟩ := h.binary_version (h.ae_binary ((mul_eq_zero.mp hh).resolve_left hw.ne'))
  exact (kLawCrystals_congr he m).mpr
    ((kLaw_ground_state_iff hg hV (hρ.trans hd)).mp ((he' V).trans hE))

end IntegerStationary

def AtomicLawOrders (μ : Measure Ω) (F : Ω → Site → ℝ) (V : Site → ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m ≤ 3 → lawDensity μ F = refDensity m →
    refEnergy V m ≤ lawEnergy μ F V ∧
    (lawEnergy μ F V = refEnergy V m ↔ LawCrystals μ F m)) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 2 → lawDensity μ F = kDensity m →
    kEnergy V m ≤ lawEnergy μ F V ∧
    (lawEnergy μ F V = kEnergy V m ↔ KLawCrystals μ F m))

theorem IntegerStationary.five (h : IntegerStationary μ F) (hV : BothBounds V)
    (ha : AtomicFiveGaps V) : AtomicLawOrders μ F V :=
  ⟨fun m h1 h3 => h.quarter hV.1 (ha.1 m h1 h3) h1 h3,
    fun m h1 h2 => h.third hV.2 (ha.2 m h1 h2)⟩

theorem OccupationLaw.five {R : ℕ} (h : OccupationLaw μ F R) (hV : BothBounds V)
    (ha : AtomicFiveGaps V) : AtomicLawOrders μ F V := h.integer.five hV ha

end Stripe
