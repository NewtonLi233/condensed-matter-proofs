import Stripe.KGas
import Stripe.KNeutralGap

/-!
# Canonical and grand-canonical three-sublattice states of neutral inverse powers

Each occupation is accompanied by the uniform compensating background
of its own density. With this convention, the explicit open interval
of chemical potentials selects the same three states at every compatible
period. Uniform finite-size gap bounds pass to any growing-cell sequence.
-/
noncomputable section
namespace Stripe
open Finset Filter
open scoped Classical

variable {L : ℕ} [NeZero L] {s : ℝ} {f : Cell L → ℝ} {m : ℕ}

def KNeutralClassified (s ν : ℝ) (hL : 3 ∣ L) (F : Finset KMotif) (n : ℕ) : Prop :=
  (F.image (kLiftOcc hL)).card = n ∧
  ∀ f, NeutralMinimizes s ν f ↔ f ∈ F.image (kLiftOcc hL)

def NeutralGrandMinimizes (s μ : ℝ) (f : Cell L → ℝ) : Prop :=
  IsBinary f ∧ ∀ g : Cell L → ℝ, IsBinary g →
    neutralEnergy s f - μ*density f ≤ neutralEnergy s g - μ*density g

theorem kNeutral_lower (hs : 0 < s) (hf : IsBinary f) (hd : density f = kDensity m) :
    kNeutralFloor s m ≤ neutralEnergy s f :=
  le_trans (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (kNeutralMargin_pos hs).le (kLoss_nonneg f m))
      (mul_nonneg (by norm_num) (volume_pos L).le))) (kNeutral_at_density hs hf hd)

theorem kNeutral_minimizes_iff (hL : 3 ∣ L) (hs : 0 < s) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    NeutralMinimizes s (kDensity m) f ↔ f ∈ kCandidates hL m := by
  rw [kCandidates_iff]
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hmin g hg (kLoss_density g _ hl)
    rw [kNeutral_exact hg hl] at hu
    exact ⟨hf,kNeutral_rigidity hs hf hd hu⟩
  · rintro ⟨hf,hl⟩
    refine ⟨hf,kLoss_density _ _ hl,?_⟩
    intro g hg he
    rw [kNeutral_exact hf hl]
    exact kNeutral_lower hs hg he

theorem kNeutral_classified_thirds (hL : 3 ∣ L) (hs : 0 < s) (h3 : m ≤ 3) :
    KNeutralClassified s (kDensity m) hL (kMotifs m) (Nat.choose 3 m) :=
  ⟨kCandidates_card _ _,kNeutral_minimizes_iff hL hs h3⟩

theorem kNeutral_ground_states (hL : 3 ∣ L) (hs : 0 < s) :
    KNeutralClassified s (1/3) hL (kMotifs 1) 3 ∧
    KNeutralClassified s (2/3) hL (kMotifs 2) 3 := by
  have h1 := kNeutral_classified_thirds hL hs (by decide : 1 ≤ 3)
  have h2 := kNeutral_classified_thirds hL hs (by decide : 2 ≤ 3)
  rw [kDensity,Nat.cast_one, show Nat.choose 3 1 = 3 by decide] at h1
  rw [kDensity,Nat.cast_ofNat, show Nat.choose 3 2 = 3 by decide] at h2
  exact ⟨h1,h2⟩

theorem kNeutral_grand_lower (hs : 0 < s) (hf : IsBinary f) {μ : ℝ}
    (hμ : |μ-kNeutralMu s m| < kNeutralMargin s/2) :
    kNeutralFloor s m - μ*kDensity m ≤ neutralEnergy s f - μ*density f := by
  by_cases hd : density f = kDensity m
  · rw [hd]
    exact sub_le_sub (kNeutral_lower hs hf hd) le_rfl
  · exact (kNeutral_strict hs hf hμ hd).le

theorem kNeutral_grand_iff (hL : 3 ∣ L) (hs : 0 < s) (h3 : m ≤ 3) {μ : ℝ}
    (hμ : |μ-kNeutralMu s m| < kNeutralMargin s/2) (f : Cell L → ℝ) :
    NeutralGrandMinimizes s μ f ↔ f ∈ kCandidates hL m := by
  rw [kCandidates_iff]
  constructor
  · rintro ⟨hf,hmin⟩
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hmin g hg
    rw [kNeutral_exact hg hl,kLoss_density _ _ hl] at hu
    have hd : density f = kDensity m := by
      by_contra h
      exact not_lt.mpr hu (kNeutral_strict hs hf hμ h)
    rw [hd] at hu
    exact ⟨hf,kNeutral_rigidity hs hf hd (by linarith only [hu])⟩
  · rintro ⟨hf,hl⟩
    refine ⟨hf,?_⟩
    intro g hg
    rw [kNeutral_exact hf hl,kLoss_density _ _ hl]
    exact kNeutral_grand_lower hs hg hμ

/-- Uniformity in L gives the positive lower envelope on any sequence
of compatible cells without requiring a limiting minimizer. -/
theorem kNeutral_charge_sequence (hs : 0 < s) (m : ℕ) (side : ℕ → ℕ)
    [∀ i, NeZero (side i)] (p n : ∀ i, Cell (side i) → ℝ)
    (hp : ∀ i, IsBinary (p i)) (hn : ∀ i, IsBinary (n i))
    (hpd : ∀ i, density (p i) = kDensity m + 1/volume (side i))
    (hnd : ∀ i, density (n i) = kDensity m - 1/volume (side i)) :
    0 < kNeutralMargin s ∧ ∀ᶠ i in atTop,
      kNeutralMargin s ≤ volume (side i) * (neutralEnergy s (p i) +
      neutralEnergy s (n i) - 2*kNeutralFloor s m) :=
  ⟨kNeutralMargin_pos hs, Eventually.of_forall fun i =>
    (kNeutral_charge_uniform hs m (hp i) (hn i) (hpd i) (hnd i)).2⟩

end Stripe

