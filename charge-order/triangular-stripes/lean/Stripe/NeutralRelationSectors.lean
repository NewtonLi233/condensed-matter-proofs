import Stripe.NeutralRelationCritical

/-!
# Necessary chemical-potential intervals for all three M sectors

Take the chords joining successive three-colour densities, including
the empty and full cells. Each M sector gives the same upper bound on
the width of a global plateau. Competitors outside these seven sectors
can only shorten an interval.
-/
noncomputable section
namespace Stripe
open Real
variable {L : ℕ} [NeZero L] {s μ : ℝ} {f : Cell L → ℝ}

def neutralMuLower (s ν : ℝ) :=
  3*ν*neutralSymbol s π 0/2 - 2*(4*ν-1)*kNeutralM s/3

def neutralWidthBound (s : ℝ) := (8*kNeutralM s - 9*neutralSymbol s π 0)/6

theorem neutral_width_sign (hs : 0 < s) :
    (0 < neutralWidthBound s ↔ s < neutralCritical) ∧
    (neutralWidthBound s = 0 ↔ s = neutralCritical) ∧
    (neutralWidthBound s < 0 ↔ neutralCritical < s) := by
  obtain ⟨_,hl,he,hu⟩ := neutral_sector_crossing hs
  rw [←hl,←he,←hu]
  simp only [neutralWidthBound,neutralFloor,kNeutralFloor,kDensity,Nat.cast_one]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,by constructor <;> intro h <;> linarith⟩

theorem neutral_grand_interval (hL : 3 ∣ L) (hs : 0 < s)
    (hf : NeutralGrandMinimizes s μ f) (hd : commensurate (density f)) :
    neutralMuLower s (density f) ≤ μ ∧
      μ ≤ neutralMuLower s (density f) + neutralWidthBound s := by
  have h (m : ℕ) (h3 : m ≤ 3) :
      neutralFloor s (density f) - μ*density f ≤ kNeutralFloor s m - μ*kDensity m := by
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hf.2 g hg
    rw [kNeutral_exact hg hl,kLoss_density _ _ hl] at hu
    exact le_trans (sub_le_sub (neutral_lower hs hf.1 hd) le_rfl) hu
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    at h0 h1 h2 h3
  unfold neutralMuLower neutralWidthBound
  rcases hd with hd|hd|hd <;> rw [hd] at h0 h1 h2 h3 ⊢ <;>
    constructor <;> linarith only [h0,h1,h2,h3]

theorem neutral_no_M_above (hL : 3 ∣ L) (hc : neutralCritical < s)
    (hf : NeutralGrandMinimizes s μ f) : ¬ commensurate (density f) := by
  intro hd
  have hs : 0 < s := by linarith only [neutralCritical_bounds.1,hc]
  obtain ⟨hl,hu⟩ := neutral_grand_interval hL hs hf hd
  linarith only [hl,hu,(neutral_width_sign hs).2.2.mpr hc]

theorem neutral_M_at_crossing (hL : 3 ∣ L)
    (hf : NeutralGrandMinimizes neutralCritical μ f) (hd : commensurate (density f)) :
    μ = (2-4*density f)*kNeutralM neutralCritical/3 := by
  have hs : 0 < neutralCritical := by linarith only [neutralCritical_bounds.1]
  obtain ⟨hl,hu⟩ := neutral_grand_interval hL hs hf hd
  rw [(neutral_width_sign hs).2.1.mpr rfl,add_zero] at hu
  rw [le_antisymm hu hl,neutralMuLower]
  linear_combination (density f / 6) * neutral_MK_equal

/-- The obstruction is independent of common period and of the two
configurations realizing the endpoints. -/
theorem neutral_plateau_width {L' : ℕ} [NeZero L'] {g : Cell L' → ℝ} {μ' : ℝ}
    (hL : 3 ∣ L) (hL' : 3 ∣ L') (hs : 0 < s)
    (hf : NeutralGrandMinimizes s μ f) (hg : NeutralGrandMinimizes s μ' g)
    (hd : commensurate (density f)) (he : density g = density f) :
    |μ-μ'| ≤ neutralWidthBound s := by
  have h := neutral_grand_interval hL hs hf hd
  have h' := neutral_grand_interval hL' hs hg (he.symm ▸ hd)
  rw [he] at h'
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

end Stripe
