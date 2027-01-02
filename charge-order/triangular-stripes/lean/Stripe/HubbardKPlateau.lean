import Stripe.HubbardColors

/-!
# Canonical and grand-canonical bounds for finite on-site repulsion

A nonnegative K eigenvalue penalizes on-site pairs. When it is negative
the two-flavor cap gives a different affine support line. At two thirds
the shifted line is attained by a single occupied color of pairs.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {k : ℝ} {m : ℕ}

def OccupationMinimizes (P : (Cell L → ℝ) → Prop) (V : Site → ℝ) (ν : ℝ)
    (f : Cell L → ℝ) : Prop :=
  P f ∧ density f = ν ∧
    ∀ g : Cell L → ℝ, P g → density g = ν → energy V f ≤ energy V g

theorem occupation_minimizes_at {P : (Cell L → ℝ) → Prop} {ν e : ℝ}
    (hl : ∀ g, P g → density g = ν → e ≤ energy V g)
    (he : ∃ g, P g ∧ density g = ν ∧ energy V g = e) :
    OccupationMinimizes P V ν f ↔ P f ∧ density f = ν ∧ energy V f = e := by
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨g,hg,hgd,hge⟩ := he
    exact ⟨hf,hd,le_antisymm ((hmin g hg hgd).trans hge.le) (hl f hf hd)⟩
  · rintro ⟨hf,hd,hE⟩
    exact ⟨hf,hd,fun g hg hgd => hE.le.trans (hl g hg hgd)⟩

theorem hubbard_three_plateau (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hf : IsOccupation f) (m : ℕ) :
    volume L * kFloor V k m (density f) + symbol V Kx Ky * doublons f ≤ energy V f := by
  have hh := mul_le_mul_of_nonneg_left (hf.kLoss_lower m) hk
  unfold kFloor
  linarith only [hh,hubbard_three_gap hs hc f m]

theorem hubbard_three_at_density (hs : Summable V) (hc : KSupports V k)
    (hd : density f = kDensity m) :
    volume L * kEnergy V m + k / 2 * kLoss f m +
      symbol V Kx Ky * doublons f ≤ energy V f := by
  have hh := hubbard_three_gap hs hc f m
  simpa only [hd,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using hh

def twoFlavorShift (V : Site → ℝ) : ℝ := min (symbol V Kx Ky) 0

def twoFlavorEnergy (V : Site → ℝ) (m : ℕ) : ℝ :=
  kEnergy V m + twoFlavorShift V * kDensity m

def twoFlavorSlope (V : Site → ℝ) (k : ℝ) (m : ℕ) : ℝ :=
  kSlope V k m + twoFlavorShift V

def twoFlavorSlack (V : Site → ℝ) (f : Cell L → ℝ) : ℝ :=
  symbol V Kx Ky * doublons f - twoFlavorShift V * (volume L * density f)

theorem IsTwoFlavor.slack_nonneg (hf : IsTwoFlavor f) (V : Site → ℝ) :
    0 ≤ twoFlavorSlack V f := by
  unfold twoFlavorSlack twoFlavorShift
  rcases le_total 0 (symbol V Kx Ky) with h|h
  · rw [min_eq_right h,zero_mul,sub_zero]
    exact mul_nonneg h hf.1.doublons_nonneg
  · rw [min_eq_left h]
    exact sub_nonneg.mpr (mul_le_mul_of_nonpos_left hf.doublons_le h)

theorem IsTwoFlavor.slack_zero_high (hf : IsTwoFlavor f) (h : 0 < symbol V Kx Ky) :
    twoFlavorSlack V f = 0 ↔ IsBinary f := by
  rw [twoFlavorSlack,twoFlavorShift,min_eq_right h.le,zero_mul,sub_zero,
    mul_eq_zero,or_iff_right h.ne',hf.1.doublons_zero_iff]

theorem slack_zero_low (f : Cell L → ℝ) (h : symbol V Kx Ky < 0) :
    twoFlavorSlack V f = 0 ↔ doublons f = volume L * density f := by
  rw [twoFlavorSlack,twoFlavorShift,min_eq_left h.le,sub_eq_zero,mul_right_inj' h.ne]

theorem slack_zero_critical (f : Cell L → ℝ) (h : symbol V Kx Ky = 0) :
    twoFlavorSlack V f = 0 := by simp [twoFlavorSlack,twoFlavorShift,h]

theorem twoFlavor_gap (hs : Summable V) (hc : KSupports V k) (f : Cell L → ℝ) (m : ℕ) :
    volume L * (twoFlavorEnergy V m + twoFlavorSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2) +
      k / 2 * kLoss f m + twoFlavorSlack V f ≤ energy V f := by
  unfold twoFlavorEnergy twoFlavorSlope twoFlavorSlack
  linarith only [hubbard_three_gap hs hc f m]

theorem twoFlavor_plateau (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hf : IsTwoFlavor f) (m : ℕ) :
    volume L * (twoFlavorEnergy V m + twoFlavorSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2 + 3 * k * |density f - kDensity m|) +
      twoFlavorSlack V f ≤ energy V f := by
  have hh := mul_le_mul_of_nonneg_left (hf.1.kLoss_lower m) hk
  linarith only [hh,twoFlavor_gap hs hc f m]

theorem twoFlavor_at_density (hs : Summable V) (hc : KSupports V k)
    (hd : density f = kDensity m) :
    volume L * twoFlavorEnergy V m + k / 2 * kLoss f m +
      twoFlavorSlack V f ≤ energy V f := by
  have hh := twoFlavor_gap hs hc f m
  simpa only [hd,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using hh

theorem twoFlavor_lower (hV : KAdmissible V) (hf : IsTwoFlavor f)
    (hd : density f = kDensity m) : volume L * twoFlavorEnergy V m ≤ energy V f := by
  obtain ⟨hs,k,hk,hc⟩ := hV
  have hh := mul_nonneg (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2)) (kLoss_nonneg f m)
  linarith only [hf.slack_nonneg V,hh,twoFlavor_at_density hs hc hd]

theorem twoFlavor_eq_iff (hV : KAdmissible V) (hf : IsTwoFlavor f)
    (hd : density f = kDensity m) :
    energy V f = volume L * twoFlavorEnergy V m ↔ kLoss f m = 0 ∧ twoFlavorSlack V f = 0 := by
  obtain ⟨hs,k,hk,hc⟩ := hV
  constructor
  · intro he
    have h := twoFlavor_at_density hs hc hd
    have hh := mul_nonneg (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2)) (kLoss_nonneg f m)
    have h0 : k / 2 * kLoss f m = 0 := le_antisymm
      (by linarith only [he,h,hf.slack_nonneg V]) hh
    exact ⟨(mul_eq_zero.mp h0).resolve_left (div_pos hk (by norm_num)).ne',
      le_antisymm (by linarith only [h,he,hh]) (hf.slack_nonneg V)⟩
  · rintro ⟨hl,hz⟩
    rw [hubbard_three_exact hs hl,twoFlavorEnergy]
    rw [twoFlavorSlack,hd] at hz
    linarith only [hz]

end Stripe
