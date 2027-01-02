import Stripe.HubbardPhysical
import Stripe.HubbardPhase

/-!
# All-U physical plateau at two thirds

The low-U side moves the center by half the K eigenvalue and keeps the
same certified interval width. At the transition the plateau persists,
with six charge patterns attaining its grand-potential minimum.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {f fp fm : Cell L → ℝ} {u k : ℝ}

def OccupationGrandMinimizes (P : (Cell L → ℝ) → Prop) (V : Site → ℝ)
    (u : ℝ) (f : Cell L → ℝ) : Prop :=
  P f ∧ ∀ g, P g → physicalGrand V u f ≤ physicalGrand V u g

theorem occupation_grand_classify {P : (Cell L → ℝ) → Prop} {ν e c g r : ℝ}
    (hl : ∀ q, P q → volume L * (e + c * (density q - ν) + g * (density q - ν)^2 +
      r * |density q - ν|) ≤ energy V q)
    (hg : 0 ≤ g) (hu : |u - physicalCenter V c| < r / 2)
    (he : ∃ q, P q ∧ density q = ν ∧ energy V q = volume L * e) :
    OccupationGrandMinimizes P V u f ↔ OccupationMinimizes P V ν f := by
  have hmin (q : Cell L → ℝ) (hq : P q) (hd : density q = ν) :
      volume L * e ≤ energy V q := by
    simpa only [hd,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
      using hl q hq
  rw [occupation_minimizes_at hmin he]
  obtain ⟨q,hq,hd,he⟩ := he
  constructor
  · rintro ⟨hf,hm⟩
    obtain ⟨hb,hr⟩ := occupation_grand_rigid (hl _ hf) hg hu
    have hq' := (occupation_grand_rigid (hl _ hq) hg hu).2.mpr ⟨hd,he⟩
    exact ⟨hf,hr.mp (le_antisymm ((hm q hq).trans hq'.le) hb)⟩
  · rintro ⟨hf,hd',he'⟩
    have hf' := (occupation_grand_rigid (hl _ hf) hg hu).2.mpr ⟨hd',he'⟩
    exact ⟨hf,fun p hp => hf'.le.trans (occupation_grand_rigid (hl _ hp) hg hu).1⟩

theorem twoFlavor_floor (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hf : IsTwoFlavor f) (m : ℕ) :
    volume L * (twoFlavorEnergy V m + twoFlavorSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2 + 3 * k * |density f - kDensity m|) ≤
      energy V f :=
  (le_add_of_nonneg_right (hf.slack_nonneg V)).trans (twoFlavor_plateau hs hk hc hf m)

theorem twoFlavor_grand_lower (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hf : IsTwoFlavor f) (m : ℕ) (u : ℝ) :
    volume L * (physicalSite V (kDensity m) (twoFlavorEnergy V m) - u * kDensity m +
      kGamma V k / 2 * (density f - kDensity m)^2 +
      (3 * k / 2 - |u - physicalCenter V (twoFlavorSlope V k m)|) *
        |density f - kDensity m|) ≤ physicalGrand V u f :=
  occupation_grand_bound (twoFlavor_floor hs hk hc hf m) u

theorem twoFlavor_grand_iff (hL : 3 ∣ L) (hs : Summable V) (hk : 0 < k)
    (hc : KSupports V k) (hu : |u - physicalCenter V (twoFlavorSlope V k 2)| < 3 * k / 2)
    (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsTwoFlavor V u f ↔ f ∈ twoFlavorPatterns V hL := by
  have hV : KAdmissible V := ⟨hs,k,hk,hc⟩
  obtain ⟨q,hq⟩ := twoFlavorPatterns_nonempty V hL
  rw [occupation_grand_classify (fun _ hf => twoFlavor_floor hs hk.le hc hf 2)
    (kGamma_nonneg hc) hu ⟨q,twoFlavor_attains hL hV hq⟩]
  exact twoFlavor_minimizes_iff hL hV f

theorem twoFlavor_charge (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (hp : IsTwoFlavor fp) (hm : IsTwoFlavor fm)
    (hdp : density fp = kDensity 2 + 1 / volume L)
    (hdm : density fm = kDensity 2 - 1 / volume L) :
    3 * k + kGamma V k / volume L ≤ Ephys V fp + Ephys V fm -
      2 * volume L * physicalSite V (kDensity 2) (twoFlavorEnergy V 2) :=
  occupation_second_diff hdp hdm (twoFlavor_floor hs hk hc hp 2) (twoFlavor_floor hs hk hc hm 2)

theorem twoFlavor_charge_min (hL : 3 ∣ L) (hs : Summable V) (hk : 0 < k) (hc : KSupports V k)
    (hp : OccupationMinimizes IsTwoFlavor V (kDensity 2 + 1 / volume L) fp)
    (h₀ : OccupationMinimizes IsTwoFlavor V (kDensity 2) f)
    (hm : OccupationMinimizes IsTwoFlavor V (kDensity 2 - 1 / volume L) fm) :
    3 * k + kGamma V k / volume L ≤ Ephys V fp + Ephys V fm - 2 * Ephys V f := by
  have hV : KAdmissible V := ⟨hs,k,hk,hc⟩
  have he := (twoFlavor_attains hL hV ((twoFlavor_minimizes_iff hL hV f).mp h₀)).2.2
  have h : 2 * Ephys V f = 2 * volume L * physicalSite V (kDensity 2) (twoFlavorEnergy V 2) := by
    rw [Ephys,physicalSite,he,h₀.2.1]
    ring
  rw [h]
  exact twoFlavor_charge hs hk.le hc hp.1 hm.1 hp.2.1 hm.2.1

theorem twoFlavor_center (V : Site → ℝ) (k : ℝ) :
    physicalCenter V (twoFlavorSlope V k 2) =
      physicalCenter V (kSlope V k 2) + min (symbol V Kx Ky) 0 / 2 := by
  unfold physicalCenter twoFlavorSlope twoFlavorShift
  ring

theorem twoFlavor_splitting (hL : 3 ∣ L) (hs : Summable V)
    {g : Cell L → ℝ} (hf : f ∈ doubleCandidates hL) (hg : g ∈ kCandidates hL 2) :
    Ephys V f - Ephys V g = (V 0 + symbol (off V) Kx Ky) * volume L / 3 := by
  have h := doubleCandidates_splitting hL hs hf hg
  rw [hubbard_symbol hs] at h
  rw [Ephys,Ephys,kLoss_density _ _ ((doubleCandidates_iff hL f).mp hf).2.1,
    kLoss_density _ _ ((kCandidates_iff hL 2 g).mp hg).2]
  linarith only [h]

end Stripe
