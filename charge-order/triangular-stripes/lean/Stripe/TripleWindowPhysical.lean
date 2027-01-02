import Stripe.TripleWindow

/-!
# Physical conclusions for the explicit mixture windows

The strict remainder puts both endpoints of each displayed interval
inside a larger open plateau. Hence the second difference is strictly
larger than the explicit width, and both endpoints have precisely the
same minimizing crystals as the interior.
-/
noncomputable section
namespace Stripe
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {ν e w u : ℝ} {m : ℕ}
variable {fp fm : Cell L → ℝ}

theorem ChargeWindow.charge (h : ChargeWindow V ν e w)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = ν + 1 / volume L) (hdm : density fm = ν - 1 / volume L) :
    w ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V ν e := by
  obtain ⟨c,hc⟩ := h
  have hl (f : Cell L → ℝ) (hf : IsOccupation f) :
      volume L * (e + c * (density f - ν) + 0 * (density f - ν)^2 +
        w * |density f - ν|) ≤ energy V f := by
    simpa only [zero_mul,add_zero] using hc hf
  simpa only [zero_div,add_zero] using occupation_second_diff hdp hdm (hl _ hp) (hl _ hm)

theorem FourWindow.larger (h : FourWindow V m w) :
    ∃ ρ : ℝ, w < ρ ∧ ChargeWindow V (refDensity m) (refEnergy V m) ρ := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨w + ε,by linarith only [hε],c,?_⟩
  intro L _ f hf
  have hn := mul_nonneg hε.le (add_nonneg (defects_nonneg f) hf.doublons_nonneg)
  linarith only [hc hf,hn]

theorem ThreeWindow.larger (h : ThreeWindow V m w) :
    ∃ ρ : ℝ, w < ρ ∧ ChargeWindow V (kDensity m) (kEnergy V m) ρ := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨w + ε,by linarith only [hε],c,?_⟩
  intro L _ f hf
  have hn := mul_nonneg hε.le (add_nonneg (kLoss_nonneg f m) hf.doublons_nonneg)
  linarith only [hc hf,hn]

theorem FourWindow.atomic (h : FourWindow V m w) (hw : 0 ≤ w) :
    AtomicGap V (refDensity m) (refEnergy V m) := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨c,ε,hε,?_⟩
  intro L _ f hf
  have hn := mul_nonneg (volume_pos L).le
    (mul_nonneg hw (abs_nonneg (density f - refDensity m)))
  linarith only [hc hf,hn]

theorem ThreeWindow.atomic (h : ThreeWindow V m w) (hw : 0 ≤ w) : KAtomicGap V m := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨c,ε,hε,?_⟩
  intro L _ f hf
  have hn := mul_nonneg (volume_pos L).le
    (mul_nonneg hw (abs_nonneg (density f - kDensity m)))
  linarith only [hc hf,hn]

theorem FiveWindows.four_charge_strict (h : FiveWindows V w u) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = refDensity m + 1 / volume L)
    (hdm : density fm = refDensity m - 1 / volume L) :
    w < Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (refDensity m) (refEnergy V m) := by
  obtain ⟨ρ,hρ,hc⟩ := (h.1 m h1 h3).larger
  exact hρ.trans_le (hc.charge hp hm hdp hdm)

theorem FiveWindows.three_charge_strict (h : FiveWindows V w u) (h1 : 1 ≤ m) (h2 : m ≤ 2)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = kDensity m + 1 / volume L)
    (hdm : density fm = kDensity m - 1 / volume L) :
    u < Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (kDensity m) (kEnergy V m) := by
  obtain ⟨ρ,hρ,hc⟩ := (h.2 m h1 h2).larger
  exact hρ.trans_le (hc.charge hp hm hdp hdm)

theorem FiveWindows.four_charge (h : FiveWindows V w u) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = refDensity m + 1 / volume L)
    (hdm : density fm = refDensity m - 1 / volume L) :
    w ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (refDensity m) (refEnergy V m) :=
  (h.four_charge_strict h1 h3 hp hm hdp hdm).le

theorem FiveWindows.three_charge (h : FiveWindows V w u) (h1 : 1 ≤ m) (h2 : m ≤ 2)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = kDensity m + 1 / volume L)
    (hdm : density fm = kDensity m - 1 / volume L) :
    u ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (kDensity m) (kEnergy V m) :=
  (h.three_charge_strict h1 h2 hp hm hdp hdm).le

theorem FourWindow.grand (h : FourWindow V m w) (hw : 0 ≤ w)
    (hs : Summable V) (hm : equalM V) (h4 : m ≤ 4) :
    ∃ z : ℝ, ∀ u : ℝ, |u - z| ≤ w / 2 → ∀ (L : ℕ) [NeZero L] (hL : 2 ∣ L)
      (f : Cell L → ℝ), OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ candidates hL m := by
  obtain ⟨ρ,hρ,c,hc⟩ := h.larger
  obtain ⟨a,b,hb,hp⟩ := h.atomic hw
  refine ⟨physicalCenter V c,?_⟩
  intro u hu L _ hL f
  have ht : |u - physicalCenter V c| < ρ / 2 := by linarith only [hu,hρ]
  have hl (q : Cell L → ℝ) (hq : IsOccupation q) :
      volume L * (refEnergy V m + c * (density q - refDensity m) +
        0 * (density q - refDensity m)^2 + ρ * |density q - refDensity m|) ≤ energy V q := by
    simpa only [zero_mul,add_zero] using hc hq
  rw [occupation_grand_classify hl le_rfl ht (occupation_four_exists hL hs hm h4)]
  exact hp.minimizes_iff hb hL hs hm h4 f

theorem ThreeWindow.grand (h : ThreeWindow V m w) (hw : 0 ≤ w)
    (hs : Summable V) (h3 : m ≤ 3) :
    ∃ z : ℝ, ∀ u : ℝ, |u - z| ≤ w / 2 → ∀ (L : ℕ) [NeZero L] (hL : 3 ∣ L)
      (f : Cell L → ℝ), OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ kCandidates hL m := by
  obtain ⟨ρ,hρ,c,hc⟩ := h.larger
  obtain ⟨a,b,hb,hp⟩ := h.atomic hw
  refine ⟨physicalCenter V c,?_⟩
  intro u hu L _ hL f
  have ht : |u - physicalCenter V c| < ρ / 2 := by linarith only [hu,hρ]
  have hl (q : Cell L → ℝ) (hq : IsOccupation q) :
      volume L * (kEnergy V m + c * (density q - kDensity m) +
        0 * (density q - kDensity m)^2 + ρ * |density q - kDensity m|) ≤ energy V q := by
    simpa only [zero_mul,add_zero] using hc hq
  rw [occupation_grand_classify hl le_rfl ht (hubbard_three_attains hL hs h3)]
  exact hp.minimizes_iff hb hL hs h3 f

end Stripe
