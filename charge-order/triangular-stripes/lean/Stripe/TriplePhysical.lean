import Stripe.TriplePlateauMix

/-!
# Physical implications of the mixture inequalities

The ordered margin w yields a physical interval of width w about the
shifted center (c−V(0))/2 and a lower bound w on the particle–hole
second difference. The statements hold for arbitrary integer competitors.
-/
noncomputable section
namespace Stripe
variable {L : ℕ} [NeZero L] {f fp fm : Cell L → ℝ} {V : Site → ℝ}
variable {ν e c w u : ℝ} {m : ℕ}

theorem AtomicPlateau.floor (h : AtomicPlateau V ν e c w) (hw : 0 ≤ w)
    (hf : IsOccupation f) :
    volume L * (e + c * (density f - ν) + 0 * (density f - ν)^2 +
      w * |density f - ν|) ≤ energy V f := by
  have hn := mul_nonneg hw (add_nonneg (defects_nonneg f) hf.doublons_nonneg)
  linarith only [hn,h hf]

theorem KAtomicPlateau.floor (h : KAtomicPlateau V m c w) (hw : 0 ≤ w)
    (hf : IsOccupation f) :
    volume L * (kEnergy V m + c * (density f - kDensity m) +
      0 * (density f - kDensity m)^2 + w * |density f - kDensity m|) ≤ energy V f := by
  have hn := mul_nonneg hw (add_nonneg (kLoss_nonneg f m) hf.doublons_nonneg)
  linarith only [hn,h hf]

theorem AtomicPlateau.charge (h : AtomicPlateau V ν e c w) (hw : 0 ≤ w)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = ν + 1 / volume L) (hdm : density fm = ν - 1 / volume L) :
    w ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V ν e := by
  simpa only [zero_div,add_zero] using
    occupation_second_diff hdp hdm (h.floor hw hp) (h.floor hw hm)

theorem KAtomicPlateau.charge (h : KAtomicPlateau V m c w) (hw : 0 ≤ w)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = kDensity m + 1 / volume L) (hdm : density fm = kDensity m - 1 / volume L) :
    w ≤ Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (kDensity m) (kEnergy V m) := by
  simpa only [zero_div,add_zero] using
    occupation_second_diff hdp hdm (h.floor hw hp) (h.floor hw hm)

theorem AtomicPlateau.at_density
    (h : AtomicPlateau V (refDensity m) (refEnergy V m) c w) (hw : 0 < w)
    (hs : Summable V) (hm : equalM V) (hf : IsOccupation f) (hd : density f = refDensity m) :
    volume L * refEnergy V m ≤ energy V f ∧
      (energy V f = volume L * refEnergy V m ↔ IsBinary f ∧ periodTwo f) := by
  have hh := h hf
  simp only [hd,sub_self,mul_zero,add_zero,abs_zero,zero_add] at hh
  have hn := mul_nonneg hw.le (add_nonneg (defects_nonneg f) hf.doublons_nonneg)
  refine ⟨by linarith only [hn,hh],?_,?_⟩
  · intro he
    have hx : w * (defects f + doublons f) = 0 := le_antisymm (by linarith only [he,hh]) hn
    have hz := (mul_eq_zero.mp hx).resolve_left hw.ne'
    obtain ⟨hd',hp⟩ := (add_eq_zero_iff_of_nonneg (defects_nonneg f)
      hf.doublons_nonneg).mp hz
    exact ⟨hf.doublons_zero_iff.mp hp,(defects_zero_iff f).mp hd'⟩
  · rintro ⟨hb,hp⟩
    rw [energy_periodTwo hs hm hb hp,hd]
    rfl

theorem KAtomicPlateau.at_density (h : KAtomicPlateau V m c w) (hw : 0 < w)
    (hs : Summable V) (hf : IsOccupation f) (hd : density f = kDensity m) :
    volume L * kEnergy V m ≤ energy V f ∧
      (energy V f = volume L * kEnergy V m ↔ IsBinary f ∧ kLoss f m = 0) := by
  have hh := h hf
  simp only [hd,sub_self,mul_zero,add_zero,abs_zero,zero_add] at hh
  have hn := mul_nonneg hw.le (add_nonneg (kLoss_nonneg f m) hf.doublons_nonneg)
  refine ⟨by linarith only [hn,hh],?_,?_⟩
  · intro he
    have hx : w * (kLoss f m + doublons f) = 0 := le_antisymm (by linarith only [he,hh]) hn
    have hz := (mul_eq_zero.mp hx).resolve_left hw.ne'
    obtain ⟨hl,hp⟩ := (add_eq_zero_iff_of_nonneg (kLoss_nonneg f m) hf.doublons_nonneg).mp hz
    exact ⟨hf.doublons_zero_iff.mp hp,hl⟩
  · rintro ⟨hb,hp⟩
    exact kEnergy_exact hs hb hp

theorem QuarterGaps.full_quarters (h : QuarterGaps V) (hs : Summable V) (hm : equalM V) :
    FullQuarters V := by
  intro L _ m f h1 h3 hf hd
  obtain ⟨c,w,hw,hp⟩ := h m h1 h3
  exact hp.at_density hw hs hm hf hd

theorem AtomicPlateau.minimizes_iff
    (h : AtomicPlateau V (refDensity m) (refEnergy V m) c w) (hw : 0 < w)
    (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V) (h4 : m ≤ 4) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (refDensity m) f ↔ f ∈ candidates hL m := by
  rw [occupation_minimizes_at (fun _ hf hd => (h.at_density hw hs hm hf hd).1)
    (occupation_four_exists hL hs hm h4)]
  constructor
  · rintro ⟨hf,hd,he⟩
    obtain ⟨hb,hp⟩ := (h.at_density hw hs hm hf hd).2.mp he
    exact (candidates_iff hL m f).mpr ⟨hb,hd,hp⟩
  · exact occupation_four_attains hL hs hm

theorem KAtomicPlateau.minimizes_iff
    (h : KAtomicPlateau V m c w) (hw : 0 < w) (hL : 3 ∣ L)
    (hs : Summable V) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (kDensity m) f ↔ f ∈ kCandidates hL m := by
  rw [occupation_minimizes_at (fun _ hf hd => (h.at_density hw hs hf hd).1)
    (hubbard_three_attains hL hs h3),kCandidates_iff]
  constructor
  · rintro ⟨hf,hd,he⟩
    exact (h.at_density hw hs hf hd).2.mp he
  · rintro ⟨hf,hl⟩
    exact ⟨hf.occupation,kLoss_density _ _ hl,kEnergy_exact hs hf hl⟩

theorem AtomicPlateau.grand_iff
    (h : AtomicPlateau V (refDensity m) (refEnergy V m) c w) (hw : 0 < w)
    (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V) (h4 : m ≤ 4)
    (hu : |u - physicalCenter V c| < w / 2) (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ candidates hL m := by
  rw [occupation_grand_classify (fun _ hf => h.floor hw.le hf) le_rfl hu
    (occupation_four_exists hL hs hm h4)]
  exact h.minimizes_iff hw hL hs hm h4 f

theorem KAtomicPlateau.grand_iff (h : KAtomicPlateau V m c w)
    (hw : 0 < w) (hL : 3 ∣ L) (hs : Summable V) (h3 : m ≤ 3)
    (hu : |u - physicalCenter V c| < w / 2) (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ kCandidates hL m := by
  rw [occupation_grand_classify (fun _ hf => h.floor hw.le hf) le_rfl hu
    (hubbard_three_attains hL hs h3)]
  exact h.minimizes_iff hw hL hs h3 f

end Stripe
