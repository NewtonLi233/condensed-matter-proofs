import Stripe.HubbardTwoFlavor

/-!
# Unrestricted integer occupations at K fillings

When the K eigenvalue is positive, multiple occupancy costs strictly
positive energy and the original three-color crystals are rigid. The
nonnegative case still gives the full charge and plateau estimates.
-/
noncomputable section
namespace Stripe
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {f fp fm : Cell L → ℝ} {u k : ℝ} {m : ℕ}

theorem hubbard_three_floor (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (heig : 0 ≤ symbol V Kx Ky) (hf : IsOccupation f) (m : ℕ) :
    volume L * kFloor V k m (density f) ≤ energy V f :=
  (le_add_of_nonneg_right (mul_nonneg heig hf.doublons_nonneg)).trans
    (hubbard_three_plateau hs hk hc hf m)

theorem hubbard_three_lower (hV : KAdmissible V) (heig : 0 ≤ symbol V Kx Ky)
    (hf : IsOccupation f) (hd : density f = kDensity m) :
    volume L * kEnergy V m ≤ energy V f := by
  obtain ⟨hs,k,hk,hc⟩ := hV
  have he := hubbard_three_floor hs hk.le hc heig hf m
  simpa only [kFloor,hd,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    using he

theorem hubbard_three_binary (hV : KAdmissible V) (heig : 0 < symbol V Kx Ky)
    (hf : IsOccupation f) (hd : density f = kDensity m)
    (he : energy V f = volume L * kEnergy V m) : IsBinary f := by
  obtain ⟨hs,k,hk,hc⟩ := hV
  have hl := mul_nonneg (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2)) (kLoss_nonneg f m)
  have hn : symbol V Kx Ky * doublons f = 0 := le_antisymm
    (by linarith only [hl,he,hubbard_three_at_density hs hc hd])
    (mul_nonneg heig.le hf.doublons_nonneg)
  exact hf.doublons_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left heig.ne')

theorem hubbard_three_attains (hL : 3 ∣ L) (hs : Summable V) (h3 : m ≤ 3) :
    ∃ f : Cell L → ℝ, IsOccupation f ∧ density f = kDensity m ∧
      energy V f = volume L * kEnergy V m := by
  obtain ⟨f,hf⟩ := kCandidates_nonempty hL h3
  obtain ⟨hb,hl⟩ := (kCandidates_iff hL m f).mp hf
  exact ⟨f,hb.occupation,kLoss_density _ _ hl,kEnergy_exact hs hb hl⟩

theorem hubbard_three_minimizes_iff (hL : 3 ∣ L) (hV : KAdmissible V)
    (heig : 0 < symbol V Kx Ky) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (kDensity m) f ↔ f ∈ kCandidates hL m := by
  rw [occupation_minimizes_at (fun _ hf hd => hubbard_three_lower hV heig.le hf hd)
    (hubbard_three_attains hL hV.1 h3),kCandidates_iff]
  constructor
  · rintro ⟨hf,hd,he⟩
    have hb := hubbard_three_binary hV heig hf hd he
    exact ⟨hb,(kGas_eq_iff hV hb hd).mp he⟩
  · rintro ⟨hf,hl⟩
    exact ⟨hf.occupation,kLoss_density _ _ hl,kEnergy_exact hV.1 hf hl⟩

theorem hubbard_three_grand_iff (hL : 3 ∣ L) (hs : Summable V) (hk : 0 < k)
    (hc : KSupports V k) (heig : 0 < symbol V Kx Ky) (h3 : m ≤ 3)
    (hu : |u - physicalCenter V (kSlope V k m)| < 3 * k / 2) (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ kCandidates hL m := by
  have hh (q : Cell L → ℝ) (hq : IsOccupation q) :=
    hubbard_three_floor hs hk.le hc heig.le hq m
  unfold kFloor at hh
  rw [occupation_grand_classify hh (kGamma_nonneg hc) hu (hubbard_three_attains hL hs h3)]
  exact hubbard_three_minimizes_iff hL ⟨hs,k,hk,hc⟩ heig h3 f

theorem hubbard_charge_three (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k)
    (heig : 0 ≤ symbol V Kx Ky) (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = kDensity m + 1 / volume L)
    (hdm : density fm = kDensity m - 1 / volume L) :
    3 * k + kGamma V k / volume L ≤ Ephys V fp + Ephys V fm -
      2 * volume L * physicalSite V (kDensity m) (kEnergy V m) :=
  occupation_second_diff (c := kSlope V k m) hdp hdm
    (hubbard_three_floor hs hk hc heig hp m) (hubbard_three_floor hs hk hc heig hm m)

end Stripe
