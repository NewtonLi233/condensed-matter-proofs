import Stripe.AtomicLawPeriodic

/-!
# Exact two-flavour transition at two thirds for stationary laws

The sign of the full K symbol selects single occupations or paired
occupations. At zero both orbits can occur. No moment beyond order
two is used to recover the complete infinite configuration.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter Finset
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V : Site → ℝ} {m : ℕ} {k u : ℝ}

namespace IntegerStationary
variable (h : IntegerStationary μ F)
include h

theorem k_instability_bound (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k) (m : ℕ) :
    kEnergy V m + kSlope V k m*(lawDensity μ F-kDensity m) +
      symbol V Kx Ky * lawDoublons μ F + k/2 * kLawLoss μ F m ≤ lawEnergy μ F V := by
  have ht := h.transfer hs (kDensity m) (kEnergy V m) (kSlope V k m) (symbol V Kx Ky)
    ((h.triangle_mean m).scale (k/2)) (by
      intro n ω f hf
      have hp := mul_le_mul_of_nonneg_left (padded_tri n (F ω) m)
        (div_nonneg hk (by norm_num : (0:ℝ) ≤ 2))
      rw [←hf] at hp
      have he := hubbard_three_gap hs hc f m
      have hγ := mul_nonneg (volume_pos (n+4+1)).le
        (mul_nonneg (kGamma_nonneg hc) (sq_nonneg (density f - kDensity m)))
      rw [← Finset.mul_sum]
      unfold boxVolume
      linarith only [hp,he,hγ])
  rw [integral_const_mul] at ht
  exact ht

theorem k_multiplicity_plateau (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k) (m : ℕ) :
    kEnergy V m + kSlope V k m*(lawDensity μ F-kDensity m) +
      symbol V Kx Ky * lawDoublons μ F + 3*k*|lawDensity μ F-kDensity m| ≤
      lawEnergy μ F V := by
  have hb (a : ℝ) (ha : ∀ x, a*x ≤ |x|) :
      kEnergy V m + (kSlope V k m+3*k*a)*(lawDensity μ F-kDensity m) +
        symbol V Kx Ky * lawDoublons μ F ≤ lawEnergy μ F V := by
    have hp : SameAverage μ (fun _ _ => (0:ℝ)) := ⟨fun _ => integrable_zero _ _ _,fun _ => rfl⟩
    have ht := h.transfer hs (kDensity m) (kEnergy V m) (kSlope V k m+3*k*a)
      (symbol V Kx Ky) hp (by
        intro n ω f hf
        have ho : IsOccupation f := hf.symm ▸ h.restriction (n+4) ω
        have he := hubbard_three_plateau hs hk hc ho m
        have hγ := mul_nonneg (volume_pos (n+4+1)).le
          (mul_nonneg (kGamma_nonneg hc) (sq_nonneg (density f-kDensity m)))
        have hm := mul_le_mul_of_nonneg_left (ha (density f-kDensity m))
          (mul_nonneg hk (volume_pos (n+4+1)).le)
        unfold kFloor at he
        rw [Finset.sum_const_zero]
        unfold boxVolume
        linarith only [he,hγ,hm])
    simpa only [integral_zero,add_zero] using ht
  rcases le_total 0 (lawDensity μ F-kDensity m) with h0|h0
  · rw [abs_of_nonneg h0]
    linarith only [hb 1 (fun x => by rw [one_mul]; exact le_abs_self x)]
  · rw [abs_of_nonpos h0]
    linarith only [hb (-1) (fun x => by rw [neg_one_mul]; exact neg_le_abs x)]

end IntegerStationary

namespace OccupationLaw
variable (h : OccupationLaw μ F 2)
include h

omit [IsProbabilityMeasure μ] in
theorem two_restriction (n : ℕ) (ω : Ω) : IsTwoFlavor (restrictBox n (F ω)) := by
  refine ⟨fun x => h.nat ω (boxPoint n x),fun x => ?_⟩
  simpa only [restrictBox,Function.comp_apply,Nat.cast_ofNat] using h.cap ω (boxPoint n x)

theorem count_le : lawDoublons μ F ≤ lawDensity μ F := by
  have he := integral_mono (h.integer.pairs_int 0) (h.integer.density_int 0) (by
    intro ω
    apply (div_le_iff₀ (boxVolume_pos _)).mpr
    rw [mul_comm]
    exact (h.two_restriction 0 ω).doublons_le)
  rwa [h.integer.pairs_mean,h.integer.density_mean] at he

theorem shift_le (V : Site → ℝ) :
    twoFlavorShift V * lawDensity μ F ≤ symbol V Kx Ky * lawDoublons μ F := by
  unfold twoFlavorShift
  rcases le_total 0 (symbol V Kx Ky) with hp|hp
  · rw [min_eq_right hp,zero_mul]
    exact mul_nonneg hp h.integer.count_nonneg
  · rw [min_eq_left hp]
    exact mul_le_mul_of_nonpos_left h.count_le hp

theorem two_bound (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k) :
    twoFlavorEnergy V 2 + twoFlavorSlope V k 2 * (lawDensity μ F-kDensity 2) +
      k/2 * kLawLoss μ F 2 ≤ lawEnergy μ F V := by
  unfold twoFlavorEnergy twoFlavorSlope
  linarith only [h.integer.k_instability_bound hs hk hc 2,h.shift_le V]

theorem two_plateau (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k) :
    twoFlavorEnergy V 2 + twoFlavorSlope V k 2 * (lawDensity μ F-kDensity 2) +
      3*k*|lawDensity μ F-kDensity 2| ≤ lawEnergy μ F V := by
  unfold twoFlavorEnergy twoFlavorSlope
  linarith only [h.integer.k_multiplicity_plateau hs hk hc 2,h.shift_le V]

theorem two_rigid (hV : KAdmissible V) (hl : kLawLoss μ F 2 = 0)
    (hE : lawEnergy μ F V = twoFlavorEnergy V 2) : TwoFlavorLawCrystals μ F V := by
  have hp := h.integer.triangle_periodic hl
  have he := h.integer.periodic_energy hV.1 2 (hp.mono fun _ hw => hw.1)
  have hi : Integrable (fun ω => IntegerStationary.sample F V 2 ω - twoFlavorEnergy V 2) μ :=
    (h.integer.sample_int hV.1 2).sub (integrable_const _)
  have hz : (∫ ω, IntegerStationary.sample F V 2 ω - twoFlavorEnergy V 2 ∂μ) = 0 := by
    rw [integral_sub (h.integer.sample_int hV.1 2) (integrable_const _),he,hE,
      unit_integral,sub_self]
  have hn : ∀ᵐ ω ∂μ, 0 ≤ IntegerStationary.sample F V 2 ω - twoFlavorEnergy V 2 := by
    filter_upwards [hp] with ω hw
    apply sub_nonneg.mpr
    rw [IntegerStationary.sample,le_div_iff₀ (boxVolume_pos 2),mul_comm]
    exact twoFlavor_lower hV (h.two_restriction 2 ω) (kLoss_density _ _ hw.2)
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [hp,hh] with ω hw hω
  refine ⟨restrictBox 2 (F ω),?_,hw.1⟩
  have ht := h.two_restriction 2 ω
  have heq : energy V (restrictBox 2 (F ω)) = volume 3 * twoFlavorEnergy V 2 :=
    ((div_eq_iff (boxVolume_pos 2).ne').mp (sub_eq_zero.mp hω)).trans (mul_comm _ _)
  exact (twoFlavorPatterns_iff _ _ _).mpr
    ⟨ht,(twoFlavor_eq_iff hV ht (kLoss_density _ _ hw.2)).mp heq⟩

theorem two_thirds (hV : KAdmissible V) (hd : lawDensity μ F = kDensity 2) :
    twoFlavorEnergy V 2 ≤ lawEnergy μ F V ∧
      (lawEnergy μ F V = twoFlavorEnergy V 2 ↔ TwoFlavorLawCrystals μ F V) := by
  obtain ⟨k,hk,hc⟩ := hV.2
  have hu := h.two_bound hV.1 hk.le hc
  rw [hd,sub_self,mul_zero,add_zero] at hu
  have hp := div_pos hk (by norm_num : (0:ℝ)<2)
  have hn := mul_nonneg hp.le (kLawLoss_nonneg μ F 2)
  refine ⟨by linarith only [hn,hu],?_,fun hC => (h.integer.of_two_flavor hV hC).2⟩
  intro hE
  have hz : k/2*kLawLoss μ F 2 = 0 := le_antisymm (by linarith only [hu,hE]) hn
  exact h.two_rigid hV ((mul_eq_zero.mp hz).resolve_left hp.ne') hE

theorem two_thirds_window (hs : Summable V) (hk : 0 < k) (hc : KSupports V k)
    (hu : |u-physicalCenter V (twoFlavorSlope V k 2)| < 3*k/2) :
    physicalSite V (kDensity 2) (twoFlavorEnergy V 2) - u*kDensity 2 ≤ lawPhysicalGrand μ F V u ∧
      (lawPhysicalGrand μ F V u = physicalSite V (kDensity 2) (twoFlavorEnergy V 2) -
        u*kDensity 2 ↔ TwoFlavorLawCrystals μ F V) := by
  have hV : KAdmissible V := ⟨hs,k,hk,hc⟩
  refine law_window_transfer (h.two_plateau hs hk.le hc) ⟨?_,h.integer.of_two_flavor hV⟩ hu
  exact fun ⟨hd,he⟩ => (h.two_thirds hV hd).2.mp he

end OccupationLaw
end Stripe
