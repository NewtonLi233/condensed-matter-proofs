import Stripe.HubbardFourGap
import Stripe.HubbardTwoFlavor

/-!
# Four-site crystals with unrestricted integer occupations

The same finite-cell classification and positive physical charge bound
hold with finite on-site repulsion, provided the ordered-pair penalty is
positive. At one quarter, a block of population one excludes double
occupancy even when its stronger pair penalty vanishes.
-/
noncomputable section
namespace Stripe
open Finset
variable {L : ℕ} [NeZero L] {f fp fm : Cell L → ℝ} {V : Site → ℝ}
variable {a b u : ℝ} {m : ℕ}

theorem occupation_four_attains (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hf : f ∈ candidates hL m) :
    IsOccupation f ∧ density f = refDensity m ∧ energy V f = volume L * refEnergy V m := by
  obtain ⟨hb,hd,hp⟩ := (candidates_iff hL m f).mp hf
  exact ⟨hb.occupation,hd,by rw [energy_periodTwo hs hm hb hp,hd]; rfl⟩

theorem occupation_four_exists (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (h4 : m ≤ 4) :
    ∃ q : Cell L → ℝ, IsOccupation q ∧ density q = refDensity m ∧
      energy V q = volume L * refEnergy V m := by
  obtain ⟨q,hq⟩ := candidates_nonempty hL h4
  exact ⟨q,occupation_four_attains hL hs hm hq⟩

theorem hubbard_four_floor (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (he : 0 ≤ hubbardFourCost V a b) (hf : IsOccupation f) (m : ℕ) :
    volume L * plateauFloor V a b m (density f) ≤ energy V f := by
  have hd := mul_nonneg (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4)) (defects_nonneg f)
  have hp := mul_nonneg he hf.doublons_nonneg
  linarith only [hd,hp,hubbard_four_plateau hs ha hb hc hf m]

theorem hubbard_four_rigid (hs : Summable V) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 < hubbardFourCost V a b)
    (hf : IsOccupation f) (hd : density f = refDensity m)
    (hE : energy V f = volume L * refEnergy V m) : IsBinary f ∧ periodTwo f := by
  have hh := hubbard_four_plateau hs ha hb.le hc hf m
  rw [hd,plateau_center,hE] at hh
  have hb' := div_pos hb (by norm_num : (0:ℝ) < 4)
  have hp := mul_nonneg he.le hf.doublons_nonneg
  have hn := mul_nonneg hb'.le (defects_nonneg f)
  have hx : hubbardFourCost V a b * doublons f = 0 :=
    le_antisymm (by linarith only [hh,hn]) hp
  have hy : b / 4 * defects f = 0 := le_antisymm (by linarith only [hh,hp]) hn
  exact ⟨hf.doublons_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left he.ne'),
    (defects_zero_iff f).mp ((mul_eq_zero.mp hy).resolve_left hb'.ne')⟩

theorem hubbard_four_minimizes_iff (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : Supports V a b) (he : 0 < hubbardFourCost V a b)
    (h4 : m ≤ 4) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (refDensity m) f ↔ f ∈ candidates hL m := by
  have hl (q : Cell L → ℝ) (hq : IsOccupation q) (hd : density q = refDensity m) :
      volume L * refEnergy V m ≤ energy V q := by
    simpa only [hd,plateau_center] using hubbard_four_floor hs ha hb.le hc he.le hq m
  rw [occupation_minimizes_at hl (occupation_four_exists hL hs hm h4)]
  constructor
  · rintro ⟨hf,hd,hE⟩
    obtain ⟨hb',hp⟩ := hubbard_four_rigid hs ha hb hc he hf hd hE
    exact (candidates_iff hL m f).mpr ⟨hb',hd,hp⟩
  · exact occupation_four_attains hL hs hm

theorem hubbard_four_grand_iff (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b) (he : 0 < hubbardFourCost V a b)
    (h4 : m ≤ 4) (hu : |u - physicalCenter V (gapSlope V a b m)| < gapDelta a b)
    (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ candidates hL m := by
  have hh (q : Cell L → ℝ) (hq : IsOccupation q) :=
    hubbard_four_floor hs ha.le hb.le hc he.le hq m
  unfold plateauFloor at hh
  have ht : |u - physicalCenter V (gapSlope V a b m)| < 2 * gapDelta a b / 2 :=
    by linarith only [hu]
  rw [occupation_grand_classify hh (gamma_nonneg hc) ht (occupation_four_exists hL hs hm h4)]
  exact hubbard_four_minimizes_iff hL hs hm ha.le hb hc he h4 f

theorem hubbard_charge_four (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (he : 0 ≤ hubbardFourCost V a b)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = refDensity m + 1 / volume L)
    (hdm : density fm = refDensity m - 1 / volume L) :
    2 * gapDelta a b + gamma V a / volume L ≤
      Ephys V fp + Ephys V fm - 2 * volume L * physicalSite V (refDensity m) (refEnergy V m) :=
  occupation_second_diff (c := gapSlope V a b m) hdp hdm
    (hubbard_four_floor hs ha hb hc he hp m) (hubbard_four_floor hs ha hb hc he hm m)

theorem IsOccupation.single_block (hf : IsOccupation f) (hl : blockLoss f 1 = 0) :
    IsBinary f := by
  rw [blockLoss,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hl
  intro x
  have hx := hl x (mem_univ _)
  rw [sq_eq_zero_iff,sub_eq_zero,blockCount,Nat.cast_one] at hx
  have ht : f x ≤ 1 := by
    linarith only [hx,hf.nonneg (x+(1,0)),hf.nonneg (x+(0,1)),hf.nonneg (x+(1,1))]
  obtain ⟨n,hn⟩ := hf x
  rw [hn] at ht ⊢
  have hn' : n ≤ 1 := by exact_mod_cast ht
  have : n = 0 ∨ n = 1 := by omega
  exact_mod_cast this

theorem singleQuarter_floor (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (he : 0 ≤ singleQuarterCost V a b) (hf : IsOccupation f) :
    volume L * plateauFloor V a b 1 (density f) ≤ energy V f := by
  have hd := mul_nonneg (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4)) (defects_nonneg f)
  have hp := mul_nonneg he hf.doublons_nonneg
  linarith only [hd,hp,singleQuarter_plateau hs ha hb hc hf]

theorem singleQuarter_rigid (hs : Summable V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 ≤ singleQuarterCost V a b)
    (hf : IsOccupation f) (hd : density f = refDensity 1)
    (hE : energy V f = volume L * refEnergy V 1) : IsBinary f ∧ periodTwo f := by
  have hh := singleQuarter_gap hs ha.le hb.le hc hf
  rw [hd,hE,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_zero,add_zero] at hh
  have ha' := div_pos (gapDelta_pos ha hb) (by norm_num : (0:ℝ) < 2)
  have hb' := div_pos hb (by norm_num : (0:ℝ) < 4)
  have hp := mul_nonneg he hf.doublons_nonneg
  have hn := mul_nonneg hb'.le (defects_nonneg f)
  have hl := mul_nonneg ha'.le (blockLoss_nonneg f 1)
  have hx : gapDelta a b / 2 * blockLoss f 1 = 0 :=
    le_antisymm (by linarith only [hh,hn,hp]) hl
  have hy : b / 4 * defects f = 0 := le_antisymm (by linarith only [hh,hp,hl]) hn
  exact ⟨hf.single_block ((mul_eq_zero.mp hx).resolve_left ha'.ne'),
    (defects_zero_iff f).mp ((mul_eq_zero.mp hy).resolve_left hb'.ne')⟩

theorem singleQuarter_minimizes_iff (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b) (he : 0 ≤ singleQuarterCost V a b)
    (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (refDensity 1) f ↔ f ∈ candidates hL 1 := by
  have hl (q : Cell L → ℝ) (hq : IsOccupation q) (hd : density q = refDensity 1) :
      volume L * refEnergy V 1 ≤ energy V q := by
    simpa only [hd,plateau_center] using singleQuarter_floor hs ha.le hb.le hc he hq
  rw [occupation_minimizes_at hl (occupation_four_exists hL hs hm (by decide : 1 ≤ 4))]
  constructor
  · rintro ⟨hf,hd,hE⟩
    obtain ⟨hb',hp⟩ := singleQuarter_rigid hs ha hb hc he hf hd hE
    exact (candidates_iff hL 1 f).mpr ⟨hb',hd,hp⟩
  · exact occupation_four_attains hL hs hm

end Stripe
