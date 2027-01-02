import Stripe.HubbardKInteger

/-!
# An additional rigidity range below the sign change

Some of the triangle penalty can absorb a negative K eigenvalue, using
only nonnegative occupations and nonnegative nearest-neighbour products.
The effective coefficient is positive exactly when the eigenvalue exceeds
−3k. At one third this gives the ordinary crystal across the sign change.
At two thirds it extends the two-flavor phase diagram to occupations with
no upper bound throughout this range.
-/
noncomputable section
namespace Stripe
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {f fp fm : Cell L → ℝ} {u k : ℝ} {m : ℕ}

def reducedK (V : Site → ℝ) (k : ℝ) : ℝ := k + twoFlavorShift V / 3

def reducedEnergy (V : Site → ℝ) (m : ℕ) : ℝ :=
  kEnergy V m + twoFlavorShift V * ((m:ℝ) - 1) * kDensity m

def reducedSlope (V : Site → ℝ) (k : ℝ) (m : ℕ) : ℝ :=
  kSlope V k m + twoFlavorShift V * (2 * (m:ℝ) - 1)

theorem reducedK_pos (hk : 0 < k) :
    0 < reducedK V k ↔ -3 * k < symbol V Kx Ky := by
  unfold reducedK twoFlavorShift
  rcases le_total (symbol V Kx Ky) 0 with h|h
  · rw [min_eq_left h]
    constructor <;> intro he <;> linarith only [he]
  · rw [min_eq_right h]
    constructor <;> intro <;> linarith only [hk,h]

theorem reducedEnergy_one (V : Site → ℝ) : reducedEnergy V 1 = kEnergy V 1 := by
  simp [reducedEnergy]

theorem reducedEnergy_two (V : Site → ℝ) : reducedEnergy V 2 = twoFlavorEnergy V 2 := by
  rw [reducedEnergy,twoFlavorEnergy,Nat.cast_ofNat]
  ring

theorem reducedK_gap (hs : Summable V) (hc : KSupports V k)
    (hf : IsOccupation f) (m : ℕ) :
    volume L * (reducedEnergy V m + reducedSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2) +
      reducedK V k / 2 * kLoss f m ≤ energy V f := by
  have hn := mul_nonneg (sub_nonneg.mpr (show twoFlavorShift V ≤ symbol V Kx Ky from
    min_le_left _ _)) hf.doublons_nonneg
  have hp := mul_nonpos_of_nonpos_of_nonneg (show twoFlavorShift V ≤ 0 from min_le_right _ _)
    hf.NN_nonneg
  have ht := congrArg (fun z => twoFlavorShift V * z) (occupation_kLoss_sum f m)
  dsimp only at ht
  have hh := hubbard_three_gap hs hc f m
  unfold reducedEnergy reducedSlope reducedK
  unfold kDensity at hh ⊢
  linarith only [hn,hp,ht,hh]

theorem reducedK_floor (hs : Summable V) (hc : KSupports V k) (hr : 0 ≤ reducedK V k)
    (hf : IsOccupation f) (m : ℕ) :
    volume L * (reducedEnergy V m + reducedSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2 + 3 * reducedK V k * |density f - kDensity m|) ≤
      energy V f := by
  have hh := mul_le_mul_of_nonneg_left (hf.kLoss_lower m) hr
  linarith only [hh,reducedK_gap hs hc hf m]

theorem reducedK_at_density (hs : Summable V) (hc : KSupports V k) (hf : IsOccupation f)
    (hd : density f = kDensity m) :
    volume L * reducedEnergy V m + reducedK V k / 2 * kLoss f m ≤ energy V f := by
  have hh := reducedK_gap hs hc hf m
  simpa only [hd,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using hh

theorem reducedK_lower (hs : Summable V) (hc : KSupports V k) (hr : 0 ≤ reducedK V k)
    (hf : IsOccupation f) (hd : density f = kDensity m) :
    volume L * reducedEnergy V m ≤ energy V f :=
  (le_add_of_nonneg_right (mul_nonneg (div_nonneg hr (by norm_num))
    (kLoss_nonneg f m))).trans (reducedK_at_density hs hc hf hd)

theorem reducedK_rigid (hs : Summable V) (hc : KSupports V k) (hr : 0 < reducedK V k)
    (hf : IsOccupation f) (hd : density f = kDensity m)
    (he : energy V f = volume L * reducedEnergy V m) : kLoss f m = 0 := by
  have hl := reducedK_at_density hs hc hf hd
  have hn : reducedK V k / 2 * kLoss f m = 0 := le_antisymm
    (by linarith only [hl,he])
    (mul_nonneg (div_nonneg hr.le (by norm_num)) (kLoss_nonneg f m))
  exact (mul_eq_zero.mp hn).resolve_left (div_pos hr (by norm_num)).ne'

theorem reducedK_charge (hs : Summable V) (hc : KSupports V k) (hr : 0 ≤ reducedK V k)
    (hp : IsOccupation fp) (hm : IsOccupation fm)
    (hdp : density fp = kDensity m + 1 / volume L)
    (hdm : density fm = kDensity m - 1 / volume L) :
    3 * reducedK V k + kGamma V k / volume L ≤ Ephys V fp + Ephys V fm -
      2 * volume L * physicalSite V (kDensity m) (reducedEnergy V m) :=
  occupation_second_diff hdp hdm (reducedK_floor hs hc hr hp m) (reducedK_floor hs hc hr hm m)

end Stripe
