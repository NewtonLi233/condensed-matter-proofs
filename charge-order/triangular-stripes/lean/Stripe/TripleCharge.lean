import Stripe.TriplePair
import Stripe.TripleChargeBase

/-!
# Positive atomic plateaux at every certified Gaussian width

The constant mode contributes nonnegative curvature. After choosing the
integer offset in the iterated triangle field, the remaining terms pay
for changes in density, two-step defects, and ordered on-site pairs.
Depth one coincides with the ordinary M-point support certificate.
-/
noncomputable section
namespace Stripe
open Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ}
variable {m n : ℕ} {q : ℤ} {s a b k : ℝ}

def tripleSlope (V : Site → ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  2 * symbol V 0 0 * refDensity m + symbol V π 0 * s * 3^n * (1 - 2 * refDensity m)

def tripleWidth (V : Site → ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  min (symbol V π 0 / 3) (b / 2 / pairDrift n)

theorem tripleWidth_pos (n : ℕ) (hb : 0 < b) (he : 0 < symbol V π 0) :
    0 < tripleWidth V n b :=
  lt_min (div_pos he (by norm_num)) (div_pos (div_pos hb (by norm_num)) (pairDrift_pos n))

theorem TripleSupport.gamma (hc : TripleSupport V n b) :
    0 ≤ symbol V 0 0 - symbol V π 0 * ((3:ℝ)^n)^2 := by
  have hh := hc 0 0
  have hx : nn 0 0 + 3 = 9 := by norm_num [nn]
  have hd : defect 0 0 = 0 := by norm_num [defect]
  rw [hx,hd,mul_zero,add_zero] at hh
  rw [sub_nonneg,← pow_mul,Nat.mul_comm,pow_mul,show (3:ℝ)^2 = 9 by norm_num]
  exact hh

theorem TripleOffset.gap_bound (h : TripleOffset m n q s) (hc : TripleSupport V n b)
    (hs : Summable V) (f : Cell L → ℝ) :
    volume L * (refEnergy V m + tripleSlope V m n s * (Stripe.density f - refDensity m)) +
      symbol V π 0 * doublons (recentered f n q s) + b / 2 * defects f ≤ energy V f := by
  have hh := triIter_fourier_bound hs hc f
  rw [h.variance_formula] at hh
  have hx := mul_nonneg (volume_pos L).le (mul_nonneg hc.gamma
    (sq_nonneg (Stripe.density f - refDensity m)))
  unfold refEnergy tripleSlope
  linarith only [hh,hx]

theorem TripleOffset.plateau (h : TripleOffset m n q s) (hb : 0 < b)
    (hc : TripleSupport V n b) (he : 0 < symbol V π 0) (hs : Summable V)
    (hn : 2 ≤ n) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    AtomicPlateau V (refDensity m) (refEnergy V m) (tripleSlope V m n s) (tripleWidth V n b) := by
  intro L _ f hf
  have hw := tripleWidth_pos n hb he
  have hp := mul_le_mul_of_nonneg_left (h.penalty h1 h3 hn hf) hw.le
  have h₁ : tripleWidth V n b * 3 ≤ symbol V π 0 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp (min_le_left _ _)
  have h₂ : tripleWidth V n b * pairDrift n ≤ b / 2 :=
    (le_div_iff₀ (pairDrift_pos n)).mp (min_le_right _ _)
  have hx := mul_le_mul_of_nonneg_right h₁ (h.doublons_nonneg hf)
  have hd := mul_le_mul_of_nonneg_right h₂ (defects_nonneg f)
  linarith only [h.gap_bound hc hs f,hp,hx,hd]

def hubbardWidth (V : Site → ℝ) (a b : ℝ) : ℝ :=
  min (2 * gapDelta a b) (min (b / 4) (hubbardFourCost V a b))

theorem hubbardWidth_pos (ha : 0 < a) (hb : 0 < b) (he : 0 < hubbardFourCost V a b) :
    0 < hubbardWidth V a b :=
  lt_min (mul_pos (by norm_num) (gapDelta_pos ha hb)) (lt_min (div_pos hb (by norm_num)) he)

theorem hubbard_atomic_plateau (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (m : ℕ) :
    AtomicPlateau V (refDensity m) (refEnergy V m) (gapSlope V a b m) (hubbardWidth V a b) := by
  intro L _ f hf
  have h₁ : hubbardWidth V a b ≤ 2 * gapDelta a b := min_le_left _ _
  have h₂ : hubbardWidth V a b ≤ b / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : hubbardWidth V a b ≤ hubbardFourCost V a b :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (volume_pos L).le
    (abs_nonneg (density f - refDensity m)))
  have hd := mul_le_mul_of_nonneg_right h₂ (defects_nonneg f)
  have hx := mul_le_mul_of_nonneg_right h₃ hf.doublons_nonneg
  have hg := mul_nonneg (volume_pos L).le (mul_nonneg (gamma_nonneg hc)
    (sq_nonneg (density f - refDensity m)))
  have hh := hubbard_four_plateau hs ha hb hc hf m
  unfold plateauFloor at hh
  linarith only [hp,hd,hx,hg,hh]

theorem hubbard_gaps (hs : Summable V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 < hubbardFourCost V a b) : QuarterGaps V :=
  fun m _ _ => ⟨_,_,hubbardWidth_pos ha hb he,hubbard_atomic_plateau hs ha.le hb.le hc m⟩

theorem corner_gaps (hK : KAdmissible V) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 < cornerFloor V a b) : QuarterGaps V := by
  obtain ⟨hs,k,hk,hK⟩ := hK
  have hr := hubbardReserve_pos hb he
  have ht := hc.trade (show hubbardReserve V a b ≤ b from min_le_left _ _)
  have ha := hr.trans (tradedSlope_delta hc hK hk hr.le)
  have hp := (div_pos he (by norm_num : (0:ℝ) < 2)).trans_le
    (hubbardReserve_bound hc hK hk hb he)
  exact hubbard_gaps hs ha hr ht hp

theorem triple_gaps (hb : 0 < b) (hc : TripleSupport V n b)
    (he : 0 < symbol V π 0) (hs : Summable V) (hn : 0 < n) : QuarterGaps V := by
  by_cases hn' : n = 1
  · subst n
    have hm : Supports V (symbol V π 0) b := by
      intro x y
      have hh := hc x y
      rw [pow_one] at hh
      linarith only [hh]
    have hp : 0 < hubbardFourCost V (symbol V π 0) b := by
      rw [hubbardFourCost,sub_self,zero_add]
      exact gapDelta_pos he hb
    exact hubbard_gaps hs he hb hm hp
  · intro m h1 h3
    obtain ⟨q,s,hq⟩ := tripleOffset_exists m n
    exact ⟨_,_,tripleWidth_pos n hb he,hq.plateau hb hc he hs (by omega) h1 h3⟩

theorem k_atomic_plateau (hs : Summable V) (hk : 0 ≤ k) (hc : KSupports V k) (m : ℕ) :
    KAtomicPlateau V m (kSlope V k m) (min (k / 4) (symbol V Kx Ky)) := by
  intro L _ f hf
  have hw := min_le_left (k/4) (symbol V Kx Ky)
  have hp := mul_le_mul_of_nonneg_right hw
    (add_nonneg (mul_nonneg (volume_pos L).le (abs_nonneg (density f - kDensity m)))
      (kLoss_nonneg f m))
  have hx := mul_le_mul_of_nonneg_right (min_le_right (k/4) (symbol V Kx Ky)) hf.doublons_nonneg
  have hh := mul_le_mul_of_nonneg_left (hf.kLoss_lower m) hk
  have hn := mul_nonneg hk (kLoss_nonneg f m)
  have hg := mul_nonneg (volume_pos L).le (mul_nonneg (kGamma_nonneg hc)
    (sq_nonneg (density f - kDensity m)))
  linarith only [hp,hx,hh,hn,hg,hubbard_three_gap hs hc f m]

theorem third_gaps (hK : KAdmissible V) (he : 0 < symbol V Kx Ky) : ThirdGaps V := by
  obtain ⟨hs,k,hk,hc⟩ := hK
  exact fun m _ _ => ⟨_,_,lt_min (div_pos hk (by norm_num)) he,k_atomic_plateau hs hk.le hc m⟩

end Stripe
