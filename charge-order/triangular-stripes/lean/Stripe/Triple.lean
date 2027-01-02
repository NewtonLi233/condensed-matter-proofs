import Stripe.TripleBound
import Stripe.Hubbard

/-!
# Five integer charge orders from a power of the triangle multiplier

The depth can depend on the interaction. The common fixed-density
inequality and equality criterion can be integrated even when the
supporting polynomials differ throughout the mixture.
-/
noncomputable section
namespace Stripe
open Real
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {a b : ℝ} {m n : ℕ}

def FullQuarters (V : Site → ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {m : ℕ} {f : Cell L → ℝ}, 1 ≤ m → m ≤ 3 → IsOccupation f →
    density f = refDensity m → volume L * refEnergy V m ≤ energy V f ∧
      (energy V f = volume L * refEnergy V m ↔ IsBinary f ∧ periodTwo f)

theorem triple_quarters (hs : Summable V) (hm : equalM V) (hb : 0 < b)
    (hc : TripleSupport V n b) (he : 0 < symbol V π 0) : FullQuarters V := by
  intro L _ m f _ _ hf hd
  have hn := mul_nonneg (div_nonneg hb.le (by norm_num : (0:ℝ) ≤ 2)) (defects_nonneg f)
  refine ⟨(le_add_of_nonneg_right hn).trans (triple_bound hs hc he.le hf hd),
    triple_rigid hs hm hb hc he hf hd,?_⟩
  rintro ⟨hb',hp⟩
  rw [energy_periodTwo hs hm hb' hp,hd]
  rfl

theorem hubbard_quarters (hs : Summable V) (hm : equalM V) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 < hubbardFourCost V a b) : FullQuarters V := by
  intro L _ m f _ _ hf hd
  have hn := hubbard_four_floor hs ha hb.le hc he.le hf m
  rw [hd,plateau_center] at hn
  refine ⟨hn,hubbard_four_rigid hs ha hb hc he hf hd,?_⟩
  rintro ⟨hb',hp⟩
  rw [energy_periodTwo hs hm hb' hp,hd]
  rfl

theorem corner_quarters (hK : KAdmissible V) (hm : equalM V) (hb : 0 < b)
    (hc : Supports V a b) (he : 0 < cornerFloor V a b) : FullQuarters V := by
  obtain ⟨hs,k,hk,hK⟩ := hK
  have hr := hubbardReserve_pos hb he
  have ht := hc.trade (show hubbardReserve V a b ≤ b from min_le_left _ _)
  have ha := hr.trans (tradedSlope_delta hc hK hk hr.le)
  have hp := (div_pos he (by norm_num : (0:ℝ) < 2)).trans_le
    (hubbardReserve_bound hc hK hk hb he)
  intro L _ m f h1 h3 hf hd
  exact hubbard_quarters hs hm ha.le hr ht hp h1 h3 hf hd

theorem TripleSupport.corner_pos (hc : TripleSupport V n b)
    (hb : 0 < b) (he : 0 ≤ symbol V π 0) : 0 < symbol V Kx Ky := by
  have h := hc Kx Ky
  rw [K.corner_nn,neg_add_cancel,corner_defect] at h
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg he (pow_nonneg le_rfl n))
    (mul_pos hb (by norm_num))) h

theorem FullQuarters.minimizes_iff (h : FullQuarters V)
    (hL : 2 ∣ L) (h1 : 1 ≤ m) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (refDensity m) f ↔ f ∈ candidates hL m := by
  obtain ⟨q,hq⟩ := candidates_nonempty hL (show m ≤ 4 by omega)
  obtain ⟨hb,hd,hp⟩ := (candidates_iff hL m q).mp hq
  have hq' := (h h1 h3 hb.occupation hd).2.mpr ⟨hb,hp⟩
  rw [occupation_minimizes_at (fun _ hf hd => (h h1 h3 hf hd).1)
    ⟨q,hb.occupation,hd,hq'⟩,candidates_iff]
  constructor
  · rintro ⟨hf,hd',he⟩
    obtain ⟨hb',hp'⟩ := (h h1 h3 hf hd').2.mp he
    exact ⟨hb',hd',hp'⟩
  · rintro ⟨hf,hd',hp'⟩
    exact ⟨hf.occupation,hd',(h h1 h3 hf.occupation hd').2.mpr ⟨hf,hp'⟩⟩

theorem FullQuarters.five (h : FullQuarters V)
    (hK : KAdmissible V) (hk : 0 < symbol V Kx Ky) : HubbardFive V := by
  apply hubbard_five_of_quarters hK hk
  intro L _ hL m h1 h3
  exact h.minimizes_iff hL h1 h3

theorem triple_minimizes_iff (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V) (hb : 0 < b)
    (hc : TripleSupport V n b) (he : 0 < symbol V π 0) (h4 : m ≤ 4) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (refDensity m) f ↔ f ∈ candidates hL m := by
  have hl (q : Cell L → ℝ) (hq : IsOccupation q) (hd : density q = refDensity m) :
      volume L * refEnergy V m ≤ energy V q :=
    (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hb.le (by norm_num)) (defects_nonneg q))).trans
        (triple_bound hs hc he.le hq hd)
  rw [occupation_minimizes_at hl (occupation_four_exists hL hs hm h4)]
  constructor
  · rintro ⟨hf,hd,hE⟩
    obtain ⟨hb',hp⟩ := triple_rigid hs hm hb hc he hf hd hE
    exact (candidates_iff hL m f).mpr ⟨hb',hd,hp⟩
  · exact occupation_four_attains hL hs hm

theorem triple_five (hK : KAdmissible V) (hm : equalM V) (hb : 0 < b)
    (hc : TripleSupport V n b) (he : 0 < symbol V π 0) : HubbardFive V :=
  FullQuarters.five (triple_quarters hK.1 hm hb hc he) hK (hc.corner_pos hb he.le)

end Stripe
