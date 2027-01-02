import Stripe.NeutralRelationMellin
import Stripe.KNeutral

/-!
# A canonical comparison and an obstruction to a global half plateau

The chemical potential is taken with a compensating background adjusted
to each configuration. Canonical optimality and a local charge cusp at
one half do not ensure grand-canonical stability. The comparison uses
only exact sector energies.
-/
noncomputable section
namespace Stripe
open Real
namespace NeutralRelation

private theorem powers {s : ℝ} (hs : 1 < s) :
    4*(3:ℝ)^(1-s) - 3*(4:ℝ)^(1-s) < 1 := by
  let z := (1-s)/3
  have hz : z < 0 := by unfold z; linarith
  let u := (3:ℝ)^z
  have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have ha : u^3 = (3:ℝ)^(1-s) := by
    rw [show 1-s = z*((3:ℕ):ℝ) by unfold z; norm_num,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
  have hb : u^4 < (4:ℝ)^(1-s) := by
    have hg := Real.rpow_lt_rpow_of_neg (by norm_num : (0:ℝ)<4^(3:ℕ))
      (by norm_num : (4:ℝ)^3 < 3^4) hz
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),
      ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),mul_comm _ z,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),
      show ((3:ℕ):ℝ)*z=1-s by unfold z; norm_num; ring] at hg
    exact hg
  rw [←ha]
  have hm : 0 ≤ (1-u)^2 * (1+2*u+3*u^2) := by positivity
  linarith only [hm,hb]

theorem above {s : ℝ} (hs : 1 < s) :
    8*kNeutralM s < 9*neutralSymbol s π 0 := by
  have h0 : 0 < s := by linarith
  have ha : (3:ℝ)^(1-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hm := mul_neg_of_neg_of_pos (kNeutralM_neg h0) (sub_pos.mpr (powers hs))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
  linarith only [hm,neutral_MK_relation h0]

theorem coulomb : 9*neutralSymbol (1/2) π 0 < 8*kNeutralM (1/2) := by
  have h0 : (0:ℝ)<1/2 := by norm_num
  have h3 : 1 < √3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg 3]
  have h4 : √3 < 7/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have he := neutral_MK_relation h0
  rw [show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,
    show √4=(2:ℝ) from by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg 4]] at he
  have hm := mul_neg_of_neg_of_pos (kNeutralM_neg h0) (sub_pos.mpr h4)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h3).le
  linarith only [hm,he]

end NeutralRelation

theorem neutral_coulomb_half_below :
    neutralFloor (1/2) (1/2) < kNeutralFloor (1/2) 1 ∧
    neutralFloor (1/2) (1/2) < kNeutralFloor (1/2) 2 := by
  norm_num only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one,Nat.cast_ofNat]
  constructor <;> linarith only [NeutralRelation.coulomb]

theorem neutral_half_above {s : ℝ} (hs : 1 < s) :
    kNeutralFloor s 1 < neutralFloor s (1/2) ∧
    kNeutralFloor s 2 < neutralFloor s (1/2) := by
  norm_num only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one,Nat.cast_ofNat]
  constructor <;> linarith only [NeutralRelation.above hs]

theorem neutral_half_exclusion {L : ℕ} [NeZero L] (hL : 3 ∣ L) {s μ : ℝ} {f : Cell L → ℝ}
    (hs : 0 < s) (he : 8*kNeutralM s < 9*neutralSymbol s π 0)
    (hf : NeutralGrandMinimizes s μ f) : density f ≠ 1/2 := by
  intro hd
  have hm := neutral_lower hs hf.1 (Or.inr (Or.inl hd))
  rw [hd] at hm
  have h (m : ℕ) (h3 : m ≤ 3) :
      neutralEnergy s f - μ*(1/2) ≤ kNeutralFloor s m - μ*kDensity m := by
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hf.2 g hg
    rw [hd,kNeutral_exact hg hl,kLoss_density _ _ hl] at hu
    exact hu
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one,Nat.cast_ofNat] at h1 h2 hm
  linarith only [hm,h1,h2,he]

/-- In the summable range the neutral half-filled canonical minimizers
cannot globally minimize any grand potential on a common period. -/
theorem neutral_grand_not_half {L : ℕ} [NeZero L] (hL : 3 ∣ L) {s μ : ℝ} {f : Cell L → ℝ}
    (hs : 1 < s) (hf : NeutralGrandMinimizes s μ f) : density f ≠ 1/2 :=
  neutral_half_exclusion hL (by linarith) (NeutralRelation.above hs) hf

end Stripe
