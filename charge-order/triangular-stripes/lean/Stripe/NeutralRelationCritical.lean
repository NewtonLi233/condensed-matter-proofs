import Stripe.NeutralRelation
import Stripe.NeutralRelationLog
import Stripe.NeutralRelationRoot

/-!
# Exact comparison of the neutral third- and half-filled sectors

The exponent is s in Q^{-s}, corresponding to α = 2s in r^{-α}.
There is one crossing between the three canonical energy densities.
The lower half-filled energy on one side is only a comparison of
sectors. The reverse strict ordering excludes a global half-filled
grand-canonical minimizer.
-/
noncomputable section
namespace Stripe
open Real NeutralRelation

def neutralCritical : ℝ := 1 - root

theorem neutralCritical_bounds : 1/2 < neutralCritical ∧ neutralCritical < 2/3 := by
  unfold neutralCritical
  constructor <;> linarith only [root_spec.1,root_spec.2.1]

theorem neutralCritical_eq {s : ℝ} (hs : s < 1) :
    3*(4:ℝ)^(1-s)+1 = 4*(3:ℝ)^(1-s) ↔ s = neutralCritical := by
  rw [←sub_eq_zero]
  change test (1-s) = 0 ↔ s = 1-root
  rw [root_unique (sub_pos.mpr hs)]
  constructor <;> intro h <;> linarith only [h]

private theorem scaled_gap {s : ℝ} (hs : 0 < s) :
    ((3:ℝ)^(1-s)-1) * (9*neutralSymbol s π 0 - 8*kNeutralM s) =
    2 * test (1-s) * kNeutralM s := by
  unfold test
  linear_combination 3 * neutral_MK_relation hs

theorem neutral_MK_below {s : ℝ} (hs : 0 < s) (hc : s < neutralCritical) :
    9*neutralSymbol s π 0 < 8*kNeutralM s := by
  have hr : root < 1-s := by unfold neutralCritical at hc; linarith only [hc]
  have ha := Real.one_lt_rpow (by norm_num : (1:ℝ)<3) (root_pos.trans hr)
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (sub_pos.mpr ha).le
  rw [scaled_gap hs]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (test_pos hr)) (kNeutralM_neg hs)

theorem neutral_MK_equal :
    9*neutralSymbol neutralCritical π 0 = 8*kNeutralM neutralCritical := by
  have hs : 0 < neutralCritical := by linarith only [neutralCritical_bounds.1]
  have hr : 1-neutralCritical = root := by unfold neutralCritical;ring
  have he := scaled_gap hs
  rw [hr,root_spec.2.2,mul_zero,zero_mul] at he
  have ha := Real.one_lt_rpow (by norm_num : (1:ℝ)<3) root_pos
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_pos.mpr ha).ne')

theorem neutral_MK_above {s : ℝ} (hc : neutralCritical < s) :
    8*kNeutralM s < 9*neutralSymbol s π 0 := by
  have hs : 0 < s := by linarith only [neutralCritical_bounds.1,hc]
  rcases lt_trichotomy s 1 with hu|hu|hu
  · have hr : 1-s < root := by unfold neutralCritical at hc;linarith only [hc]
    have ha := Real.one_lt_rpow (by norm_num : (1:ℝ)<3) (sub_pos.mpr hu)
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (sub_pos.mpr ha).le
    rw [scaled_gap hs]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by norm_num) (test_neg (sub_pos.mpr hu) hr)) (kNeutralM_neg hs)
  · rw [hu]
    exact neutral_MK_one
  · exact NeutralRelation.above hu

theorem neutral_sector_crossing {s : ℝ} (hs : 0 < s) :
    kNeutralFloor s 1 = kNeutralFloor s 2 ∧
    (neutralFloor s (1/2) < kNeutralFloor s 1 ↔ s < neutralCritical) ∧
    (neutralFloor s (1/2) = kNeutralFloor s 1 ↔ s = neutralCritical) ∧
    (kNeutralFloor s 1 < neutralFloor s (1/2) ↔ neutralCritical < s) := by
  have hlo (h : s < neutralCritical) : neutralFloor s (1/2) < kNeutralFloor s 1 := by
    simp only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one]
    linarith only [neutral_MK_below hs h]
  have heq (h : s = neutralCritical) : neutralFloor s (1/2) = kNeutralFloor s 1 := by
    rw [h]
    simp only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one]
    linarith only [neutral_MK_equal]
  have hhi (h : neutralCritical < s) : kNeutralFloor s 1 < neutralFloor s (1/2) := by
    simp only [neutralFloor,kNeutralFloor,kDensity,Nat.cast_one]
    linarith only [neutral_MK_above h]
  refine ⟨?_,⟨?_,hlo⟩,⟨?_,heq⟩,⟨?_,hhi⟩⟩
  · simp only [kNeutralFloor,kDensity,Nat.cast_one,Nat.cast_ofNat]
    ring
  · intro h
    rcases lt_trichotomy s neutralCritical with h'|h'|h'
    · exact h'
    · exact (h.ne (heq h')).elim
    · exact (not_le_of_gt h (hhi h').le).elim
  · intro h
    rcases lt_trichotomy s neutralCritical with h'|h'|h'
    · exact ((hlo h').ne h).elim
    · exact h'
    · exact ((hhi h').ne h.symm).elim
  · intro h
    rcases lt_trichotomy s neutralCritical with h'|h'|h'
    · exact (not_le_of_gt h (hlo h').le).elim
    · exact (h.ne (heq h').symm).elim
    · exact h'

theorem neutral_no_half_above {L : ℕ} [NeZero L] (hL : 3 ∣ L) {s μ : ℝ} {f : Cell L → ℝ}
    (hc : neutralCritical < s) (hf : NeutralGrandMinimizes s μ f) : density f ≠ 1/2 :=
  neutral_half_exclusion hL (by linarith only [neutralCritical_bounds.1,hc])
    (neutral_MK_above hc) hf

theorem neutral_half_at_crossing {L : ℕ} [NeZero L] (hL : 3 ∣ L) {μ : ℝ} {f : Cell L → ℝ}
    (hf : NeutralGrandMinimizes neutralCritical μ f) (hd : density f = 1/2) :
    μ = 0 ∧ neutralEnergy neutralCritical f = kNeutralFloor neutralCritical 1 := by
  have hs : 0 < neutralCritical := by linarith only [neutralCritical_bounds.1]
  have he := neutral_sector_crossing hs
  have hl := neutral_lower hs hf.1 (Or.inr (Or.inl hd))
  rw [hd,he.2.2.1.mpr rfl] at hl
  have h (m : ℕ) (h3 : m ≤ 3) :
      neutralEnergy neutralCritical f - μ*(1/2) ≤ kNeutralFloor neutralCritical m - μ*kDensity m := by
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hf.2 g hg
    rw [hd,kNeutral_exact hg hl,kLoss_density _ _ hl] at hu
    exact hu
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [←he.1] at h2
  simp only [kDensity,Nat.cast_one,Nat.cast_ofNat] at h1 h2
  constructor <;> linarith only [hl,h1,h2]

end Stripe
