import Stripe.LocalGrandAux
import Stripe.Gap

/-!
# Stability against arbitrary finite particle additions and removals

Use the finite-volume particle-number cusp before taking the infinite
period limit. The quadratic term has a nonnegative coefficient. The
defect term survives with its full size, including at both ends of
the guaranteed chemical-potential window.
-/
noncomputable section
namespace Stripe
open Filter Topology Local

variable {A : Motif} {d V : Site → ℝ} {a b μ : ℝ}

theorem local_plateau (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hd : Local.Edit A d) :
    gapSlope V a b A.card * charge d + 2 * gapDelta a b * |charge d| +
      b/4 * totalDefect A d ≤ deltaEnergy V A d := by
  refine ge_of_tendsto (hd.energy_limit hs) ?_
  filter_upwards [hd.eventually_binary,hd.defect_eventually] with n hn he
  have hp := finite_plateau hs ha hb hc hn h1 h3
  have hz := mul_nonneg (volume_pos (size n)).le (mul_nonneg (gamma_nonneg hc)
    (sq_nonneg (density (hd.copied n) - refDensity A.card)))
  rw [he] at hp
  rw [baseline_energy hs hm,← hd.abs_charge_copies n,← hd.charge_copies n]
  linarith only [hp,hz]

theorem local_grand_bound (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (hd : Local.Edit A d) (μ : ℝ) :
    (2 * gapDelta a b - |μ - gapSlope V a b A.card|) * |charge d| +
      b/4 * totalDefect A d ≤ grandChange V A d μ := by
  have he := local_plateau h1 h3 hs hm ha hb hc hd
  have hh := le_abs_self ((μ - gapSlope V a b A.card) * charge d)
  rw [abs_mul] at hh
  unfold grandChange
  linarith only [hh,he]

/-- Positive total cost even at the closed interval's endpoints.
For a physical half-weighted interaction, halve both μ and the gap. -/
theorem local_grand_stability (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (ha : 0 < a) (hb : 0 < b)
    (hc : Supports V a b) (hd : Local.Edit A d) (hne : d ≠ 0)
    (hμ : |μ - gapSlope V a b A.card| ≤ 2 * gapDelta a b) :
    6 ≤ totalDefect A d ∧ b/4 * totalDefect A d ≤ grandChange V A d μ ∧
    3*b/2 ≤ grandChange V A d μ ∧ 0 < grandChange V A d μ := by
  have hf := hd.defect_floor hne
  have he := local_grand_bound h1 h3 hs hm ha.le hb.le hc hd μ
  have h := (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hμ)
    (abs_nonneg (charge d)))).trans he
  have hg : 3*b/2 ≤ grandChange V A d μ := by
    linarith only [h,mul_le_mul_of_nonneg_left hf hb.le]
  exact ⟨hf,h,hg,lt_of_lt_of_le (by positivity) hg⟩

theorem exists_local_grand_window (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (hc : Certificate V) :
    ∃ μ₀ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ μ : ℝ, |μ-μ₀| ≤ r →
      ∀ d : Site → ℝ, Local.Edit A d → d ≠ 0 → c ≤ grandChange V A d μ := by
  obtain ⟨a,b,ha,hb,h⟩ := hc
  refine ⟨gapSlope V a b A.card,2 * gapDelta a b,3*b/2,
    mul_pos (by norm_num) (gapDelta_pos ha hb),by positivity,?_⟩
  exact fun _ hμ _ hd hne => (local_grand_stability h1 h3 hs hm ha hb h hd hne hμ).2.2.1

end Stripe
