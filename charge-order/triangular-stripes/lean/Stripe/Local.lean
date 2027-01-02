import Stripe.LocalLimit

/-!
# Strict stability against every finite particle-conserving change

The excess energy is an honest total change, not a density or a
difference of divergent total energies. We keep the ordered-pair convention.
The penalty per squared double-step defect is b/2. Every nonzero finite
neutral change creates at least twelve such defects.
-/
noncomputable section
namespace Stripe
open Filter Topology

variable {A : Motif} {d : Site → ℝ} {V : Site → ℝ} {a b : ℝ}

theorem Local.Edit.excess (hd : Local.Edit A d) (hzero : (∑' p, d p) = 0)
    (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (ha : 0 ≤ a) (hc : Supports V a b) :
    b/2 * Local.totalDefect A d ≤ Local.deltaEnergy V A d := by
  refine ge_of_tendsto (hd.energy_limit hs) ?_
  filter_upwards [hd.eventually_binary,hd.defect_eventually] with n hn he
  have hp : commensurate (density (hd.copied n)) := by
    rw [hd.density_eq hzero,Local.baseline_density]
    exact quarter_commensurate h1 h3
  have hu := energy_excess hs ha hc hm hn hp (Local.baseline_binary A n)
    (Local.baseline_period A n) (hd.density_eq hzero n).symm
  rw [he] at hu
  exact le_sub_iff_add_le'.mpr hu

/-- The same spectral margin controls all finite edits, independently of their size. -/
theorem local_stability (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (ha : 0 ≤ a) (hb : 0 < b) (hc : Supports V a b)
    (hd : Local.Edit A d) (hzero : (∑' p, d p) = 0) (hne : d ≠ 0) :
    12 ≤ Local.totalDefect A d ∧
    b/2 * Local.totalDefect A d ≤ Local.deltaEnergy V A d ∧
    6*b ≤ Local.deltaEnergy V A d ∧
    0 < Local.deltaEnergy V A d := by
  have h := hd.total_lower hzero hne
  have e := hd.excess hzero h1 h3 hs hm ha hc
  have g : 6*b ≤ Local.deltaEnergy V A d := by
    linarith only [mul_le_mul_of_nonneg_left h hb.le,e]
  exact ⟨h,e,g,lt_of_lt_of_le (by positivity) g⟩

theorem local_strict (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3)
    (hs : Summable V) (hm : equalM V) (hc : Certificate V)
    (hd : Local.Edit A d) (hzero : (∑' p, d p) = 0) (hne : d ≠ 0) :
    0 < Local.deltaEnergy V A d := by
  obtain ⟨a,b,ha,hb,h⟩ := hc
  exact (local_stability h1 h3 hs hm ha.le hb h hd hzero hne).2.2.2

end Stripe
