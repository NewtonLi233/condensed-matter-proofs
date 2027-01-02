import Stripe.NeutralMinima
import Stripe.NeutralGap
import Stripe.NeutralCompatibility

/-!
# All neutral inverse powers

At every even period the complete canonical ground states have already
been identified. The theorem below gives a strictly positive asymptotic
charge-gap lower bound uniform over all sequences of doped configurations.
The local chemical-potential statement is not a global minimization
claim when the compensating background changes with the density.
-/
noncomputable section
namespace Stripe

theorem neutral_charge_asymptotic {s : ℝ} (hs : 0 < s) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L : ℕ, ∀ [NeZero L], N ≤ L →
    ∀ p n : Cell L → ℝ, IsBinary p → IsBinary n →
      density p = refDensity m + 1/volume L →
      density n = refDensity m - 1/volume L →
      2*neutralDelta s - ε ≤ volume L * (neutralEnergy s p + neutralEnergy s n -
        2*neutralFloor s (refDensity m)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*|neutralCurvature s| / ε)
  refine ⟨N,?_⟩
  intro L _ hL p n hp hn hpd hnd
  have hv : (N:ℝ) ≤ volume L := by
    rw [volume_eq]
    exact le_trans (Nat.cast_le.mpr hL) (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L)
  refine le_trans ?_ (neutral_charge_gap hs h1 h3 hp hn hpd hnd)
  have hh := (div_lt_iff₀ hε).mp hN
  have hi : -ε ≤ 2*neutralCurvature s / volume L := by
    rw [le_div_iff₀ (volume_pos L)]
    linarith only [hh,mul_le_mul_of_nonneg_right hv hε.le,neg_le_abs (neutralCurvature s)]
  linarith only [hi]

end Stripe

