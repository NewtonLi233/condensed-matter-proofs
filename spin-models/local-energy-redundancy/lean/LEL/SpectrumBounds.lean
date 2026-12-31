import LEL.PairWitnessCriterion

/-!
# Possible growth exponents

Rates are parameterized in bits per cluster site. The logarithm in logRate
is natural, so the analytic limit is the rate in bits times log 2.
-/
noncomputable section
namespace LEL
open Finset Filter Topology

def HasRate (S : ℕ → Patch) (G : Finset Sym) (ρ : ℝ) : Prop :=
  Tendsto (fun i => logRate (S i) G) atTop (𝓝 (ρ * Real.log 2))

def Exhaustion (S : ℕ → Patch) : Prop :=
  Monotone S ∧ (∀ p : Site, ∃ i, p ∈ S i) ∧ Tendsto (fun i => (S i).card) atTop atTop

def JointRate (S : ℕ → Patch) (ρ : ℝ) : Prop :=
  Exhaustion S ∧ (∀ i, Stable (S i) dSix) ∧ HasRate S cSix ρ ∧ HasRate S dSix ρ

theorem pairMaxOverlap_le (S : Patch) (G : Finset Sym) :
    pairMaxOverlap S G ≤ S.card := by
  apply Finset.sup_le
  intro v _
  exact card_filter_le _ _

theorem possible_rate {S : ℕ → Patch} {G : Finset Sym} {ρ : ℝ}
    (hz : Tendsto (fun i => (S i).card) atTop atTop)
    (hg : ∀ᶠ i in atTop, PointGroup (S i) G) (hr : HasRate S G ρ) :
    0 ≤ ρ ∧ ρ ≤ 1 := by
  have h := (pair_overlap_rate_iff hz hg ρ).mp hr
  constructor
  · exact ge_of_tendsto h (Eventually.of_forall fun _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · apply le_of_tendsto h
    filter_upwards [hz.eventually_gt_atTop 0] with i hi
    rw [div_le_iff₀ (Nat.cast_pos.mpr hi),one_mul]
    exact Nat.cast_le.mpr (pairMaxOverlap_le _ _)

theorem possible_connected_rate {S : ℕ → Patch} {G : Finset Sym} {ρ : ℝ}
    (hz : Tendsto (fun i => (S i).card) atTop atTop)
    (hc : cSix ⊆ G) (hg : ∀ᶠ i in atTop, PointGroup (S i) G ∧ ConnectedPatch (S i))
    (hr : HasRate S G ρ) : 1/3 ≤ ρ ∧ ρ ≤ 1 := by
  refine ⟨?_, (possible_rate hz (hg.mono (fun _ h => h.1)) hr).2⟩
  by_contra! hlo
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hgap := mul_lt_mul_of_pos_right hlo hp
  rw [one_div,inv_mul_eq_div] at hgap
  obtain ⟨a,ha,hb⟩ := exists_between hgap
  unfold HasRate at hr
  obtain ⟨_,hlt,hgt⟩ := ((hr.eventually_lt_const ha).and
    (rotational_connected_log_eventually hz hc hg hb)).exists
  exact lt_asymm hlt hgt

theorem exhaustive_core {S : ℕ → Patch} (hmono : Monotone S)
    (hc : ∀ i, hex i ⊆ S i) : Exhaustion S := by
  refine ⟨hmono,?_,?_⟩
  · intro x
    refine ⟨x.1.natAbs+x.2.natAbs,hc _ ?_⟩
    simp only [hex_mem_bounds]
    omega
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    apply Eventually.of_forall
    intro i
    refine le_trans ?_ (card_le_card (hc i))
    change i ≤ _
    rw [hex_card, Nat.mul_add, Nat.mul_one]
    omega

end LEL
