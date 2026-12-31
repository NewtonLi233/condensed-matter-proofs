import LEL.ExponentFull

/-!
# Connected and sparse cluster families

Connected patches containing the first shell have a uniform positive
lower exponent. In contrast, the nested, point-symmetric and exhaustive
sequence `thin` has zero exponent. This distinction is visible directly
in its translation boundary.
-/

noncomputable section
namespace LEL
open Filter Topology Finset RateBounds

theorem thin_card_tendsto : Tendsto (fun r => (thin r).card) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro r
  have h := thin_large r
  have hr := Nat.le_self_pow (by decide : 4 ≠ 0) r
  change r ≤ (thin r).card
  omega

private theorem thin_exponent_small (r : ℕ) (hr : 2 ≤ r) :
    (4 + 2 * (3*r*(r+1)+1)) * r ≤ (thin r).card := by
  refine le_trans ?_ (thin_large r)
  have h1 := Nat.mul_le_mul_right r hr
  have h2 := Nat.mul_le_mul_right (r*r) hr
  have h3 := Nat.mul_le_mul_right (r*r*r) hr
  simp only [pow_succ, pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    Nat.mul_assoc] at h1 h2 h3 ⊢
  omega

private theorem thin_exponent_limit :
    Tendsto (fun r : ℕ => ((4 + 2 * (3*r*(r+1)+1) : ℕ) : ℝ) / (thin r).card)
      atTop (𝓝 0) := by
  have hzero := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall (fun r => by positivity)) ?_ hzero
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  have hz : 0 < (thin r).card := (Nat.succ_pos _).trans_le (thin_large r)
  change _ ≤ (r : ℝ)⁻¹
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast thin_exponent_small r hr

/-- Even a varying nonzero translation has asymptotically zero overlap
    on this exhaustive sequence. -/
theorem thin_overlap_zero (v : ℕ → Site) (hv : ∀ᶠ r in atTop, v r ≠ 0) :
    Tendsto (fun r => ((overlap (thin r) (v r)).card : ℝ) / (thin r).card)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ thin_exponent_limit
  filter_upwards [hv] with r hr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine (overlap_union (sparse (r^4)) (hex r) (v r)).trans ?_
  rw [hex_card]
  exact Nat.add_le_add_right (sparse_shift_le _ _ hr) _

/-- Equivalently, the relative one-sided boundary approaches one. -/
theorem thin_boundary_one (v : Site) (hv : v ≠ 0) :
    Tendsto (fun r => ((shift (thin r) v \ thin r).card : ℝ) / (thin r).card)
      atTop (𝓝 1) := by
  have h := (card_ratio_one thin_card_tendsto).sub
    (thin_overlap_zero (fun _ => v) (Eventually.of_forall fun _ => hv))
  rw [sub_zero] at h
  refine h.congr ?_
  intro r
  have hm : (overlap (thin r) v).card ≤ (thin r).card := card_filter_le _ _
  rw [overlap_miss_card, Nat.cast_sub hm, sub_div]

/-- Symmetry, nesting and the inclusion of every fixed neighbourhood
    do not force a positive growth exponent. -/
theorem thin_log_rate (G : Finset Sym) :
    Tendsto (fun r => logRate (thin r) G) atTop (𝓝 0) :=
  log_rate_zero thin_card_tendsto thin_exponent_limit
    (Eventually.of_forall fun r => thin_bound r G)

theorem sparse_log_rate (G : Finset Sym) :
    Tendsto (fun r => logRate (sparse r) G) atTop (𝓝 0) := by
  have hz : Tendsto (fun r => (sparse r).card) atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro r
    change r ≤ (sparse r).card
    rw [sparse_card]
    omega
  have hz' : Tendsto (fun r => ((sparse r).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hz
  refine log_rate_zero (M := fun _ => 4) hz
    ((tendsto_const_nhds (x := ((4 : ℕ) : ℝ))).div_atTop hz') ?_
  apply Eventually.of_forall
  intro r
  rw [sparse_card]
  exact sparse_bound r G

variable {ι : Type*} {l : Filter ι} {S : ι → Patch} {G : Finset Sym}

private theorem eventually_from_density {a b : ℝ}
    (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, 0 < G.card ∧ ∃ m : ℕ, b * (S i).card ≤ (m : ℝ) + 1 ∧
      2 ^ (m - 2) ≤ dimD (S i) G * G.card)
    (ha : a < b * Real.log 2) :
    ∀ᶠ i in l, a < logRate (S i) G := by
  have hz' : Tendsto (fun i => ((S i).card : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hz
  have herr := (tendsto_const_nhds (x := Real.log ((G.card : ℝ) * 2 ^ 3))).div_atTop hz'
  have hlim := (tendsto_const_nhds (x := b * Real.log 2)).sub herr
  rw [sub_zero] at hlim
  filter_upwards [h, hz.eventually_gt_atTop 0, hlim.eventually_const_lt ha] with i hi hzi he
  obtain ⟨hg, m, hm, hd⟩ := hi
  have hratio : b ≤ ((m + 1 : ℕ) : ℝ) / (S i).card := by
    rw [le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    exact hm
  have hlo : 2 ^ (m + 1 - 3) ≤ (dimD (S i) G + 1) * G.card := by
    rw [show m + 1 - 3 = m - 2 by omega]
    exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine he.trans_le (le_trans ?_ (lower_le hg hlo))
  exact sub_le_sub (mul_le_mul_of_nonneg_right hratio (Real.log_nonneg (by norm_num))) le_rfl

/-- Every rate strictly below `log 2 / 3` is eventually exceeded. -/
theorem connected_log_eventually {a : ℝ} (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ ConnectedPatch (S i) ∧ hex 1 ⊆ S i)
    (ha : a < Real.log 2 / 3) : ∀ᶠ i in l, a < logRate (S i) G := by
  refine eventually_from_density (b := 1 / 3) hz ?_ (by rwa [one_div, inv_mul_eq_div])
  filter_upwards [h] with i hi
  obtain ⟨H, hc, h1⟩ := hi
  refine ⟨card_pos.mpr ⟨_, H.one⟩, _, ?_, (growth_connected H hc h1).1⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num)]
  exact_mod_cast (show (S i).card ≤ (((S i).card - 1 + 2) / 3 + 1) * 3 by omega)

/-- If the symmetry includes the six rotations the first-shell assumption
    follows from connectivity for all sufficiently large patches. -/
theorem rotational_connected_log_eventually {a : ℝ}
    (hz : Tendsto (fun i => (S i).card) l atTop) (hg : cSix ⊆ G)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ ConnectedPatch (S i))
    (ha : a < Real.log 2 / 3) : ∀ᶠ i in l, a < logRate (S i) G := by
  refine connected_log_eventually hz ?_ ha
  filter_upwards [h, hz.eventually_ge_atTop 2] with i hi hzi
  exact ⟨hi.1, hi.2, hi.2.contains_hex_one hzi hi.1.stable hg⟩

theorem no_isolates_log_eventually {a : ℝ} (hz : Tendsto (fun i => (S i).card) l atTop)
    (h : ∀ᶠ i in l, PointGroup (S i) G ∧ hex 1 ⊆ S i ∧
      ∀ x ∈ S i, x ≠ 0 → ∃ v : Site, NN v ∧ x + v ∈ S i)
    (ha : a < Real.log 2 / 6) : ∀ᶠ i in l, a < logRate (S i) G := by
  refine eventually_from_density (b := 1 / 6) hz ?_ (by rwa [one_div, inv_mul_eq_div])
  filter_upwards [h] with i hi
  obtain ⟨H, h1, hn⟩ := hi
  refine ⟨card_pos.mpr ⟨_, H.one⟩, _, ?_, growth_no_isolates H h1 hn⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num)]
  exact_mod_cast (show (S i).card ≤ (((S i).card - 1 + 5) / 6 + 1) * 6 by omega)

end LEL
