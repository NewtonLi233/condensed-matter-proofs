import LEL.DiluteScale

/-!
# A nested family for every prescribed fraction of the binary entropy

Use quadratically many separated shells for a positive target fraction.
At zero, quartically many shells dominate the core. At one the construction
reduces to the full hexagon.
-/

noncomputable section
namespace LEL
open Finset Filter Topology

def shellWeight (ρ : ℝ) := (1-ρ)/(2*ρ)

theorem shellWeight_nonneg (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    0 ≤ shellWeight ρ :=
  div_nonneg (sub_nonneg.mpr h₁) (mul_nonneg (by norm_num) h₀)

theorem shellWeight_ratio (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ ≤ 1) :
    3 / (3+6*shellWeight ρ) = ρ := by
  have h := shellWeight_nonneg ρ h₀.le h₁
  rw [div_eq_iff (by positivity)]
  unfold shellWeight
  field_simp
  ring

def shellSchedule (ρ : ℝ) (r : ℕ) : ℕ :=
  if ρ = 0 then r^4 else quadFloor (shellWeight ρ) r

theorem shellSchedule_pos {ρ : ℝ} (h : 0 < ρ) :
    shellSchedule ρ = quadFloor (shellWeight ρ) := by
  funext r
  rw [shellSchedule, if_neg h.ne']

theorem shellSchedule_mono (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    Monotone (shellSchedule ρ) := by
  rcases h₀.eq_or_lt with e | h
  · rw [← e]
    intro r t hr
    simp only [shellSchedule, if_true]
    exact Nat.pow_le_pow_left hr _
  · rw [shellSchedule_pos h]
    exact quadFloor_mono _ (shellWeight_nonneg ρ h.le h₁)

def diluteFamily (ρ : ℝ) (r : ℕ) : Patch := dilute r (shellSchedule ρ r)

theorem diluteFamily_zero : diluteFamily 0 = thin := by
  funext r
  simp only [diluteFamily, shellSchedule, if_true, dilute, thin]
  exact union_comm _ _

theorem diluteFamily_one : diluteFamily 1 = hex := by
  funext r
  have h : sparse 0 ⊆ hex r := singleton_subset_iff.mpr (by simp)
  have e : shellSchedule 1 r = 0 := by simp [shellSchedule, shellWeight, quadFloor]
  rw [diluteFamily, e, dilute, union_eq_left.mpr h]

theorem diluteFamily_C (ρ : ℝ) (r : ℕ) : PointGroup (diluteFamily ρ r) cSix :=
  cGroup (dilute_stableC _ _)

theorem diluteFamily_D (ρ : ℝ) (r : ℕ) : PointGroup (diluteFamily ρ r) dSix :=
  dGroup (dilute_stableD _ _)

theorem diluteFamily_contains (ρ : ℝ) (r : ℕ) : hex r ⊆ diluteFamily ρ r :=
  dilute_contains _ _

theorem diluteFamily_exhausts (ρ : ℝ) (x : Site) :
    ∃ N : ℕ, ∀ r ≥ N, x ∈ diluteFamily ρ r := dilute_exhausts _ x

theorem diluteFamily_card_tendsto (ρ : ℝ) :
    Tendsto (fun r => (diluteFamily ρ r).card) atTop atTop :=
  dilute_card_tendsto (shellSchedule ρ)

/-- The sequence is strictly increasing, even if rounding leaves the
    number of shells unchanged over several consecutive radii. -/
theorem diluteFamily_strict (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    StrictMono (diluteFamily ρ) := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hsub : diluteFamily ρ r ⊆ diluteFamily ρ (r+1) :=
    dilute_nested (shellSchedule_mono ρ h₀ h₁) (Nat.le_succ r)
  refine ⟨hsub, ?_⟩
  intro h
  by_cases hr : r = 0
  · subst r
    have hu : ((1,0) : Site) ∈ diluteFamily ρ 0 := h (dilute_e _ _ (by decide))
    have e : shellSchedule ρ 0 = 0 := by simp [shellSchedule, quadFloor]
    simp [diluteFamily, dilute, e, sparse, hex_mem_bounds] at hu
  · let p : Site := (r, 1)
    have hp : p ∈ hex (r+1) := by
      simp only [hex_mem_bounds, p]
      omega
    have hu := h (diluteFamily_contains ρ (r+1) hp)
    rcases mem_union.mp hu with he | he
    · simp only [hex_mem_bounds, p] at he
      omega
    · have hv := ((star_mem _ _).mp (sparse_subset_star _ he)).2
      simp only [p] at hv
      omega

end LEL
