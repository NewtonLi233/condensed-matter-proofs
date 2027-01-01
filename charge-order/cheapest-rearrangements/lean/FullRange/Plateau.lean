import FullRange.Soft

namespace FullRange

variable {q : ℕ} [NeZero q]

/-- Full model after the analytic splitting described in the paper. -/
structure Model (q : ℕ) [NeZero q] where
  hi : Core
  lo : Soft q
  other : Remainder q
  positive : 0 < hi.kappa

noncomputable def energy (D : Model q) (f : Torus q → ℝ) :=
  hard D.hi f (1,0) (0,1) + spect D.lo f + rest D.other f

noncomputable def optimum (D : Model q) :=
  D.hi.S * volume q + base D.lo (mass0 q)

noncomputable def lowerMu (D : Model q) := D.hi.mu + slope D.lo
noncomputable def upperMu (D : Model q) := lowerMu D + 3 * D.hi.kappa

theorem crystal_energy (D : Model q) (r : ZMod 3) : energy D (crystal r) = optimum D := by
  rw [energy, crystal_hard, spectral_crystal, rest_crystal, add_zero]
  rfl

/-- Every occupied nearest-neighbor pair has a strictly positive
energy cost above this affine function of particle number. -/
theorem energy_floor (D : Model q) {f : Torus q → ℝ} (hf : Binary f) :
    optimum D + lowerMu D * (count f - mass0 q) +
      D.hi.kappa * nn f (1,0) (0,1) ≤ energy D f := by
  have h := hard_floor D.hi hf (1,0) (0,1)
  have s := supporting_line D.lo hf
  dsimp only [lowerMu,energy,optimum,mass0,volume] at h s ⊢
  linarith only [h,s,rest_nonneg D.other hf]

theorem energy_floor_upper (D : Model q) {f : Torus q → ℝ} (hf : Binary f) :
    optimum D + upperMu D * (count f - mass0 q) ≤ energy D f := by
  have t := mul_le_mul_of_nonneg_left (nn_filling hf (1,0) (0,1)) D.positive.le
  have e := energy_floor D hf
  unfold upperMu
  unfold mass0 volume at e ⊢
  linarith only [t,e]

theorem energy_floor_lower (D : Model q) {f : Torus q → ℝ} (hf : Binary f) :
    optimum D + lowerMu D * (count f - mass0 q) ≤ energy D f := by
  have a : 0 ≤ nn f (1,0) (0,1) := orbit_nonnegative hf _ _
  exact le_trans (le_add_of_nonneg_right (mul_nonneg D.positive.le a)) (energy_floor D hf)

theorem canonical_minimum (D : Model q) {f : Torus q → ℝ} (hf : Binary f)
    (hm : count f = mass0 q) :
    optimum D ≤ energy D f ∧ (energy D f = optimum D ↔ ∃ r : ZMod 3, f = crystal r) := by
  have he := energy_floor D hf
  have h' := energy_floor_lower D hf
  simp only [hm,sub_self,mul_zero,add_zero] at he h'
  refine ⟨h',?_,?_⟩
  · intro h
    have ha : 0 ≤ nn f (1,0) (0,1) := orbit_nonnegative hf _ _
    have hz : nn f (1,0) (0,1) = 0 := by
      by_contra hn
      have := mul_pos D.positive (lt_of_le_of_ne ha (Ne.symm hn))
      linarith
    have hn : 3 * count f = (Fintype.card (Torus q) : ℝ) := by rw [hm,mass0,volume]; ring
    exact (perfect_iff hf).mp ((nn_zero_perfect hf _ _ hn).mp hz)
  · rintro ⟨r,rfl⟩
    exact crystal_energy D r

/-- For every chemical potential in a closed interval, the one-third
crystal minimizes the grand potential over all binary fields. -/
theorem grand_plateau (D : Model q) {μ : ℝ} (ha : lowerMu D ≤ μ) (hb : μ ≤ upperMu D)
    (r : ZMod 3) {f : Torus q → ℝ} (hf : Binary f) :
    energy D (crystal r) - μ * count (crystal (q:=q) r) ≤ energy D f - μ * count f := by
  rw [crystal_energy, crystal_mass]
  rcases le_total (count f) (mass0 q) with hn|hn
  · linarith only [energy_floor_lower D hf, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hn)]
  · linarith only [energy_floor_upper D hf, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hn)]

theorem plateau_width (D : Model q) :
    0 < upperMu D - lowerMu D ∧ upperMu D - lowerMu D = 3 * D.hi.kappa := by
  unfold upperMu
  constructor <;> linarith only [D.positive]

theorem charge_gap (D : Model q) {plus minus : Torus q → ℝ}
    (hp : Binary plus) (hm : Binary minus)
    (h1 : count plus = mass0 q + 1) (h2 : count minus = mass0 q - 1) :
    3 * D.hi.kappa ≤ energy D plus + energy D minus - 2 * optimum D := by
  have ha := energy_floor_upper D hp
  have hb := energy_floor_lower D hm
  rw [h1,upperMu] at ha
  rw [h2] at hb
  linarith only [ha,hb]

theorem four_pairs (D : Model q) {f : Torus q → ℝ} (hf : Binary f)
    (hm : count f = mass0 q) (ha : 4 ≤ nn f (1,0) (0,1)) :
    4 * D.hi.kappa ≤ energy D f - optimum D := by
  have e := energy_floor D hf
  rw [hm,sub_self,mul_zero] at e
  linarith only [e,mul_le_mul_of_nonneg_left ha D.positive.le]

end FullRange
