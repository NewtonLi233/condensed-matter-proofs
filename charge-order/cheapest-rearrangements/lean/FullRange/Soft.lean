import FullRange.Hard

namespace FullRange

/-- The low-parameter Fourier data. Power is normalized by the number
of sites, so its sum for a binary field is the number of particles.
The four spectral facts are explicit inputs, not asserted inside Lean
for the continuous Gaussian heat kernel. -/
structure Soft (q : ℕ) [NeZero q] where
  eig : Torus q → ℝ
  kmin : ℝ
  power : (Torus q → ℝ) → Torus q → ℝ
  lower : ∀ k, kmin ≤ eig k
  power_nonneg : ∀ f k, 0 ≤ power f k
  parseval : ∀ f, Binary f → ∑ k, power f k = count f
  dc : ∀ f, power f 0 = count f ^ 2 / (Fintype.card (Torus q) : ℝ)
  support : ∀ r k, k ≠ 0 → eig k = kmin ∨ power (crystal r) k = 0

variable {q : ℕ} [NeZero q]

noncomputable def volume (q : ℕ) [NeZero q] : ℝ := Fintype.card (Torus q)
noncomputable def mass0 (q : ℕ) [NeZero q] := volume q / 3

theorem volume_pos (q : ℕ) [NeZero q] : 0 < volume q := by
  unfold volume
  exact_mod_cast (Fintype.card_pos (α := Torus q))

theorem crystal_mass (r : ZMod 3) : count (crystal (q:=q) r) = mass0 q := by
  unfold mass0 volume
  linarith only [crystal_count (q:=q) r]

noncomputable def spect (L : Soft q) (f : Torus q → ℝ) :=
  (∑ k, L.eig k * L.power f k) / 2

noncomputable def base (L : Soft q) (m : ℝ) :=
  (L.kmin*m + (L.eig 0 - L.kmin)*(m^2/volume q))/2

noncomputable def slope (L : Soft q) := L.kmin/2 + (L.eig 0 - L.kmin)/3

theorem spectral_split (L : Soft q) {f : Torus q → ℝ} (hf : Binary f) :
    2 * (spect L f - base L (count f)) =
      ∑ k ∈ (Finset.univ.erase (0 : Torus q)), (L.eig k - L.kmin)*L.power f k := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,L.parseval f hf, L.dc]
  unfold spect base volume
  ring

theorem soft_min (L : Soft q) {f : Torus q → ℝ} (hf : Binary f) :
    base L (count f) ≤ spect L f := by
  have h := spectral_split L hf
  have he : 0 ≤ 2 * (spect L f - base L (count f)) := by
    rw [h]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr (L.lower k)) (L.power_nonneg f k))
  linarith

theorem spectral_crystal (L : Soft q) (r : ZMod 3) :
    spect L (crystal r) = base L (mass0 q) := by
  have hs := spectral_split L (crystal_binary r)
  rw [crystal_mass,Finset.sum_eq_zero] at hs
  · linarith
  · intro k hk
    rcases L.support r k (Finset.mem_erase.mp hk).1 with h|h
    · rw [h,sub_self,zero_mul]
    · rw [h,mul_zero]

theorem supporting_line (L : Soft q) {f : Torus q → ℝ} (hf : Binary f) :
    base L (mass0 q) + slope L * (count f - mass0 q) ≤ spect L f := by
  apply le_trans _ (soft_min L hf)
  have id : base L (count f) - (base L (mass0 q) + slope L * (count f - mass0 q)) =
      (L.eig 0-L.kmin)*(count f - mass0 q)^2 / (2*volume q) := by
    have hv := (volume_pos q).ne'
    unfold base slope mass0
    field_simp
    ring
  rw [← sub_nonneg,id]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (L.lower 0)) (sq_nonneg _))
    (mul_nonneg (by norm_num) (volume_pos q).le)

/-- Positive residual couplings on nonzero colors. They include the high
part outside the first and third shells and outside the monochromatic lattice.
Opposite orientations may be folded together in the weights. -/
structure Remainder (q : ℕ) where
  coeff : Torus q → ℝ
  positive : ∀ r, 0 ≤ coeff r
  skip : ∀ r, color r = 0 → coeff r = 0

noncomputable def rest (R : Remainder q) (f : Torus q → ℝ) :=
  ∑ i, R.coeff i * pair f i

theorem rest_nonneg (R : Remainder q) {f : Torus q → ℝ} (hf : Binary f) : 0 ≤ rest R f := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (R.positive i)
  apply Finset.sum_nonneg
  intro j _
  rcases hf j with h|h <;> rcases hf (j+i) with e|e <;> simp [h,e]

theorem rest_crystal (R : Remainder q) (r : ZMod 3) : rest R (crystal r) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : color i = 0
  · rw [R.skip i hi,zero_mul]
  · rw [crystal_off r i hi,mul_zero]

end FullRange
