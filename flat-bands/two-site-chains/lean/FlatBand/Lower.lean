import FlatBand.Basic

namespace FlatBand

open Finset

theorem lower_arithmetic (a b c m : ℕ) (hΓ : (a + m) * (b + m) = c ^ 2) :
    2 * c ≤ a + b + 2 * m := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  have hΓ' : ((a : ℤ) + m) * (b + m) = (c : ℤ) ^ 2 := by exact_mod_cast hΓ
  have hsq : (2 * (c : ℤ)) ^ 2 ≤ ((a : ℤ) + b + 2 * m) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast hsq

/-- If `a,b` count same-sublattice displacements and `c` cross displacements,
the zero Fourier coefficient and the Γ-point equation force this lower bound.
Twice the mean degree is `a + b + 2*c`. -/
theorem lower_count (a b c m t : ℕ)
    (h₀ : c = m ^ 2 + t) (hΓ : (a + m) * (b + m) = c ^ 2) :
    4 * m ^ 2 ≤ a + b + 2 * c + 2 * m := by
  have bound := lower_arithmetic _ _ _ _ hΓ
  omega

/-- A rotation which distinguishes a prescribed nonconstant character
from the constant character. -/
theorem rotation (k : ℤ) (hk : k ≠ 0) :
    ∃ w : ℂ, w * star w = 1 ∧ w ^ k ≠ 1 := by
  refine ⟨Complex.exp (Complex.I / (k : ℂ)), ?_, ?_⟩
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [neg_div]
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [← Complex.exp_int_mul, mul_div_cancel₀ _ hk']
    intro he
    have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl
    rw [← Complex.exp_ofReal_mul_I_im, Complex.ofReal_one, one_mul, he] at hsin
    exact (lt_irrefl 0) hsin

/-- An elementary finite Fourier-coefficient extractor. Each induction step
adds a rotated copy of the functional to cancel one more frequency, while
keeping its value at the constant function. No integration is needed. -/
theorem constant_extractor (s : Finset ℤ) :
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] ℂ,
      (∀ f g : ℂ → ℂ, (∀ z : ℂ, z * star z = 1 → f z = g z) → L f = L g) ∧
      L (fun _ => 1) = 1 ∧
      ∀ k ∈ s, k ≠ (0 : ℤ) → L (fun z => z ^ k) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let L : (ℂ → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f => f 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨L, fun _ _ h => h 1 (by simp), rfl, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨L, he, h1, hs⟩ := ih
    by_cases hk : k = 0
    · refine ⟨L, he, h1, fun j hj hj0 => hs j ?_ hj0⟩
      exact (mem_insert.mp hj).resolve_left (by simpa [hk] using hj0)
    obtain ⟨w, hw, hkw⟩ := rotation k hk
    let R : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
      { toFun := fun f z => f (w * z)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let M := (1 - w ^ k)⁻¹ • (L.comp R - w ^ k • L)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro f g h
      have hr : L (R f) = L (R g) := by
        apply he
        intro z hz
        apply h
        rw [star_mul]
        calc
          _ = w * (z * star z) * star w := by ring
          _ = 1 := by rw [hz, mul_one, hw]
      simp only [M, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        hr, he f g h]
    · change (1 - w ^ k)⁻¹ * (L (fun _ => 1) - w ^ k * L (fun _ => 1)) = 1
      rw [h1, mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr hkw.symm)]
    · intro j hj hj0
      have hj' : R (fun z => z ^ j) = w ^ j • (fun z : ℂ => z ^ j) := by
        funext z
        exact mul_zpow w z j
      simp only [M, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        hj', map_smul, smul_eq_mul]
      rcases mem_insert.mp hj with rfl | hj'
      · simp
      · simp [hs j hj' hj0]

/-- The two counting identities for flat energy `-m`. The first compares
the zero Laurent coefficients, the second evaluates at quasimomentum zero. -/
theorem lower_identities (a b c : Finset ℤ) (m : ℕ)
    (ha : 0 ∉ a) (hb : 0 ∉ b) (hs : ∀ k : ℤ, k ∈ b ↔ -k ∈ b)
    (h : ∀ z : ℂ, z * star z = 1 →
      (symb a z + m) * (symb b z + m) = symb c z * symb c (z⁻¹)) :
    c.card = m ^ 2 + (a ∩ b).card ∧
    (a.card + m) * (b.card + m) = c.card ^ 2 := by
  refine ⟨?_, ?_⟩
  · let s := ((a ×ˢ b).image (fun p => p.1 + p.2) ∪
        (c ×ˢ c).image (fun p => p.1 - p.2)) ∪ (a ∪ b)
    obtain ⟨L, he, h1, hs₀⟩ := constant_extractor s
    have hz : ∀ k ∈ s, L (fun z => z ^ k) = if k = 0 then 1 else 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · simpa [hk0] using h1
      · rw [if_neg hk0, hs₀ k hk hk0]
    have la : L (∑ i ∈ a, (fun z : ℂ => z ^ i)) = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro i hi
      exact hs₀ i (mem_union.mpr (.inr (mem_union.mpr (.inl hi)))) (by
        intro e
        exact ha (e ▸ hi))
    have lb : L (∑ i ∈ b, (fun z : ℂ => z ^ i)) = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro i hi
      exact hs₀ i (mem_union.mpr (.inr (mem_union.mpr (.inr hi)))) (by
        intro e
        exact hb (e ▸ hi))
    have lab : L (∑ i ∈ a, ∑ j ∈ b, (fun z : ℂ => z ^ (i + j))) =
        ((a ∩ b).card : ℂ) := by
      rw [map_sum]
      calc
        _ = ∑ i ∈ a, (if i ∈ b then (1 : ℂ) else 0) := by
          apply sum_congr rfl
          intro i hi
          rw [map_sum]
          calc
            _ = ∑ j ∈ b, (if -i = j then (1 : ℂ) else 0) := by
              apply sum_congr rfl
              intro j hj
              have hmem : i + j ∈ s := mem_union.mpr (.inl <| mem_union.mpr (.inl <|
                mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩))
              simp only [hz (i + j) hmem, show i + j = 0 ↔ -i = j by omega]
            _ = _ := by simp only [sum_ite_eq, ← hs i]
        _ = _ := by rw [sum_boole, filter_mem_eq_inter]
    have lc : L (∑ i ∈ c, ∑ j ∈ c, (fun z : ℂ => z ^ (i - j))) = (c.card : ℂ) := by
      rw [map_sum]
      calc
        _ = ∑ _i ∈ c, (1 : ℂ) := by
          apply sum_congr rfl
          intro i hi
          rw [map_sum]
          calc
            _ = ∑ j ∈ c, (if i = j then (1 : ℂ) else 0) := by
              apply sum_congr rfl
              intro j hj
              have hmem : i - j ∈ s := mem_union.mpr (.inl <| mem_union.mpr (.inr <|
                mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩))
              simp only [hz (i - j) hmem, sub_eq_zero]
            _ = _ := by rw [sum_ite_eq, if_pos hi]
        _ = _ := by simp
    have main := he
      ((∑ i ∈ a, ∑ j ∈ b, (fun z : ℂ => z ^ (i + j))) +
        (m : ℂ) • (∑ i ∈ a, (fun z : ℂ => z ^ i)) +
        (m : ℂ) • (∑ j ∈ b, (fun z : ℂ => z ^ j)) +
        (m : ℂ) ^ 2 • (fun _ : ℂ => (1 : ℂ)))
      (∑ i ∈ c, ∑ j ∈ c, (fun z : ℂ => z ^ (i - j))) (by
        intro z hunit
        have hn : z ≠ 0 := by
          intro heq
          simp [heq] at hunit
        rw [Pi.add_apply, Pi.add_apply, Pi.add_apply]
        simp only [sum_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ hn,
          sub_eq_add_neg, zpow_neg, ← inv_zpow, ← sum_mul_sum]
        have hz' := h z hunit
        unfold symb at hz'
        linear_combination hz')
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, lab, la, lb, h1, lc] at main
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at main
    rw [add_comm] at main
    exact_mod_cast main.symm
  · have hΓ := h 1 (by simp)
    simp [symb, ← sq] at hΓ
    exact_mod_cast hΓ

/-- Two sites per cell and a flat band at `-m` require mean degree at least
`2*m^2-m`. The statement uses doubled quantities and avoids subtraction. -/
theorem sharp_lower (a b c : Finset ℤ) (m : ℕ)
    (ha : 0 ∉ a) (hb : 0 ∉ b) (hs : ∀ k : ℤ, k ∈ b ↔ -k ∈ b)
    (h : ∀ z : ℂ, z * star z = 1 →
      (symb a z + m) * (symb b z + m) = symb c z * symb c (z⁻¹)) :
    4 * m ^ 2 ≤ a.card + b.card + 2 * c.card + 2 * m := by
  obtain ⟨h₀, hΓ⟩ := lower_identities a b c m ha hb hs h
  exact lower_count _ _ _ _ _ h₀ hΓ

/-- Equality requires, and is forced by, disjoint same-sublattice displacement
sets of equal cardinality. Hence both vertices have the same degree. -/
theorem sharp_lower_eq_iff (a b c : Finset ℤ) (m : ℕ)
    (ha : 0 ∉ a) (hb : 0 ∉ b) (hs : ∀ k : ℤ, k ∈ b ↔ -k ∈ b)
    (h : ∀ z : ℂ, z * star z = 1 →
      (symb a z + m) * (symb b z + m) = symb c z * symb c (z⁻¹)) :
    4 * m ^ 2 = a.card + b.card + 2 * c.card + 2 * m ↔
      a ∩ b = ∅ ∧ a.card = b.card := by
  obtain ⟨h₀, hΓ⟩ := lower_identities a b c m ha hb hs h
  constructor
  · intro eq
    have bound := lower_arithmetic _ _ _ _ hΓ
    have ht : (a ∩ b).card = 0 := by omega
    refine ⟨card_eq_zero.mp ht, ?_⟩
    have hsum : 2 * c.card = a.card + b.card + 2 * m := by omega
    have hsum' : 2 * (c.card : ℤ) = a.card + (b.card : ℤ) + 2 * m := by exact_mod_cast hsum
    have hΓ' : ((a.card : ℤ) + m) * (b.card + m) = (c.card : ℤ) ^ 2 := by exact_mod_cast hΓ
    have hsq : ((a.card : ℤ) - b.card) ^ 2 = 0 := by
      nlinarith [congrArg (fun x : ℤ => x ^ 2) hsum']
    have hab := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact_mod_cast hab
  · rintro ⟨ht, hab⟩
    rw [ht, card_empty] at h₀
    rw [hab, ← sq] at hΓ
    have hcb : b.card + m = c.card := by
      have hle := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hΓ.le
      have hge := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hΓ.ge
      exact le_antisymm hle hge
    omega

end FlatBand
