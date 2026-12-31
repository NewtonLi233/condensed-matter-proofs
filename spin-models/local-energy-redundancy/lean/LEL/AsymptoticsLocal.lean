import LEL.Asymptotics
import LEL.LocalSize

/-!
# Fraction of local energies that are displacements

The local dimension is asymptotic to 2^z divided by the group order.
The edge overlap omits 2r+1 sites. This boundary loss fixes the decay
rate of the fraction, including its leading coefficient of three for
both mirror conventions.
-/

namespace LEL
open Filter Topology

private theorem local_negligible (e : ℕ → ℕ)
    (he : ∀ r, e r ≤ (3*r*(r+1)+1 + 2*r+1)/2) :
    Tendsto (fun r => (2:ℝ)^(e r) / 2^(3*r*(r+1)+1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun r : ℕ => ((1:ℝ)/2)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall (fun r => by positivity)) ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hbound : e r + r ≤ 3*r*(r+1)+1 := by
    have h := he r
    have hmul := Nat.mul_le_mul_right r hr
    rw [Nat.one_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at h ⊢
    omega
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
  exact pow_le_pow_right₀ (by norm_num) hbound

/-- The identity accounts asymptotically for the rotation-only sum. -/
theorem localC_ratio :
    Tendsto (fun r => (localC r : ℝ) / 2^(3*r*(r+1)+1)) atTop (𝓝 1) := by
  have h1 := local_negligible (fun r => 1+(3*r*(r+1)+1-1)/6) (fun r => by dsimp only; omega)
  have h2 := local_negligible (fun r => 1+(3*r*(r+1)+1-1)/3) (fun r => by dsimp only; omega)
  have h3 := local_negligible (fun r => (3*r*(r+1)+1+1)/2) (fun r => by dsimp only; omega)
  have ht := (((h1.const_mul 2).const_add 1).add (h2.const_mul 2)).add h3
  simp only [mul_zero, add_zero] at ht
  refine ht.congr ?_
  intro r
  simp only [localC, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_div,
    mul_div_assoc, div_self (show (2:ℝ)^(3*r*(r+1)+1) ≠ 0 by positivity)]

/-- The identity also dominates the sum with reflections included. -/
theorem localD_ratio :
    Tendsto (fun r => (localD r : ℝ) / 2^(3*r*(r+1)+1)) atTop (𝓝 1) := by
  have ha := local_negligible (fun r => (3*r*(r+1)+1+2*r+1)/2) (fun _ => Nat.le_refl _)
  have hm := local_negligible (fun r => (3*r*(r+1)+1+2*(r/2)+1)/2)
    (fun r => by dsimp only; omega)
  have ht := (localC_ratio.add (ha.const_mul 3)).add (hm.const_mul 3)
  simp only [mul_zero, add_zero] at ht
  refine ht.congr ?_
  intro r
  simp only [localD, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_div,
    mul_div_assoc]

/-- Number of rotation orbits relative to the number of binary patterns. -/
theorem localC_normalized (n : ℕ → ℕ) (hn : ∀ r, 6 * n r = localC r) :
    Tendsto (fun r => (n r : ℝ) / 2^(3*r*(r+1)+1)) atTop (𝓝 (1/6)) := by
  refine (localC_ratio.div_const 6).congr ?_
  intro r
  rw [← hn r, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Number of dihedral orbits relative to the number of binary patterns. -/
theorem localD_normalized (n : ℕ → ℕ) (hn : ∀ r, 12 * n r = localD r) :
    Tendsto (fun r => (n r : ℝ) / 2^(3*r*(r+1)+1)) atTop (𝓝 (1/12)) := by
  refine (localD_ratio.div_const 12).congr ?_
  intro r
  rw [← hn r, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem share_of_normalized {d n : ℕ → ℕ} {a b : ℝ} (hb : b ≠ 0)
    (hd : Tendsto (fun r => (d r : ℝ) / 2^(3*r*r+r)) atTop (𝓝 a))
    (hn : Tendsto (fun r => (n r : ℝ) / 2^(3*r*(r+1)+1)) atTop (𝓝 b)) :
    Tendsto (fun r => (2:ℝ)^(2*r+1) * (d r : ℝ) / (n r : ℝ)) atTop (𝓝 (a/b)) := by
  refine (hd.div hn hb).congr ?_
  intro r
  simp only [Pi.div_apply]
  have hz : 3*r*(r+1)+1 = (3*r*r+r) + (2*r+1) := by ring
  rw [hz, pow_add (2:ℝ) (3*r*r+r) (2*r+1), div_div_eq_mul_div]
  congr 1
  field_simp
  ring

/-- Sharp scaled displacement fraction under rotations. -/
theorem localC_share (d n : ℕ → ℕ)
    (hd : ∀ r, 6 * (d r : ℤ) = closedC r) (hn : ∀ r, 6 * n r = localC r) :
    Tendsto (fun r => (2:ℝ)^(2*r+1) * (d r : ℝ) / (n r : ℝ)) atTop (𝓝 3) := by
  have h := share_of_normalized (by norm_num) (closedC_ratio d hd) (localC_normalized n hn)
  rw [show (1:ℝ)/2 / (1/6) = 3 by norm_num] at h
  exact h

/-- Sharp scaled displacement fraction under rotations and reflections. -/
theorem localD_share (d n : ℕ → ℕ)
    (hd : ∀ r, 12 * (d r : ℤ) = closedD r) (hn : ∀ r, 12 * n r = localD r) :
    Tendsto (fun r => (2:ℝ)^(2*r+1) * (d r : ℝ) / (n r : ℝ)) atTop (𝓝 3) := by
  have h := share_of_normalized (by norm_num) (closedD_ratio d hd) (localD_normalized n hn)
  rw [show (1:ℝ)/4 / (1/12) = 3 by norm_num] at h
  exact h

private theorem fraction_of_share {d n : ℕ → ℕ}
    (h : Tendsto (fun r => (2:ℝ)^(2*r+1) * (d r : ℝ) / (n r : ℝ)) atTop (𝓝 3)) :
    Tendsto (fun r => (d r : ℝ) / (n r : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun r : ℕ => ((1:ℝ)/2)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hf : Tendsto (fun r : ℕ => 2*r+1) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    apply Eventually.of_forall
    intro r
    change r ≤ 2*r+1
    omega
  have ht := (hpow.comp hf).mul h
  rw [zero_mul] at ht
  refine ht.congr ?_
  intro r
  simp only [Function.comp_apply, div_pow, one_pow, ← mul_div_assoc]
  congr 1
  field_simp

/-- The unscaled fraction vanishes under rotations. -/
theorem localC_fraction (d n : ℕ → ℕ)
    (hd : ∀ r, 6 * (d r : ℤ) = closedC r) (hn : ∀ r, 6 * n r = localC r) :
    Tendsto (fun r => (d r : ℝ) / (n r : ℝ)) atTop (𝓝 0) :=
  fraction_of_share (localC_share d n hd hn)

/-- The unscaled fraction vanishes under rotations and reflections. -/
theorem localD_fraction (d n : ℕ → ℕ)
    (hd : ∀ r, 12 * (d r : ℤ) = closedD r) (hn : ∀ r, 12 * n r = localD r) :
    Tendsto (fun r => (d r : ℝ) / (n r : ℝ)) atTop (𝓝 0) :=
  fraction_of_share (localD_share d n hd hn)

end LEL
