import Stripe.TripleVariance

/-!
# From trigonometric support to an integer-occupation lower bound

The Γ contribution is retained exactly before imposing the integer
variance estimate. A positive defect coefficient at any depth suffices
for period-two rigidity at a commensurate filling.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ}
variable {b : ℝ} {m n : ℕ}

theorem triIter_fourier_bound (hs : Summable V) (hc : TripleSupport V n b)
    (f : Cell L → ℝ) :
    volume L * (symbol V 0 0 * density f ^ 2) +
      symbol V π 0 * (corr (triIter f n) 0 - volume L * density (triIter f n) ^ 2) +
      b / 2 * defects f ≤ energy V f := by
  let δ := volume L * (symbol V 0 0 * density f ^ 2) -
    volume L * density (triIter f n) ^ 2 * symbol V π 0
  have hk (k : Cell L) :
      mass (triIter f n) k * symbol V π 0 +
        b * (mass f k * defect (mode k.1) (mode k.2)) + (if k = 0 then δ else 0) ≤
        mass f k * symbol V (mode k.1) (mode k.2) := by
    by_cases h : k = 0
    · rw [h,if_pos rfl,mass_zero_mode,mass_zero_mode]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div,defect,sub_zero,cos_zero,δ]
      exact le_of_eq (by ring)
    · rw [if_neg h,add_zero,triIter_mass]
      have hh := mul_le_mul_of_nonneg_left (hc (mode k.1) (mode k.2)) (mass_nonneg f k)
      linarith only [hh]
  have h := Finset.sum_le_sum (s := univ) (fun k _ => hk k)
  simp only [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,total_mass,
    mass_defect,sum_ite_eq',mem_univ,ite_true,δ] at h
  rw [energy_fourier hs]
  linarith only [h]

theorem triple_bound (hs : Summable V) (hc : TripleSupport V n b)
    (he : 0 ≤ symbol V π 0) (hf : IsOccupation f) (hd : density f = refDensity m) :
    volume L * refEnergy V m + b / 2 * defects f ≤ energy V f := by
  have hh := triIter_fourier_bound hs hc f
  have hn := mul_le_mul_of_nonneg_left (triIter_variance hf hd n) he
  rw [hd] at hh
  unfold refEnergy
  linarith only [hh,hn]

theorem hubbard_periodTwo_energy (hs : Summable V) (hm : equalM V) (hp : periodTwo f)
    (hd : density f = refDensity m) :
    energy V f = volume L * refEnergy V m + symbol V π 0 * doublons f := by
  have he (k : Cell L) : mass f k * symbol V (mode k.1) (mode k.2) =
      mass f k * symbol V π 0 +
      (if k = 0 then mass f k * (symbol V 0 0 - symbol V π 0) else 0) := by
    by_cases h : k = 0
    · rw [if_pos h,h]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div]
      ring
    · rw [if_neg h,add_zero]
      by_cases h' : amplitude f k = 0
      · simp [mass,h']
      · rw [periodTwo_symbol hp hm h h']
  rw [energy_fourier hs]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,total_mass,corr_zero_occupation,
    Finset.sum_ite_eq',mem_univ,ite_true,mass_zero_mode,hd,refEnergy]
  ring

theorem triple_rigid (hs : Summable V) (hm : equalM V) (hb : 0 < b)
    (hc : TripleSupport V n b) (he : 0 < symbol V π 0)
    (hf : IsOccupation f) (hd : density f = refDensity m)
    (hE : energy V f = volume L * refEnergy V m) : IsBinary f ∧ periodTwo f := by
  have hh := triple_bound hs hc he.le hf hd
  have hb' := div_pos hb (by norm_num : (0:ℝ) < 2)
  have hx : b / 2 * defects f = 0 := le_antisymm (by linarith only [hh,hE])
    (mul_nonneg hb'.le (defects_nonneg f))
  have hp := (defects_zero_iff f).mp ((mul_eq_zero.mp hx).resolve_left hb'.ne')
  have hy : symbol V π 0 * doublons f = 0 := by
    linarith only [hE,hubbard_periodTwo_energy hs hm hp hd]
  exact ⟨hf.doublons_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left he.ne'),hp⟩

end Stripe
