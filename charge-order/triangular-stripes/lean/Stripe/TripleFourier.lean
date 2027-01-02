import Stripe.TripleBase
import Stripe.HubbardOccupation

/-!
# Iterated elementary-triangle sums

Each iteration adds the three translates of the previous field. It
preserves nonnegative integer values and multiplies the Fourier mass
at each frequency by the nonnegative factor nn + 3.
-/
noncomputable section
namespace Stripe
open Finset Real
open scoped ComplexConjugate
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

def triIter (f : Cell L → ℝ) : ℕ → Cell L → ℝ
  | 0 => f
  | n+1 => triUp (triIter f n) (1,0) (0,1)

omit [NeZero L] in
theorem IsOccupation.triIter (hf : IsOccupation f) (n : ℕ) :
    IsOccupation (Stripe.triIter f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    obtain ⟨a,ha⟩ := ih x
    obtain ⟨b,hb⟩ := ih (x+(1,0))
    obtain ⟨c,hc⟩ := ih (x+(0,1))
    exact ⟨a+b+c,by rw [Stripe.triIter,triUp,ha,hb,hc,Nat.cast_add,Nat.cast_add]⟩

theorem triIter_density (f : Cell L → ℝ) (n : ℕ) :
    density (triIter f n) = 3^n * density f := by
  induction n with
  | zero => simp [triIter]
  | succ n ih =>
    apply mul_left_cancel₀ (volume_pos L).ne'
    rw [triIter,← total_population,kUp_sum,ih,pow_succ]
    ring

theorem shifted_amplitude (f : Cell L → ℝ) (v k : Cell L) :
    amplitude (fun p => f (p+v)) k = amplitude f k * wave k (-v) := by
  rw [amplitude,amplitude,Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro p
  change _ = (f (p+v) : ℂ) * wave k (p+v) * wave k (-v)
  rw [mul_assoc,← wave_add,add_assoc,add_neg_cancel,add_zero]

theorem triUp_amplitude (f : Cell L → ℝ) (k : Cell L) :
    amplitude (triUp f (1,0) (0,1)) k =
      amplitude f k * (1 + wave k (-(0,1)) + wave k (-(1,0))) := by
  have ht : amplitude (triUp f (1,0) (0,1)) k = amplitude f k +
      amplitude (fun p => f (p+(1,0))) k + amplitude (fun p => f (p+(0,1))) k := by
    simp only [amplitude,triUp,Complex.ofReal_add,add_mul,sum_add_distrib]
  rw [ht,shifted_amplitude,shifted_amplitude]
  ring

theorem wave_normSq (k v : Cell L) : Complex.normSq (wave k v) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,← wave_neg,← wave_add,add_neg_cancel,wave_zero,Complex.ofReal_one]

theorem triangle_normSq (k : Cell L) :
    Complex.normSq (1 + wave k (-(0,1)) + wave k (-(1,0))) =
      nn (mode k.1) (mode k.2) + 3 := by
  have hx := wave_red k (1,0)
  have hy := wave_red k (0,1)
  have hz := wave_red k (1,-1)
  simp only [red,phase,Int.cast_one,Int.cast_zero,Int.cast_neg,one_mul,zero_mul,
    zero_add,add_zero,neg_mul,← sub_eq_add_neg] at hx hy hz
  have he : -((0,1) : Cell L) + (1,0) = (1,-1) := by ext <;> simp
  rw [Complex.normSq_add,Complex.normSq_add,Complex.normSq_one,wave_normSq,wave_normSq,
    ← wave_neg,← wave_neg,neg_neg,neg_neg,one_mul,add_mul,one_mul,← wave_add,he,
    Complex.add_re,hx,hy,hz,nn]
  ring

theorem triIter_mass (f : Cell L → ℝ) (n : ℕ) (k : Cell L) :
    mass (triIter f n) k = mass f k * (nn (mode k.1) (mode k.2) + 3)^n := by
  induction n with
  | zero => simp [triIter]
  | succ n ih =>
    rw [triIter,pow_succ,← mul_assoc,← ih,mass,mass,triUp_amplitude,
      Complex.normSq_mul,triangle_normSq]
    ring

theorem triIter_mass_sum (f : Cell L → ℝ) (n : ℕ) :
    (∑ k : Cell L, mass f k * (nn (mode k.1) (mode k.2) + 3)^n) =
      corr (triIter f n) 0 := by
  simp only [← triIter_mass,total_mass]

end Stripe
