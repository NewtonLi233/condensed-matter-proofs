import Stripe.KGas

/-!
# Occupations in the atomic limit and the exact K-point penalty

Occupations may now be arbitrary nonnegative integers. For two fermionic
flavors the total occupation of a site is at most two. The ordered on-site
pair count is kept in Parseval's identity, and the diagonal value V(0) may
be chosen independently of all other matrix elements.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {k : ℝ}

def IsOccupation (f : Cell L → ℝ) : Prop := ∀ x, ∃ n : ℕ, f x = (n : ℝ)

def IsTwoFlavor (f : Cell L → ℝ) : Prop := IsOccupation f ∧ ∀ x, f x ≤ 2

/-- Ordered on-site pairs. A doubly occupied site contributes two. -/
def doublons (f : Cell L → ℝ) : ℝ := ∑ x, (f x ^ 2 - f x)

theorem corr_zero_occupation (f : Cell L → ℝ) :
    corr f 0 = volume L * density f + doublons f := by
  simp only [corr,add_zero,doublons,pow_two,sum_sub_distrib,total_population]
  ring

theorem occupation_up_sq (f : Cell L → ℝ) :
    (∑ x, (triUp f (1,0) (0,1) x)^2) = 3*corr f 0 + 2 * NN f := by
  have hp (x : Cell L) : (triUp f (1,0) (0,1) x)^2 =
      triUp (fun p => f p ^ 2) (1,0) (0,1) x + 2 * triangleBonds f x := by
    unfold triUp triangleBonds
    ring
  have hh : volume L * density (fun x => f x ^ 2) = corr f 0 := by
    rw [← total_population]
    simp only [corr,add_zero,sq]
  simp only [hp,sum_add_distrib,kUp_sum,hh,← Finset.mul_sum,NN_triangle]

theorem occupation_down_sq (f : Cell L → ℝ) :
    (∑ x, (triDown f (1,0) (0,1) x)^2) = 3*corr f 0 + 2 * NN f := by
  let e : Cell L := (1,0)
  let g : Cell L := (0,1)
  have hd : e-g = ((1,-1) : Cell L) := by ext <;> simp [e,g]
  have hp (x : Cell L) : triDown f e g x ^ 2 =
      triDown (fun p => f p ^ 2) e g x + 2 * (f (x+e)*f (x+(e+g)) +
        f (x+g)*f (x+(e+g)) + f (x+g)*f (x+e)) := by
    unfold triDown
    rw [add_assoc x e g]
    ring
  have hh : volume L * density (fun x => f x ^ 2) = corr f 0 := by
    rw [← total_population]
    simp only [corr,add_zero,sq]
  change (∑ x, (triDown f e g x)^2) = _
  simp only [hp,sum_add_distrib,← Finset.mul_sum,corr_shift_pair,
    add_sub_cancel_left,add_sub_cancel_right,hd]
  simp only [e,g,kDown_sum,hh,NN]
  ring

theorem occupation_kLoss_sum (f : Cell L → ℝ) (m : ℕ) :
    kLoss f m = 4*NN f + (6-12*(m:ℝ))*(volume L*density f) +
      2*(m:ℝ)^2*volume L + 6*doublons f := by
  have hv : ((Fintype.card (Cell L)):ℝ) = volume L := rfl
  simp only [kLoss,triLoss,sub_sq,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,occupation_up_sq,occupation_down_sq,kUp_sum,kDown_sum,
    sum_const,card_univ,nsmul_eq_mul,hv,corr_zero_occupation]
  ring

theorem occupation_kBound (hs : Summable V) (hc : KSupports V k) (f : Cell L → ℝ) :
    volume L * (symbol V Kx Ky * density f + kGamma V k * density f ^ 2) +
    k * (2*NN f + 3*volume L*density f) +
    (symbol V Kx Ky + 3*k) * doublons f ≤ energy V f := by
  have hx (q : Cell L) :
      mass f q * kSupportedValue V k q =
      mass f q * (symbol V Kx Ky + 3*k) + k * (mass f q * nn (mode q.1) (mode q.2)) +
      (if q = 0 then mass f q * kGamma V k else 0) := by
    simp only [kSupportedValue,← mul_ite_zero]
    ring
  rw [energy_fourier hs]
  refine le_trans (b := ∑ q : Cell L, mass f q * kSupportedValue V k q) ?_
    (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (kSupportedValue_le hc q) (mass_nonneg f q))
  simp only [hx,sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,total_mass,
    corr_zero_occupation,mass_nn,sum_ite_eq',mem_univ,ite_true,mass_zero_mode]
  exact le_of_eq (by ring)

theorem hubbard_three_gap (hs : Summable V) (hc : KSupports V k)
    (f : Cell L → ℝ) (m : ℕ) :
    volume L * (kEnergy V m + kSlope V k m * (density f - kDensity m) +
      kGamma V k * (density f - kDensity m)^2) +
      k / 2 * kLoss f m + symbol V Kx Ky * doublons f ≤ energy V f := by
  refine le_trans ?_ (occupation_kBound hs hc f)
  rw [occupation_kLoss_sum]
  unfold kEnergy kSlope kGamma kDensity
  exact le_of_eq (by ring)

/-- At a constant triangle count, there are no frequencies beyond Γ and the two K modes. -/
theorem hubbard_three_exact {m : ℕ} (hs : Summable V) (hl : kLoss f m = 0) :
    energy V f = volume L * kEnergy V m + symbol V Kx Ky * doublons f := by
  have he (q : Cell L) : mass f q * symbol V (mode q.1) (mode q.2) =
      mass f q * symbol V Kx Ky +
      (if q = 0 then mass f q * (symbol V 0 0 - symbol V Kx Ky) else 0) := by
    by_cases h : q = 0
    · rw [if_pos h,h]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div]
      ring
    · rw [if_neg h,add_zero]
      by_cases h' : amplitude f q = 0
      · simp [mass,h']
      · rw [kModes_symbol V hl h h']
  rw [energy_fourier hs]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,total_mass,corr_zero_occupation,
    Finset.sum_ite_eq',mem_univ,ite_true,mass_zero_mode,kLoss_density f m hl,kEnergy]
  ring

end Stripe
