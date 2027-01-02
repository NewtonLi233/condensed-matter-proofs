import Stripe.NeutralBoxShift

/-!
# Averaging all period translations

For a fixed period, the empirical contrast is the average of the
centered translation differences. Jensen's inequality for the positive
Gaussian quadratic form transfers the uniform estimate to this average.
-/
noncomputable section
namespace Stripe.NeutralBox
open Real Finset
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ}

theorem heat_jensen (n : ℕ) {t : ℝ} (ht : 0 < t)
    (F : Cell L → Site → ℝ) (g : Site → ℝ)
    (h : ∀ x : Site, ∑ q, F q x = volume L * g x) :
    volume L * openEnergy n (gauss t) g ≤ ∑ q, openEnergy n (gauss t) (F q) := by
  let H := fun q x => F q x - g x
  have hid (x y : Site) : ∑ q, (F q x * F q y - H q x * H q y) = volume L * (g x * g y) := by
    have hh (q : Cell L) : F q x * F q y - H q x * H q y =
        F q x * g y + F q y * g x - g x * g y := by unfold H; ring
    simp only [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,h,
      Finset.sum_const,nsmul_eq_mul,card_univ,volume]
    ring
  have he : (∑ q, (openEnergy n (gauss t) (F q) - openEnergy n (gauss t) (H q))) =
      volume L * openEnergy n (gauss t) g := by
    simp only [openEnergy,←sub_div,←Finset.sum_div,←mul_div_assoc,←Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [←mul_sub,←Finset.mul_sum,hid]
    ring
  rw [←he]
  exact Finset.sum_le_sum fun _ _ => sub_le_self _ (open_gaussian_nonneg _ ht _)

def step (q : Cell L) : Site := (q.1.val,q.2.val)

theorem step_red (q : Cell L) : red L (step q) = q := by simp [step,red,ZMod.natCast_zmod_val]

theorem average_shift (n : ℕ) (f : Cell L → ℝ) (x : Site) :
    ∑ q : Cell L, shift n (periodicLift f) (step q) x =
      volume L * openContrast n (periodicLift f) x := by
  have hg : (∑ q, f (red L x + q)) = ∑ q, f q :=
    Fintype.sum_equiv (Equiv.addLeft (red L x)) _ _ fun _ => rfl
  simp only [shift,drift,periodicLift,red_add_box,step_red,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,hg,boxAverage_all_shifts,Finset.sum_const,card_univ,
    nsmul_eq_mul,openContrast,openDensity,volume]
  ring

def periodCost (L : ℕ) [NeZero L] := (∑ q : Cell L, shiftCost (step q)) / volume L

theorem periodic_bounded (hf : IsBinary f) (n : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    openEnergy n (gauss t) (openContrast n (periodicLift f)) ≤ periodCost L := by
  rw [periodCost,le_div_iff₀ (volume_pos L),mul_comm]
  refine (heat_jensen n ht (fun q : Cell L => shift n (periodicLift f) (step q)) _
    (average_shift n f)).trans ?_
  exact Finset.sum_le_sum fun _ _ => shift_bound hf.periodicLift _ _ ht hu

theorem heat_low (hf : IsBinary f) (n : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    |heat n (periodicLift f) t| ≤ |periodCost L|+1 := by
  rw [heat_eq hf.periodicLift]
  have h := density_bounds hf.periodicLift n
  apply (abs_sub _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_of_nonneg (open_gaussian_nonneg _ ht _)]
    exact (periodic_bounded hf n ht hu).trans (le_abs_self _)
  · rw [abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))]
    exact mul_le_one₀ h.2 (sub_nonneg.mpr h.2) (sub_le_self _ h.1)

def envelope (L : ℕ) [NeZero L] :=
  max ((|periodCost L|+1)*exp (1/2)) (∑' v, gauss (1/2) v)

theorem heat_global (hf : IsBinary f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |heat n (periodicLift f) t| ≤ envelope L * exp (-t*(1/2)) := by
  rcases le_total t 1 with hu|hu
  · refine (heat_low hf n ht hu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    rw [mul_assoc,←exp_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith))
  · exact (heat_high hf.periodicLift n hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

end Stripe.NeutralBox
