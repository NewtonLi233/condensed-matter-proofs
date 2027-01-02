import Stripe.NeutralBoxDipole
import Stripe.BoxPositive

/-!
# Centered translation differences on arbitrary boxes

Every uncompensated boundary piece, including the change of the
empirical mean, has total absolute mass bounded by a constant times
the side length. Only the trivial Gaussian bound is needed for these
pieces. Positive definiteness controls their cross terms with dipoles.
-/
noncomputable section
namespace Stripe.NeutralBox
open Real Finset

def width (v : Site) : ℝ := ((v.1.natAbs + v.2.natAbs : ℕ):ℝ)

def lost (n : ℕ) (v x : Site) : ℝ := if x+v ∉ boxSites n then 1 else 0

def drift (n : ℕ) (η : Site → ℝ) (v : Site) :=
  boxMean n (fun x => η (x+v)) - boxMean n η

def shift (n : ℕ) (η : Site → ℝ) (v x : Site) :=
  η x - η (x+v) + drift n η v

def rest (n : ℕ) (η : Site → ℝ) (v x : Site) :=
  shift n η v x - dipole n η v x

theorem lost_sum (n : ℕ) (v : Site) :
    ∑ x ∈ boxSites n, lost n v x ≤ width v * ((n+1:ℕ):ℝ) := by
  unfold lost width
  rw [Finset.sum_boole]
  exact_mod_cast box_miss_card n v

theorem drift_sum {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site) :
    ∑ _x ∈ boxSites n, |drift n η v| ≤ width v * ((n+1:ℕ):ℝ) := by
  have he : |drift n η v| ≤ width v / ((n+1:ℕ):ℝ) :=
    (boxMean_shift_error h n v).trans (min_le_right _ _)
  rw [Finset.sum_const,nsmul_eq_mul,←boxVolume_eq]
  refine (mul_le_mul_of_nonneg_left he (boxVolume_pos n).le).trans_eq ?_
  rw [boxVolume,volume_eq]
  have hv : ((n+1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp
  ring

theorem rest_bound {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v x : Site) :
    |rest n η v x| ≤ lost n (-v) x + lost n v x + |drift n η v| := by
  have hx := h.bounds x
  have hy := h.bounds (x+v)
  have h1 := le_abs_self (drift n η v)
  have h2 := neg_le_abs (drift n η v)
  simp only [rest,shift,dipole,head,lost,← sub_eq_add_neg,abs_le]
  split_ifs <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,h1,h2]

theorem rest_sum {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site) :
    ∑ x ∈ boxSites n, |rest n η v x| ≤ 3*width v * ((n+1:ℕ):ℝ) := by
  refine (Finset.sum_le_sum (fun x _ => rest_bound h n v x)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have he := lost_sum n (-v)
  rw [show width (-v) = width v by simp [width]] at he
  linarith only [he,lost_sum n v,drift_sum h n v]

theorem energy_mass (n : ℕ) (F : Site → ℝ) {t : ℝ} (ht : 0 < t) :
    openEnergy n (gauss t) F ≤ (∑ x ∈ boxSites n, |F x|)^2 / boxVolume n := by
  unfold openEnergy
  refine div_le_div_of_nonneg_right ?_ (boxVolume_pos n).le
  rw [sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hg : gauss t (y-x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (lattice_Q_nonneg _))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < gauss t (y-x) from exp_pos _),abs_mul]
  exact mul_le_of_le_one_left (by positivity) hg

theorem rest_energy {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site)
    {t : ℝ} (ht : 0 < t) :
    openEnergy n (gauss t) (rest n η v) ≤ (3*width v)^2 := by
  refine (energy_mass _ _ ht).trans ?_
  rw [div_le_iff₀ (boxVolume_pos _),boxVolume,volume_eq,←mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (rest_sum h n v) 2

theorem quadratic_split (n : ℕ) (F D : Site → ℝ) {t : ℝ} (ht : 0 < t) :
    openEnergy n (gauss t) F ≤ 2 * openEnergy n (gauss t) D +
      2 * openEnergy n (gauss t) (fun x => F x - D x) := by
  have he : 2 * openEnergy n (gauss t) D +
      2 * openEnergy n (gauss t) (fun x => F x - D x) - openEnergy n (gauss t) F =
      openEnergy n (gauss t) (fun x => F x - 2*D x) := by
    simp only [openEnergy,←mul_div_assoc,←add_div,←sub_div,Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  exact sub_nonneg.mp (he.symm ▸ open_gaussian_nonneg n ht (fun x => F x - 2*D x))

def shiftCost (v : Site) := 16*(Q v:ℝ)*theta 1 0 0 + 2*(3*width v)^2

theorem shift_bound {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    openEnergy n (gauss t) (shift n η v) ≤ shiftCost v := by
  refine (quadratic_split n _ (dipole n η v) ht).trans ?_
  change 2*_ + 2 * openEnergy n (gauss t) (rest n η v) ≤ _
  unfold shiftCost
  linarith only [dipole_bound h n v ht hu, rest_energy h n v ht]

end Stripe.NeutralBox
