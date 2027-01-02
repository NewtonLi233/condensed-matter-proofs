import Stripe.Box
import Stripe.NeutralBound

/-!
# Open boxes for inverse powers with the empirical neutralizing background

The physical energy is a finite sum over distinct sites in [0,n]².
The inverse power at zero is zero by the real-power convention. Its
Mellin representation below explicitly removes the diagonal first.
-/
noncomputable section
namespace Stripe
open Real Finset MeasureTheory Set

def openContrast (n : ℕ) (η : Site → ℝ) (x : Site) := η x - openDensity n η

def neutralOpenEnergy (s : ℝ) (n : ℕ) (η : Site → ℝ) :=
  openEnergy n (powerLaw s) (openContrast n η) / 2

namespace NeutralBox
variable {s t : ℝ} {η : Site → ℝ}

def kernel (t : ℝ) (v : Site) := if v = 0 then 0 else gauss t v

def heat (n : ℕ) (η : Site → ℝ) (t : ℝ) :=
  openEnergy n (kernel t) (openContrast n η)

theorem density_bounds (h : BinaryField η) (n : ℕ) :
    0 ≤ openDensity n η ∧ openDensity n η ≤ 1 :=
  ⟨boxMean_nonneg _ (fun x => (h.bounds x).1), boxMean_le_one _ (fun x => (h.bounds x).2)⟩

theorem contrast_bound (h : BinaryField η) (n : ℕ) (x : Site) : |openContrast n η x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := density_bounds h n
  obtain ⟨hx,hx'⟩ := h.bounds x
  rw [openContrast,abs_le]
  constructor <;> linarith

theorem contrast_sq (h : BinaryField η) (n : ℕ) :
    (∑ x ∈ boxSites n, openContrast n η x * openContrast n η x) / boxVolume n =
      openDensity n η * (1-openDensity n η) := by
  have he (x : Site) : openContrast n η x * openContrast n η x =
      (1-2*openDensity n η) * η x + (openDensity n η)^2 := by
    unfold openContrast
    rcases h x with hx|hx <;> rw [hx] <;> ring
  have hs : ∑ x ∈ boxSites n, η x = openDensity n η * boxVolume n :=
    (div_mul_cancel₀ _ (boxVolume_pos _).ne').symm
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    ←boxVolume_eq,hs,div_eq_iff (boxVolume_pos n).ne']
  ring

theorem heat_eq (h : BinaryField η) (n : ℕ) (t : ℝ) :
    heat n η t = openEnergy n (gauss t) (openContrast n η) -
      openDensity n η * (1-openDensity n η) := by
  let c := openContrast n η
  have he (x y : Site) : kernel t (y-x) * (c x * c y) =
      gauss t (y-x) * (c x * c y) - if y=x then c x * c x else 0 := by
    by_cases hy : y=x
    · simp [hy,kernel,gauss,Q]
    · rw [kernel,if_neg (sub_ne_zero.mpr hy),if_neg hy,sub_zero]
  have hrow (x : Site) (hx : x ∈ boxSites n) :
      ∑ y ∈ boxSites n, kernel t (y-x) * (c x * c y) =
        (∑ y ∈ boxSites n, gauss t (y-x) * (c x * c y)) - c x * c x := by
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos hx]
  rw [heat,openEnergy,Finset.sum_congr rfl hrow,Finset.sum_sub_distrib,sub_div]
  exact congrArg (_ - ·) (contrast_sq h n)

theorem kernel_transform (hs : 0 < s) (v : Site) :
    IntegrableOn (fun t => powerWeight s t * kernel t v) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, powerWeight s t * kernel t v) = powerLaw s v := by
  by_cases hv : v = 0
  · subst v
    simp [kernel,powerLaw_zero hs]
  simp only [kernel,if_neg hv]
  exact ⟨(power_offsite hs v hv).1,(power_offsite hs v hv).2.symm⟩

theorem heat_transform (hs : 0 < s) (n : ℕ) (η : Site → ℝ) :
    IntegrableOn (fun t => powerWeight s t * heat n η t) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, powerWeight s t * heat n η t) = 2*neutralOpenEnergy s n η := by
  let c := openContrast n η
  let F := fun (x y : Site) (t : ℝ) => powerWeight s t * kernel t (y-x) * (c x * c y)
  have hi (x y : Site) (_ : y ∈ boxSites n) : IntegrableOn (F x y) (Ioi 0) :=
    Integrable.mul_const (kernel_transform hs _).1 _
  have hr (x : Site) (_ : x ∈ boxSites n) :
      IntegrableOn (fun t => ∑ y ∈ boxSites n, F x y t) (Ioi 0) :=
    integrable_finset_sum _ (hi x)
  have he (t : ℝ) : powerWeight s t * heat n η t =
      (∑ x ∈ boxSites n, ∑ y ∈ boxSites n, F x y t) / boxVolume n := by
    simp only [heat,openEnergy,F,c,←mul_div_assoc,Finset.mul_sum,mul_assoc]
  simp_rw [he]
  refine ⟨(integrable_finset_sum _ hr).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ hr,neutralOpenEnergy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold openEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finset_sum _ (hi x)]
  apply Finset.sum_congr rfl
  intro y _
  unfold F
  rw [integral_mul_const,(kernel_transform hs _).2]

theorem row_le {V : Site → ℝ} (hs : Summable V) (hp : ∀ z, 0 ≤ V z) (n : ℕ) (x : Site) :
    ∑ y ∈ boxSites n, V (y-x) ≤ ∑' v, V v := by
  have hj : Function.Injective (fun y : Site => y-x) := fun _ _ h => sub_left_injective h
  rw [←Finset.sum_image hj.injOn]
  exact hs.sum_le_tsum _ (fun v _ => hp v)

theorem bounded_energy {V f : Site → ℝ} (hs : Summable V) (hp : ∀ z, 0 ≤ V z)
    (hf : ∀ z, |f z| ≤ 1) (n : ℕ) : |openEnergy n V f| ≤ ∑' v, V v := by
  rw [openEnergy,abs_div,abs_of_pos (boxVolume_pos n),div_le_iff₀ (boxVolume_pos n),
    mul_comm _ (boxVolume n),boxVolume_eq,←nsmul_eq_mul,← Finset.sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (row_le hs hp n x))
  rw [abs_mul,abs_of_nonneg (hp _),abs_mul]
  apply mul_le_of_le_one_right (hp _)
  exact mul_le_one₀ (hf x) (abs_nonneg _) (hf y)

theorem theta_origin (t : ℝ) : theta t 0 0 = ∑' v, gauss t v := by simp [theta,symbol,phase]

theorem heat_high (h : BinaryField η) (n : ℕ) (ht : 1 ≤ t) :
    |heat n η t| ≤ (∑' v, gauss (1/2) v) * exp (-t*(1/2)) := by
  have hs := gauss_summable (show 0 < t by linarith)
  have hp (z : Site) : 0 ≤ kernel t z := by
    unfold kernel
    split
    · exact le_rfl
    · exact (exp_pos _).le
  have h0 : Summable (fun z : Site => if z = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 (1:ℝ)).summable
  have he : kernel t = fun z : Site => gauss t z - if z = 0 then 1 else 0 := by
    funext z
    by_cases hz : z=0 <;> simp [kernel,hz,gauss,Q]
  have hk : Summable (kernel t) := he.symm ▸ hs.sub h0
  refine (bounded_energy hk hp (contrast_bound h n) n).trans ?_
  rw [he,hs.tsum_sub h0,tsum_ite_eq,←theta_origin]
  exact (le_abs_self _).trans (Neutral.theta_high 0 0 ht)

end NeutralBox
end Stripe
