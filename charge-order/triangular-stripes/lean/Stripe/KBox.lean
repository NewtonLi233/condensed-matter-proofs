import Stripe.KGas
import Stripe.Box

/-!
# The three-colour ground states in open boxes

A pair of triangles is counted only when both forward primitive steps
and their sum remain in the box. This lower estimate retains the
bulk loss and a chemical-potential cusp at each target density.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology
variable {V η : Site → ℝ} {a ν : ℝ} {m : ℕ} {u : ℕ → Site → ℝ}

def kOpenLoss (n : ℕ) (η : Site → ℝ) (m : ℕ) : ℝ :=
  (∑ x ∈ boxSites n, if x+(1,1) ∈ boxSites n then triLoss η (1,0) (0,1) m x else 0) /
    boxVolume n

theorem kOpenLoss_nonneg (n : ℕ) (η : Site → ℝ) (m : ℕ) : 0 ≤ kOpenLoss n η m := by
  refine div_nonneg (sum_nonneg ?_) (boxVolume_pos n).le
  intro x _
  split
  · exact triLoss_nonneg _ _ _ _ _
  · exact le_rfl

theorem kOpenLoss_le (n : ℕ) (η : Site → ℝ) (m : ℕ) :
    kOpenLoss n η m ≤ kLoss (restrictBox n η) m / boxVolume n := by
  rw [kOpenLoss,kLoss,sum_on_box n]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (boxVolume_pos n).le
  intro x hx
  by_cases he : x+(1,1) ∈ boxSites n
  · have hu : x+(1,0) ∈ boxSites n := by
      simp only [boxSites_mem,Prod.fst_add,Prod.snd_add] at hx he ⊢
      omega
    have hv : x+(0,1) ∈ boxSites n := by
      simp only [boxSites_mem,Prod.fst_add,Prod.snd_add] at hx he ⊢
      omega
    have hw : x+(1,0)+(0,1) ∈ boxSites n := by
      rwa [add_assoc,show ((1,0):Site)+(0,1)=(1,1) by decide]
    have hq (p : Site) (hp : p ∈ boxSites n) :
        periodicLift (restrictBox n η) p = η p := congrArg η (boxPoint_red n hp)
    obtain ⟨ht,hd⟩ := kTri_red (restrictBox n η) x
    rw [if_pos he,triLoss,triLoss,← ht,← hd]
    simp only [triUp,triDown,hq _ hx,hq _ hu,hq _ hv,hq _ hw,le_refl]
  · rw [if_neg he]
    exact triLoss_nonneg _ _ _ _ _

def kLine (V : Site → ℝ) (a : ℝ) (m : ℕ) (ν : ℝ) : ℝ :=
  kEnergy V m + kSlope V a m * (ν-kDensity m) + kGamma V a * (ν-kDensity m)^2

theorem kBox_gap_bound (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (h : BinaryField η) (m n : ℕ) :
    kLine V a m (openDensity n η) + a/2 * kOpenLoss n η m ≤
      openEnergy n V η + boxError n V := by
  have hgap := div_le_div_of_nonneg_right (kFinite_gap hs hc (h.restrict n) m)
    (boxVolume_pos n).le
  rw [density_restrict,add_div,boxVolume,mul_div_cancel_left₀ _ (volume_pos _).ne',
    mul_div_assoc] at hgap
  have hx := mul_le_mul_of_nonneg_left (kOpenLoss_le n η m) (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))
  refine (add_le_add le_rfl hx).trans (hgap.trans ?_)
  have he := (abs_le.mp (box_energy_error hs h n)).1
  unfold boxVolume at he
  linarith only [he]

theorem kBox_plateau_bound (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (h : BinaryField η) (m n : ℕ) :
    kFloor V a m (openDensity n η) ≤ openEnergy n V η + boxError n V := by
  have hp := kFinite_plateau hs ha hc (h.restrict n) m
  rw [density_restrict] at hp
  have ht := div_le_div_of_nonneg_right hp (volume_pos (n+1)).le
  rw [mul_div_cancel_left₀ _ (volume_pos _).ne'] at ht
  have he := (abs_le.mp (box_energy_error hs h n)).1
  unfold boxVolume at he
  linarith only [ht,he]

theorem continuous_kLine (V : Site → ℝ) (a : ℝ) (m : ℕ) : Continuous (kLine V a m) := by
  unfold kLine
  fun_prop

theorem continuous_kFloor (V : Site → ℝ) (a : ℝ) (m : ℕ) : Continuous (kFloor V a m) := by
  unfold kFloor
  fun_prop

theorem kBox_liminf_penalty (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (h : ∀ n, BinaryField (u n)) (m : ℕ)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    kLine V a m ν ≤ liminf (fun n => openEnergy n V (u n) -
      a/2 * kOpenLoss n (u n) m) atTop := by
  have hlim := (((continuous_kLine V a m).tendsto ν).comp hd).sub (boxError_limit hs)
  rw [sub_zero] at hlim
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    linarith only [kBox_gap_bound hs ha hc (h n) m n]
  · apply IsBoundedUnder.isCoboundedUnder_ge
    refine isBoundedUnder_of_eventually_le (a := ∑' v, |V v|) ?_
    apply Eventually.of_forall
    intro n
    exact (sub_le_self _ (mul_nonneg (div_nonneg ha (by norm_num))
      (kOpenLoss_nonneg n _ _))).trans (openEnergy_le hs (h n) n)

theorem kBox_plateau (hs : Summable V) (ha : 0 ≤ a) (hc : KSupports V a)
    (h : ∀ n, BinaryField (u n)) (m : ℕ)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    kFloor V a m ν ≤ liminf (fun n => openEnergy n V (u n)) atTop := by
  have hlim := (((continuous_kFloor V a m).tendsto ν).comp hd).sub (boxError_limit hs)
  rw [sub_zero] at hlim
  refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge ?_)
  · apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    linarith only [kBox_plateau_bound hs ha hc (h n) m n]
  · exact (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => openEnergy_le hs (h n) n)).isCoboundedUnder_ge

theorem kBox_liminf (hV : KAdmissible V) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m))) :
    kEnergy V m ≤ liminf (fun n => openEnergy n V (u n)) atTop := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  simpa only [kFloor,sub_self,mul_zero,add_zero,abs_zero,zero_pow (by decide : 2 ≠ 0)]
    using kBox_plateau hs ha.le hc h m hd

theorem kBox_loss_vanish (hV : KAdmissible V) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 (kDensity m)))
    (he : Tendsto (fun n => openEnergy n V (u n)) atTop (𝓝 (kEnergy V m))) :
    Tendsto (fun n => kOpenLoss n (u n) m) atTop (𝓝 0) := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  have hlim := (((continuous_kLine V a m).tendsto _).comp hd).sub (boxError_limit hs)
  have hv : kLine V a m (kDensity m) = kEnergy V m := by simp [kLine]
  rw [sub_zero,hv] at hlim
  have ht := (he.sub hlim).div_const (a/2)
  rw [sub_self,zero_div] at ht
  refine squeeze_zero (fun n => kOpenLoss_nonneg n (u n) m) ?_ ht
  intro n
  simp only [Function.comp_apply]
  rw [le_div_iff₀ (div_pos ha (by norm_num : (0:ℝ)<2))]
  linarith only [kBox_gap_bound hs ha.le hc (h n) m n]

theorem kBox_crystal (hs : Summable V) {A : KMotif} (hA : A ∈ kMotifs m) :
    Tendsto (fun n => openDensity n (kOcc A)) atTop (𝓝 (kDensity m)) ∧
    Tendsto (fun n => openEnergy n V (kOcc A)) atTop (𝓝 (kEnergy V m)) := by
  let hL : 3 ∣ 3 := dvd_refl _
  have hb := kLiftOcc_binary hL A
  have hl := kLiftOcc_loss hL A
  rw [kMotifs_mem.mp hA] at hl
  have hd := periodic_openDensity hb
  have he := periodic_openEnergy hs hb
  have hp : periodicLift (kLiftOcc hL A) = kOcc A := funext (kLiftOcc_red hL A)
  rw [hp,kLoss_density _ _ hl] at hd
  rw [hp,kEnergy_exact hs hb hl,mul_div_cancel_left₀ _ (volume_pos _).ne'] at he
  exact ⟨hd,he⟩

theorem kBox_minimizer (hV : KAdmissible V) {A : KMotif} (hA : A ∈ kMotifs m) :
    OpenMinimizes V (kDensity m) (kOcc A) := by
  obtain ⟨hd,he⟩ := kBox_crystal hV.1 hA
  refine ⟨kOcc_binary A,hd,?_⟩
  intro u hu hu'
  rw [he.liminf_eq]
  exact kBox_liminf hV hu hu'

theorem kBox_ground_states (hV : KAdmissible V) :
    (∀ A ∈ kMotifs 1, OpenMinimizes V (1/3) (kOcc A)) ∧
    (∀ A ∈ kMotifs 2, OpenMinimizes V (2/3) (kOcc A)) := by
  constructor
  · intro A hA
    simpa only [kDensity,Nat.cast_one] using kBox_minimizer hV hA
  · intro A hA
    simpa only [kDensity,Nat.cast_ofNat] using kBox_minimizer hV hA

end Stripe
