import Stripe.NeutralBoxCorner
import Stripe.NeutralBoxPeriodic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Open-boundary thermodynamic minimizers with empirical neutralization

All inverse powers s > 0 and all integer side lengths are included.
The competing configuration may change freely at every size. The
extended-real liminf includes energy sequences diverging to +∞.
-/
noncomputable section
namespace Stripe
open Filter Topology
variable {s ν : ℝ} {m : ℕ} {u : ℕ → Site → ℝ} {side : ℕ → ℕ}

theorem neutral_box_liminf_ereal (hs : 0 < s) (hside : Tendsto side atTop atTop)
    (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity (side n) (u n)) atTop (𝓝 ν))
    (hc : commensurate ν) :
    (neutralFloor s ν : EReal) ≤ liminf (fun n => (neutralOpenEnergy s (side n) (u n) -
      neutralConstant s * openDefects (side n) (u n) : ℝ) : ℕ → EReal) atTop := by
  have hcont : Continuous (neutralBulk s) := by
    unfold neutralBulk neutralFloor nnFloor
    fun_prop
  have hl := ((hcont.tendsto ν).comp hd).sub
    ((neutralSurface_limit (4*neutralSlope s + 16*neutralConstant s)).comp hside)
  rw [sub_zero,neutralBulk_eq s hc] at hl
  refine (EReal.tendsto_coe.mpr hl).liminf_eq.symm.le.trans (liminf_le_liminf ?_)
  apply Eventually.of_forall
  intro n
  apply EReal.coe_le_coe_iff.mpr
  exact le_sub_iff_add_le.mpr (neutral_box_surface hs (h n) (side n))

theorem kNeutral_box_liminf_ereal (hs : 0 < s) (hside : Tendsto side atTop atTop)
    (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity (side n) (u n)) atTop (𝓝 (kDensity m))) :
    (kNeutralFloor s m : EReal) ≤ liminf (fun n => (neutralOpenEnergy s (side n) (u n) -
      kNeutralMargin s/4 * kOpenLoss (side n) (u n) m : ℝ) : ℕ → EReal) atTop := by
  have hc : Continuous (kNeutralBoxBase s m) := by
    unfold kNeutralBoxBase
    fun_prop
  have hl := ((hc.tendsto (kDensity m)).comp hd).sub
    ((neutralSurface_limit (4*kNeutralMargin s)).comp hside)
  rw [sub_zero,show kNeutralBoxBase s m (kDensity m) = kNeutralFloor s m by
    simp [kNeutralBoxBase]] at hl
  refine (EReal.tendsto_coe.mpr hl).liminf_eq.symm.le.trans (liminf_le_liminf ?_)
  apply Eventually.of_forall
  intro n
  apply EReal.coe_le_coe_iff.mpr
  exact le_sub_iff_add_le.mpr (kNeutral_box_surface hs (h n) m (side n))

def NeutralOpenMinimizes (s ν E : ℝ) (η : Site → ℝ) : Prop :=
  BinaryField η ∧ Tendsto (fun n => openDensity n η) atTop (𝓝 ν) ∧
  Tendsto (fun n => neutralOpenEnergy s n η) atTop (𝓝 E) ∧
  ∀ (side : ℕ → ℕ) (u : ℕ → Site → ℝ), Tendsto side atTop atTop →
    (∀ n, BinaryField (u n)) →
    Tendsto (fun n => openDensity (side n) (u n)) atTop (𝓝 ν) →
    (E:EReal) ≤ liminf (fun n => (neutralOpenEnergy s (side n) (u n) : EReal)) atTop

theorem neutral_box_minimizer (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    {A : Motif} (hA : A ∈ motifs m) :
    NeutralOpenMinimizes s ((m:ℝ)/4) (neutralFloor s ((m:ℝ)/4)) (periodicLift (localOcc A)) := by
  have h := localOcc_binary A
  have hd : density (localOcc A) = (m:ℝ)/4 :=
    (localOcc_density A).trans (by rw [motif_mem.mp hA])
  have hlim := neutral_periodic_open hs h
  rw [neutral_periodTwo h (localOcc_period A),hd] at hlim
  refine ⟨h.periodicLift, by rw [←hd]; exact periodic_openDensity h,hlim,?_⟩
  intro side u hside hu hud
  refine (neutral_box_liminf_ereal hs hside hu hud (quarter_commensurate h1 h3)).trans
    (liminf_le_liminf ?_)
  exact Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (sub_le_self _
    (mul_nonneg (neutralConstant_pos hs).le (openDefects_nonneg _ _)))

theorem kNeutral_box_minimizer (hs : 0 < s) {A : KMotif} (hA : A ∈ kMotifs m) :
    NeutralOpenMinimizes s (kDensity m) (kNeutralFloor s m) (kOcc A) := by
  let hL : 3 ∣ 3 := dvd_refl _
  have hb := kLiftOcc_binary hL A
  have hl := kLiftOcc_loss hL A
  rw [kMotifs_mem.mp hA] at hl
  have hd := periodic_openDensity hb
  have he := neutral_periodic_open hs hb
  have hp : periodicLift (kLiftOcc hL A) = kOcc A := funext (kLiftOcc_red hL A)
  rw [hp,kLoss_density _ _ hl] at hd
  rw [hp,kNeutral_exact hb hl] at he
  refine ⟨kOcc_binary A,hd,he,?_⟩
  intro side u hside hu hud
  refine (kNeutral_box_liminf_ereal hs hside hu hud).trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (sub_le_self _
    (mul_nonneg (div_nonneg (kNeutralMargin_pos hs).le (by norm_num)) (kOpenLoss_nonneg _ _ _)))

/-- Five commensurate sectors, attained on the entire open-box sequence. -/
theorem neutral_box_ground_states (hs : 0 < s) :
    (∀ A ∈ singleMotifs, NeutralOpenMinimizes s (1/4) (neutralFloor s (1/4))
      (periodicLift (localOcc A))) ∧
    (∀ A ∈ stripeMotifs, NeutralOpenMinimizes s (1/2) (neutralFloor s (1/2))
      (periodicLift (localOcc A))) ∧
    (∀ A ∈ tripleMotifs, NeutralOpenMinimizes s (3/4) (neutralFloor s (3/4))
      (periodicLift (localOcc A))) ∧
    (∀ A ∈ kMotifs 1, NeutralOpenMinimizes s (1/3) (kNeutralFloor s 1) (kOcc A)) ∧
    (∀ A ∈ kMotifs 2, NeutralOpenMinimizes s (2/3) (kNeutralFloor s 2) (kOcc A)) := by
  rw [← motifs_one,← motifs_two,← motifs_three]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A hA
    simpa only [Nat.cast_one] using neutral_box_minimizer hs (by decide) (by decide) hA
  · intro A hA
    simpa only [show ((2:ℕ):ℝ)/4 = 1/2 by norm_num] using
      neutral_box_minimizer hs (by decide) (by decide) hA
  · intro A hA
    simpa only [Nat.cast_ofNat] using neutral_box_minimizer hs (by decide) (by decide) hA
  · intro A hA
    simpa only [kDensity,Nat.cast_one] using kNeutral_box_minimizer hs hA
  · intro A hA
    simpa only [kDensity,Nat.cast_ofNat] using kNeutral_box_minimizer hs hA

end Stripe
