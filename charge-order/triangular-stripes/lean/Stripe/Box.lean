import Stripe.BoxPeriodic

/-!
# Achieved thermodynamic minima in the open-boundary formulation

The competing field may be chosen anew for each size. The reference
crystal has a genuine limiting energy density and remains optimal against
all such sequences. This statement deliberately permits zero-density defects.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology

variable {V : Site → ℝ} {a b : ℝ}

theorem localOcc_eq_lift (A : Motif) : localOcc A = liftOcc (dvd_refl 2) A := by
  funext p
  have he : parity (dvd_refl 2) p = p := by
    change (ZMod.castHom (dvd_refl 2) (ZMod 2) p.1,
      ZMod.castHom (dvd_refl 2) (ZMod 2) p.2) = p
    rw [ZMod.castHom_self]
    rfl
  exact congrArg (localOcc A) he.symm

theorem localOcc_binary (A : Motif) : IsBinary (localOcc A) := by
  rw [localOcc_eq_lift]
  exact liftOcc_binary _ _

theorem localOcc_period (A : Motif) : periodTwo (localOcc A) := by
  rw [localOcc_eq_lift]
  exact liftOcc_period _ _

theorem localOcc_density (A : Motif) : density (localOcc A) = (A.card : ℝ)/4 := by
  rw [localOcc_eq_lift]
  exact liftOcc_density _ _

/-- Exact density and energy limits of every reference crystal along all integer sides. -/
theorem box_crystal (hs : Summable V) (hm : equalM V) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3)
    {A : Motif} (hA : A ∈ motifs m) (a : ℝ) :
    Tendsto (fun n => openDensity n (periodicLift (localOcc A))) atTop (𝓝 ((m:ℝ)/4)) ∧
    Tendsto (fun n => openEnergy n V (periodicLift (localOcc A))) atTop
      (𝓝 (gasFloor V a ((m:ℝ)/4))) := by
  have h := localOcc_binary A
  have hd : density (localOcc A) = (m:ℝ)/4 :=
    (localOcc_density A).trans (by rw [motif_mem.mp hA])
  have hh : commensurate (density (localOcc A)) := by
    rw [hd]
    exact quarter_commensurate h1 h3
  have hlim := periodic_openEnergy hs h
  rw [energy_at_floor hs hm h (localOcc_period A) hh a,
    mul_div_cancel_left₀ _ (volume_pos _).ne',hd] at hlim
  exact ⟨by rw [← hd]; exact periodic_openDensity h,hlim⟩

def OpenMinimizes (V : Site → ℝ) (ν : ℝ) (η : Site → ℝ) : Prop :=
  BinaryField η ∧ Tendsto (fun n => openDensity n η) atTop (𝓝 ν) ∧
    ∀ u : ℕ → Site → ℝ, (∀ n, BinaryField (u n)) →
      Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν) →
      liminf (fun n => openEnergy n V η) atTop ≤
      liminf (fun n => openEnergy n V (u n)) atTop

theorem box_minimizer (hs : Summable V) (hm : equalM V) (hc : Certificate V)
    {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) {A : Motif} (hA : A ∈ motifs m) :
    OpenMinimizes V ((m:ℝ)/4) (periodicLift (localOcc A)) := by
  obtain ⟨a,b,ha,hb,hsup⟩ := hc
  obtain ⟨hd,he⟩ := box_crystal hs hm h1 h3 hA a
  refine ⟨(localOcc_binary A).periodicLift,hd,?_⟩
  intro u hu hu'
  rw [he.liminf_eq]
  exact box_liminf hs ha.le hb.le hsup hu hu'

theorem box_ground_states (hs : Summable V) (hm : equalM V) (hc : Certificate V) :
    (∀ A ∈ singleMotifs, OpenMinimizes V (1/4) (periodicLift (localOcc A))) ∧
    (∀ A ∈ stripeMotifs, OpenMinimizes V (1/2) (periodicLift (localOcc A))) ∧
    (∀ A ∈ tripleMotifs, OpenMinimizes V (3/4) (periodicLift (localOcc A))) := by
  rw [← motifs_one,← motifs_two,← motifs_three]
  refine ⟨?_,?_,?_⟩
  · intro A hA
    simpa only [Nat.cast_one] using box_minimizer hs hm hc (by decide) (by decide) hA
  · intro A hA
    simpa only [show ((2:ℕ):ℝ)/4 = 1/2 by norm_num] using
      box_minimizer hs hm hc (by decide) (by decide) hA
  · intro A hA
    simpa only [Nat.cast_ofNat] using box_minimizer hs hm hc (by decide) (by decide) hA

end Stripe
