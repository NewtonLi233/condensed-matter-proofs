import Stripe.AtomicLawPhase
import Stripe.NeutralLawExamples

/-!
# Explicit stationary laws attaining the atomic minima

Uniform translation of any listed pattern realizes the corresponding
density and law energy. This includes the paired branch when the K
eigenvalue is negative and both branches at the crossing.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → Site → ℝ} {R m : ℕ} {V : Site → ℝ}

theorem StationaryBinary.capped (h : StationaryBinary μ F) (hR : 1 ≤ R) :
    OccupationLaw μ F R := by
  refine ⟨hR,?_,?_,h.coord,h.mean,h.pair⟩
  · intro ω x
    rcases h.binary ω x with he|he
    · exact ⟨0,by simpa using he⟩
    · exact ⟨1,by simpa using he⟩
  · intro ω x
    exact ((h.binary ω).bounds x).2.trans (Nat.one_le_cast.mpr hR)

theorem shifted_two {L : ℕ} [NeZero L] {f : Cell L → ℝ} (hf : IsTwoFlavor f) :
    OccupationLaw (uniformCell L) (shiftField f) 2 := by
  refine ⟨by decide,fun _ _ => hf.1 _,?_,fun _ => measurable_of_finite _,?_,?_⟩
  · intro p x
    rw [Nat.cast_ofNat]
    exact hf.2 _
  · intro p
    simpa only [lawDensity,add_zero] using shifted_observable f (fun g => g 0) p
  · intro p q
    simpa only [lawPair,add_zero,add_sub_cancel] using
      shifted_observable f (fun g => g 0 * g (q-p)) p

theorem atomic_quarter_attained (hV : ClassAdmissible V) (hR : 1 ≤ R)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) {A : Motif} (hA : A ∈ motifs m) :
    OccupationLaw (uniformCell 2) (shiftField (localOcc A)) R ∧
    lawDensity (uniformCell 2) (shiftField (localOcc A)) = refDensity m ∧
    lawEnergy (uniformCell 2) (shiftField (localOcc A)) V = refEnergy V m := by
  obtain ⟨h,hd,hr⟩ := uniform_motif h1 h3 hA
  exact ⟨h.capped hR,hd,(h.of_crystals hV.1 hV.2.1 h1 h3 hr).2⟩

theorem atomic_third_attained (hV : KAdmissible V) (hR : 1 ≤ R)
    {A : KMotif} (hA : A ∈ kMotifs m) :
    let G := shiftField (kLiftOcc (dvd_refl 3) A)
    OccupationLaw (uniformCell 3) G R ∧ lawDensity (uniformCell 3) G = kDensity m ∧
      lawEnergy (uniformCell 3) G V = kEnergy V m := by
  obtain ⟨h,hd,hr⟩ := uniform_kMotif hA
  exact ⟨h.capped hR,hd,(h.kLaw_of_crystals hV.1 hr).2⟩

theorem two_flavor_law_attained (hV : KAdmissible V)
    {f : Cell 3 → ℝ} (hf : f ∈ twoFlavorPatterns V (dvd_refl 3)) :
    OccupationLaw (uniformCell 3) (shiftField f) 2 ∧
    lawDensity (uniformCell 3) (shiftField f) = kDensity 2 ∧
    lawEnergy (uniformCell 3) (shiftField f) V = twoFlavorEnergy V 2 ∧
    TwoFlavorLawCrystals (uniformCell 3) (shiftField f) V := by
  obtain ⟨hb,hd,he⟩ := twoFlavor_attains _ hV hf
  have h := shifted_two hb
  have hρ := (shifted_density f).trans hd
  have hE : lawEnergy (uniformCell 3) (shiftField f) V = twoFlavorEnergy V 2 := by
    rw [shifted_energy,he,mul_div_cancel_left₀ _ (volume_pos _).ne']
  exact ⟨h,hρ,hE,(h.two_thirds hV hρ).2.mp hE⟩

end Stripe
