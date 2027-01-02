import Stripe.NeutralLaw

/-!
# Explicit invariant probability laws attaining the five minima

A uniformly shifted periodic configuration is a stationary law. The
argument works on every finite torus and for every real test observable
of the infinite field, and realizes each individual reference orbit.
-/
noncomputable section
namespace Stripe
open MeasureTheory Filter Topology
open scoped ENNReal
variable {L : ℕ} [NeZero L] {m : ℕ} {s : ℝ}

def uniformCell (L : ℕ) [NeZero L] : Measure (Cell L) :=
  (Fintype.card (Cell L) : ℝ≥0∞)⁻¹ • Measure.count

instance uniformCell_prob (L : ℕ) [NeZero L] : IsProbabilityMeasure (uniformCell L) := by
  constructor
  rw [uniformCell,Measure.smul_apply,smul_eq_mul,Measure.count_univ]
  have he : (↑(ENat.card (Cell L)) : ℝ≥0∞) = (Fintype.card (Cell L) : ℝ≥0∞) := by simp
  rw [he]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

theorem cell_expectation (f : Cell L → ℝ) :
    (∫ p, f p ∂uniformCell L) = (∑ p, f p) / volume L := by
  rw [uniformCell,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,volume,div_eq_mul_inv,mul_comm]

def shiftField (f : Cell L → ℝ) (p : Cell L) (x : Site) : ℝ := f (p+red L x)

theorem shifted_observable (f : Cell L → ℝ) (φ : (Site → ℝ) → ℝ) (v : Site) :
    (∫ p, φ (fun x => shiftField f p (v+x)) ∂uniformCell L) =
      ∫ p, φ (shiftField f p) ∂uniformCell L := by
  rw [cell_expectation,cell_expectation,← sum_shift (fun p => φ (shiftField f p)) (red L v)]
  unfold shiftField
  simp only [red_add_box,add_assoc]

theorem shifted_binary {f : Cell L → ℝ} (hf : IsBinary f) :
    StationaryBinary (uniformCell L) (shiftField f) := by
  refine ⟨fun _ _ => hf _,fun _ => measurable_of_finite _,?_,?_⟩
  · intro p
    simpa only [lawDensity,add_zero] using shifted_observable f (fun g => g 0) p
  · intro p q
    simpa only [lawPair,add_zero,add_sub_cancel] using
      shifted_observable f (fun g => g 0 * g (q-p)) p

theorem shifted_density (f : Cell L → ℝ) :
    lawDensity (uniformCell L) (shiftField f) = density f := by
  rw [lawDensity,cell_expectation]
  simp only [shiftField,density,red,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
    show ((0,0):Cell L) = 0 from rfl,add_zero]

theorem shifted_energy (f : Cell L → ℝ) (V : Site → ℝ) :
    lawEnergy (uniformCell L) (shiftField f) V = energy V f / volume L := by
  unfold lawEnergy energy
  rw [← tsum_div_const]
  apply tsum_congr
  intro v
  rw [lawPair,cell_expectation]
  simp only [shiftField,corr,red,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
    show ((0,0):Cell L) = 0 from rfl,add_zero,mul_div_assoc]

theorem uniform_motif (h1 : 1 ≤ m) (h3 : m ≤ 3) {A : Motif} (hA : A ∈ motifs m) :
    StationaryBinary (uniformCell 2) (shiftField (localOcc A)) ∧
    lawDensity (uniformCell 2) (shiftField (localOcc A)) = refDensity m ∧
    LawCrystals (uniformCell 2) (shiftField (localOcc A)) m := by
  have h := shifted_binary (localOcc_binary A)
  have hd : lawDensity (uniformCell 2) (shiftField (localOcc A)) = refDensity m := by
    rw [shifted_density,localOcc_density,motif_mem.mp hA]
    rfl
  refine ⟨h,hd,?_⟩
  apply (law_ground_state_iff h (gauss_summable zero_lt_one) (gauss_equalM _)
    (gaussian_certificate zero_lt_one) h1 h3 hd).mp
  rw [shifted_energy,energy_periodTwo (gauss_summable zero_lt_one) (gauss_equalM _)
    (localOcc_binary A) (localOcc_period A),mul_div_cancel_left₀ _ (volume_pos _).ne',
    localOcc_density,motif_mem.mp hA]
  rfl

theorem uniform_kMotif {A : KMotif} (hA : A ∈ kMotifs m) :
    StationaryBinary (uniformCell 3) (shiftField (kLiftOcc (dvd_refl 3) A)) ∧
    lawDensity (uniformCell 3) (shiftField (kLiftOcc (dvd_refl 3) A)) = kDensity m ∧
    KLawCrystals (uniformCell 3) (shiftField (kLiftOcc (dvd_refl 3) A)) m := by
  have hb := kLiftOcc_binary (dvd_refl 3) A
  have h := shifted_binary hb
  have hl := kLiftOcc_loss (dvd_refl 3) A
  rw [kMotifs_mem.mp hA] at hl
  have hd : lawDensity (uniformCell 3) (shiftField (kLiftOcc (dvd_refl 3) A)) =
      kDensity m := (shifted_density _).trans (kLoss_density _ _ hl)
  refine ⟨h,hd,?_⟩
  apply (kLaw_ground_state_iff h (corner_admissible zero_lt_one) hd).mp
  rw [shifted_energy,kEnergy_exact (gauss_summable zero_lt_one) hb hl,
    mul_div_cancel_left₀ _ (volume_pos _).ne']

theorem neutralLaw_attained (hs : 0 < s) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    {A : Motif} (hA : A ∈ motifs m) :
    Tendsto (neutralLawCut (uniformCell 2) (shiftField (localOcc A)) s)
      atTop (𝓝 (neutralFloor s (refDensity m))) := by
  obtain ⟨h,_,hr⟩ := uniform_motif h1 h3 hA
  exact h.neutralLaw_crystal hs h1 h3 hr

theorem kNeutralLaw_attained (hs : 0 < s) {A : KMotif} (hA : A ∈ kMotifs m) :
    Tendsto (neutralLawCut (uniformCell 3) (shiftField (kLiftOcc (dvd_refl 3) A)) s)
      atTop (𝓝 (kNeutralFloor s m)) := by
  obtain ⟨h,_,hr⟩ := uniform_kMotif hA
  exact h.kNeutralLaw_crystal hs hr

end Stripe
