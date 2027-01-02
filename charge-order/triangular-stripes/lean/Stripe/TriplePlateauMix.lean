import Stripe.TripleCharge
import Stripe.TripleSecants
import Stripe.TripleMix

/-!
# A uniform positive plateau for mixtures of full kernels

One pair of constants per filling works simultaneously for every period
and every nonnegative integer occupation. Integrating the secant inequalities
does not require measurability of the supporting slope, its positive margin,
or the depth of an iterated triangle certificate.
-/
noncomputable section
namespace Stripe
open MeasureTheory

structure AtomicSample where
  side : ℕ
  nz : NeZero side
  field : Cell side → ℝ
  occ : IsOccupation field

namespace AtomicSample

def displacement (m : ℕ) (p : AtomicSample) : ℝ :=
  letI := p.nz
  volume p.side * (density p.field - refDensity m)

def penalty (m : ℕ) (p : AtomicSample) : ℝ :=
  letI := p.nz
  volume p.side * |density p.field - refDensity m| + defects p.field + doublons p.field

def excess (V : Site → ℝ) (m : ℕ) (p : AtomicSample) : ℝ :=
  letI := p.nz
  energy V p.field - volume p.side * refEnergy V m

theorem penalty_nonneg (m : ℕ) (p : AtomicSample) : 0 ≤ penalty m p := by
  letI := p.nz
  exact add_nonneg (add_nonneg (mul_nonneg (volume_pos _).le (abs_nonneg _))
    (defects_nonneg _)) p.occ.doublons_nonneg

theorem left {m : ℕ} (h1 : 1 ≤ m) : ∃ p, displacement m p < 0 := by
  have hf : IsBinary (fun _ : Cell 1 => (0:ℝ)) := fun _ => Or.inl rfl
  refine ⟨⟨1,inferInstance,_,hf.occupation⟩,?_⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h1
  simp only [displacement,density,Finset.sum_const_zero,zero_div,volume_eq,refDensity,
    Nat.cast_one,one_pow,one_mul]
  linarith only [hm]

theorem right {m : ℕ} (h3 : m ≤ 3) : ∃ p, 0 < displacement m p := by
  have hf : IsBinary (fun _ : Cell 1 => (1:ℝ)) := fun _ => Or.inr rfl
  refine ⟨⟨1,inferInstance,_,hf.occupation⟩,?_⟩
  have hm : (m:ℝ) ≤ 3 := by exact_mod_cast h3
  have hd : density (fun _ : Cell 1 => (1:ℝ)) = 1 := by
    rw [density,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact div_self (volume_pos _).ne'
  change 0 < volume 1 * (density (fun _ : Cell 1 => (1:ℝ)) - refDensity m)
  rw [hd,refDensity]
  exact mul_pos (volume_pos _) (by linarith only [hm])

theorem plateau_iff (V : Site → ℝ) (m : ℕ) (c w : ℝ) :
    AtomicPlateau V (refDensity m) (refEnergy V m) c w ↔
      ∀ p, c * displacement m p + w * penalty m p ≤ excess V m p := by
  constructor
  · intro h p
    letI := p.nz
    unfold displacement penalty excess
    linarith only [h p.occ]
  · intro h L _ f hf
    have he := h ⟨L,inferInstance,f,hf⟩
    simp only [displacement,penalty,excess] at he
    linarith only [he]

end AtomicSample

variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}
variable {d ξ h : ℝ}

theorem Widths.quarter_gaps (r : Widths V μ W)
    (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (hg : ∀ t : ℝ, 0 < t → QuarterGaps (gauss t)) : QuarterGaps V := by
  intro m h1 h3
  let F := fun (p : AtomicSample) t => AtomicSample.excess (gauss t) m p
  have hi (p : AtomicSample) : Integrable (fun t => W t * F p t) μ ∧
      (∫ t, W t * F p t ∂μ) = AtomicSample.excess V m p := by
    letI := p.nz
    exact r.full_excess h₀ p.field m
  have hl (t : ℝ) (ht : 0 < t) : ∃ c w : ℝ, 0 < w ∧ ∀ p,
      c * AtomicSample.displacement m p + w * AtomicSample.penalty m p ≤ F p t := by
    obtain ⟨c,w,hw,hp⟩ := hg t ht m h1 h3
    exact ⟨c,w,hw,(AtomicSample.plateau_iff _ _ _ _).mp hp⟩
  obtain ⟨c,w,hw,hp⟩ := r.uniform_slope (AtomicSample.displacement m) (AtomicSample.penalty m)
    (AtomicSample.excess V m) F (AtomicSample.left h1) (AtomicSample.right h3)
    (AtomicSample.penalty_nonneg m) hi hl
  exact ⟨c,w,hw,(AtomicSample.plateau_iff _ _ _ _).mpr hp⟩

theorem Widths.atomic_five_gaps (r : Widths V μ W)
    (h₀ : Integrable W μ ∧ V 0 = ∫ t, W t ∂μ)
    (hg : ∀ t : ℝ, 0 < t → QuarterGaps (gauss t)) : AtomicFiveGaps V :=
  ⟨r.quarter_gaps h₀ hg,third_gaps r.k_admissible (r.full_corner_pos h₀)⟩

theorem full_measure_hubbard_gaps (μ : Measure ℝ) (hpos : ∀ᵐ t ∂μ, 0 < t)
    (hs : Summable V) (hne : 0 < V (1,0))
    (hv : ∀ w : Site, Integrable (fun t => gauss t w) μ ∧ V w = ∫ t, gauss t w ∂μ)
    (hg : ∀ t : ℝ, 0 < t → QuarterGaps (gauss t)) : AtomicFiveGaps V := by
  have r : Widths V μ (fun _ => 1) := by
    refine ⟨hs,hne,?_,?_⟩
    · filter_upwards [hpos] with t ht using ⟨ht,zero_le_one⟩
    · intro w _
      simpa only [one_mul] using hv w
  refine r.atomic_five_gaps ?_ hg
  simpa [gauss,Q] using hv 0

theorem smeared_hubbard_gaps (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1) (hh : 0 < h)
    (hg : ∀ t : ℝ, 0 < t → QuarterGaps (gauss t)) :
    AtomicFiveGaps (smearedGate d ξ h) :=
  full_measure_hubbard_gaps (Smear.mix d ξ h) ((Smear.mix_positive hh d ξ).mono fun _ ht => ht.1)
    (smearedGate_summable hd h0 h1 hh) (smearedGate_pos hd h0 h1 hh _)
    (Smear.mix_rep hd h0 h1 hh) hg

end Stripe
