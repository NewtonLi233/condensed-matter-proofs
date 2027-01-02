import Stripe.Sectors
import Stripe.Smear

/-!
# Particle-hole symmetry of the canonical charging energy

The affine energy offset disappears from the second difference for an
arbitrary summable pair interaction. There is no hopping term here.
-/
noncomputable section
namespace Stripe
open Finset

variable {L : ℕ} [NeZero L] {V : Site → ℝ} {ν g : ℝ}
variable {f fp f₀ fm : Cell L → ℝ}

def holes (f : Cell L → ℝ) (x : Cell L) : ℝ := 1-f x

omit [NeZero L] in
theorem holes_holes (f : Cell L → ℝ) : holes (holes f) = f := by
  funext x
  simp [holes]

omit [NeZero L] in
theorem IsBinary.holes (hf : IsBinary f) : IsBinary (Stripe.holes f) := by
  intro x
  rcases hf x with h|h <;> simp [Stripe.holes,h]

theorem holes_density (f : Cell L → ℝ) : density (holes f) = 1-density f := by
  unfold density holes
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div]
  exact congrArg (· - _) (div_self (volume_pos L).ne')

theorem sum_density (f : Cell L → ℝ) : ∑ x, f x = volume L*density f := by
  rw [density,mul_div_cancel₀ _ (volume_pos L).ne']

theorem holes_corr (f : Cell L → ℝ) (v : Cell L) :
    corr (holes f) v = corr f v + volume L * (1 - 2 * density f) := by
  have h (x : Cell L) : holes f x * holes f (x+v) = f x*f (x+v)+1-f x-f (x+v) := by
    unfold holes
    ring
  unfold corr
  simp_rw [h]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_shift f v,sum_density f]
  unfold volume
  ring

theorem holes_energy (hs : Summable V) (hf : IsBinary f) :
    energy V (holes f) = energy V f + symbol V 0 0 * (volume L * (1-2*density f)) := by
  rw [energy,energy,symbol_gamma,← tsum_mul_right,
    ← (Local.summable_corr hs hf).tsum_add (hs.mul_right _)]
  exact tsum_congr fun _ => by rw [holes_corr,mul_add]

theorem holes_physical (hs : Summable V) (hf : IsBinary f) :
    Ephys V (holes f) = Ephys V f +
      (symbol V 0 0 - V 0)*volume L*(1/2-density f) := by
  rw [Ephys,Ephys,holes_energy hs hf,holes_density]
  ring

theorem Minimizes.holes (hs : Summable V) (hf : Minimizes V ν f) :
    Minimizes V (1-ν) (Stripe.holes f) := by
  refine ⟨hf.1.holes,by rw [holes_density,hf.2.1],?_⟩
  intro z hz hd
  have h := hf.2.2 _ hz.holes (by rw [holes_density,hd];ring)
  rw [holes_energy hs hz,hd] at h
  rw [holes_energy hs hf.1,hf.2.1]
  linarith only [h]

def IsChargeGap (V : Site → ℝ) (L : ℕ) [NeZero L] (ν g : ℝ) : Prop :=
  ∃ fp f₀ fm : Cell L → ℝ, Minimizes V (ν + 1/volume L) fp ∧
    Minimizes V ν f₀ ∧ Minimizes V (ν - 1/volume L) fm ∧
    g = Ephys V fp + Ephys V fm - 2 * Ephys V f₀

theorem ChargeGapAt.attained (h : ChargeGapAt V L ν g) :
    ∃ c : ℝ, IsChargeGap V L ν c ∧ g ≤ c := by
  obtain ⟨p,f,m,hp,hf,hm⟩ := h.1
  exact ⟨_,⟨p,f,m,hp,hf,hm,rfl⟩,h.2 _ _ _ hp hf hm⟩

theorem ChargeGapAt.lower {c : ℝ} (h : ChargeGapAt V L ν g) (hc : IsChargeGap V L ν c) :
    g ≤ c := by
  obtain ⟨p,f,m,hp,hf,hm,rfl⟩ := hc
  exact h.2 _ _ _ hp hf hm

theorem Minimizes.physical_eq {z : Cell L → ℝ} (hf : Minimizes V ν f)
    (hz : Minimizes V ν z) : Ephys V f = Ephys V z := by
  rw [Ephys,Ephys,hf.2.1,hz.2.1,
    le_antisymm (hf.2.2 z hz.1 hz.2.1) (hz.2.2 f hf.1 hf.2.1)]

theorem IsChargeGap.unique {c : ℝ} (h : IsChargeGap V L ν g) (hc : IsChargeGap V L ν c) :
    g = c := by
  obtain ⟨_,_,_,hp,hf,hm,rfl⟩ := h
  obtain ⟨_,_,_,gp,gf,gm,rfl⟩ := hc
  rw [hp.physical_eq gp,hf.physical_eq gf,hm.physical_eq gm]

theorem IsChargeGap.holes (hs : Summable V) (h : IsChargeGap V L ν g) :
    IsChargeGap V L (1-ν) g := by
  obtain ⟨p,f,m,hp,hf,hm,rfl⟩ := h
  refine ⟨Stripe.holes m,Stripe.holes f,Stripe.holes p,?_,hf.holes hs,?_,?_⟩
  · rw [show 1-ν+1/volume L=1-(ν-1/volume L) by ring]
    exact hm.holes hs
  · rw [show 1-ν-1/volume L=1-(ν+1/volume L) by ring]
    exact hp.holes hs
  · rw [holes_physical hs hp.1,holes_physical hs hf.1,holes_physical hs hm.1,
      hp.2.1,hf.2.1,hm.2.1]
    ring

theorem particle_hole_gap (hs : Summable V) :
    IsChargeGap V L ν g ↔ IsChargeGap V L (1-ν) g :=
  ⟨IsChargeGap.holes hs,fun h => by simpa only [sub_sub_cancel] using h.holes hs⟩

theorem third_gaps_equal {c : ℝ} (hs : Summable V)
    (hg : IsChargeGap V L (1/3) g) (hc : IsChargeGap V L (2/3) c) : g = c := by
  have h := hg.holes hs
  rw [show (1:ℝ)-1/3=2/3 by norm_num] at h
  exact h.unique hc

end Stripe
