import Stripe.Local
import Stripe.GapDefs

/-!
# Total-charge and boundary terms for arbitrary finite edits

Occupation changes of either sign are permitted. Along every double step
a nonempty finite support has an endpoint, even when all changes have
the same sign.
-/
noncomputable section
namespace Stripe.Local
open Finset

variable {A : Motif} {d V : Site → ℝ} {a b : ℝ}

def charge (d : Site → ℝ) : ℝ := ∑' p, d p

def grandChange (V : Site → ℝ) (A : Motif) (d : Site → ℝ) (μ : ℝ) : ℝ :=
  deltaEnergy V A d - μ * charge d

theorem baseline_energy (hs : Summable V) (hm : equalM V) (A : Motif) (n : ℕ) :
    energy V (baseline A n) = volume (size n) * refEnergy V A.card := by
  rw [energy_periodTwo hs hm (baseline_binary A n) (baseline_period A n),baseline_density]
  rfl

namespace Edit
variable (hd : Edit A d)
include hd

theorem sites_nonempty (hne : d ≠ 0) : hd.sites.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  apply hne
  funext p
  exact hd.off (by rw [h]; simp)

theorem jump_floor {v : Site} (hne : d ≠ 0) (hv : red 2 v = 0)
    (dir : Site → ℤ) (hdv : ∀ p, dir p < dir (p+v)) : 2 ≤ axisDefect A d v := by
  let f := fun p => d p * (d p-d (p+v))
  have h0 (p : Site) : 0 ≤ f p := by
    unfold f
    rcases hd.d_values p with e|e|e <;> rw [e] <;>
      linarith [(abs_le.mp (hd.d_abs (p+v))).1,(abs_le.mp (hd.d_abs (p+v))).2]
  obtain ⟨p,hp,hmax⟩ := exists_max_image hd.sites dir (hd.sites_nonempty hne)
  have hout : p+v ∉ hd.sites := fun h => (not_le.mpr (hdv p)) (hmax _ h)
  have hn := (hd.mem_sites p).mp hp
  have he : f p = 1 := by
    unfold f
    rw [hd.off hout]
    rcases hd.d_values p with h|h|h
    · rw [h]; norm_num
    · exact (hn h).elim
    · rw [h]; norm_num
  have hi : 1 ≤ ∑ x ∈ hd.sites, f x :=
    he.ge.trans (single_le_sum (fun x _ => h0 x) hp)
  rw [hd.axis_eq hv,hd.loss_eq hv]
  exact le_trans (by norm_num : (2:ℝ) ≤ 2 * 1) (mul_le_mul_of_nonneg_left hi (by norm_num))

theorem defect_floor (hne : d ≠ 0) : 6 ≤ totalDefect A d := by
  have he := hd.jump_floor hne (v := (2,0)) (by decide) Prod.fst
    (fun p => by simp)
  have hf := hd.jump_floor hne (v := (0,2)) (by decide) Prod.snd
    (fun p => by simp)
  have hg := hd.jump_floor hne (v := (2,-2)) (by decide) Prod.fst
    (fun p => by simp)
  unfold totalDefect
  linarith only [he,hf,hg]

theorem charge_copies (n : ℕ) :
    volume (size n) * (density (hd.copied n) - refDensity A.card) = charge d := by
  have h := hd.population n
  rw [baseline_density] at h
  exact h

theorem abs_charge_copies (n : ℕ) :
    volume (size n) * |density (hd.copied n) - refDensity A.card| = |charge d| := by
  rw [← hd.charge_copies n,abs_mul,abs_of_pos (volume_pos _)]

end Edit
end Stripe.Local
