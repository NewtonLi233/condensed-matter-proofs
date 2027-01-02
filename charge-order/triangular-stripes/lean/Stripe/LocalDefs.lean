import Stripe.Gas
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A single finite rearrangement in an infinite crystal

The reference occupation is the pullback of a parity motif. An edit d is
binary-compatible and finitely supported. Neutrality is imposed separately.
Energy changes count ordered pairs, just as in the periodic gas. The two
individual infinite energies are never subtracted.
-/
noncomputable section
namespace Stripe.Local
open Finset

def reference (A : Motif) (p : Site) : ℝ := localOcc A (red 2 p)

def edited (A : Motif) (d : Site → ℝ) (p : Site) : ℝ := reference A p + d p

def pairChange (A : Motif) (d : Site → ℝ) (v p : Site) : ℝ :=
  edited A d p * edited A d (p+v) - reference A p * reference A (p+v)

def deltaCorr (A : Motif) (d : Site → ℝ) (v : Site) : ℝ :=
  ∑' p : Site, pairChange A d v p

def deltaEnergy (V : Site → ℝ) (A : Motif) (d : Site → ℝ) : ℝ :=
  ∑' v : Site, V v * deltaCorr A d v

def jump (A : Motif) (d : Site → ℝ) (v p : Site) : ℝ :=
  (edited A d (p+v) - edited A d p)^2

def axisDefect (A : Motif) (d : Site → ℝ) (v : Site) : ℝ :=
  ∑' p : Site, jump A d v p

def totalDefect (A : Motif) (d : Site → ℝ) : ℝ :=
  axisDefect A d (2,0) + axisDefect A d (0,2) + axisDefect A d (2,-2)

structure Edit (A : Motif) (d : Site → ℝ) : Prop where
  finite : (Function.support d).Finite
  binary : ∀ p, edited A d p = 0 ∨ edited A d p = 1

variable {A : Motif} {d : Site → ℝ} {v : Site}

theorem reference_binary (A : Motif) (p : Site) : reference A p = 0 ∨ reference A p = 1 := by
  unfold reference localOcc
  split <;> simp

theorem reference_sq (A : Motif) (p : Site) : reference A p ^ 2 = reference A p := by
  rcases reference_binary A p with h|h <;> rw [h] <;> norm_num

theorem red_plus (L : ℕ) (p v : Site) : red L (p+v) = red L p + red L v := by
  ext <;> simp [red]

theorem red_minus (L : ℕ) (p v : Site) : red L (p-v) = red L p - red L v := by
  ext <;> simp [red]

theorem reference_shift (A : Motif) (hv : red 2 v = 0) (p : Site) :
    reference A (p+v) = reference A p := by
  rw [reference,red_plus,hv,add_zero]
  rfl

theorem reference_unshift (A : Motif) (hv : red 2 v = 0) (p : Site) :
    reference A (p-v) = reference A p := by
  rw [reference,red_minus,hv,sub_zero]
  rfl

namespace Edit
variable (hd : Edit A d)
include hd

def sites : Finset Site := hd.finite.toFinset

theorem mem_sites (p : Site) : p ∈ hd.sites ↔ d p ≠ 0 := hd.finite.mem_toFinset

theorem off {p : Site} (hp : p ∉ hd.sites) : d p = 0 :=
  not_not.mp (mt (hd.mem_sites p).mpr hp)

theorem count : ∑ p ∈ hd.sites, d p = ∑' p, d p :=
  (tsum_eq_sum (f := d) (s := hd.sites) (fun _ h => hd.off h)).symm

theorem sq (p : Site) : edited A d p ^ 2 = edited A d p := by
  rcases hd.binary p with h|h <;> rw [h] <;> norm_num

theorem d_values (p : Site) : d p = -1 ∨ d p = 0 ∨ d p = 1 := by
  have h := hd.binary p
  unfold edited at h
  rcases reference_binary A p with e|e <;> rw [e] at h <;>
    rcases h with h|h <;> first | left; linarith | right; left; linarith | right; right; linarith

theorem d_abs (p : Site) : |d p| ≤ 1 := by
  rcases hd.d_values p with h|h|h <;> rw [h] <;> norm_num

theorem d_summable : Summable d := summable_of_ne_finset_zero (s := hd.sites) (fun _ h => hd.off h)

theorem product_hasSum (f : Site → ℝ) :
    HasSum (fun p => d p * f p) (∑ p ∈ hd.sites, d p * f p) := by
  apply hasSum_sum_of_ne_finset_zero
  intro p hp
  rw [hd.off hp,zero_mul]

theorem change_hasSum (v : Site) :
    HasSum (pairChange A d v)
      (∑ p ∈ hd.sites, d p * (edited A d (p+v) + reference A (p-v))) := by
  have h₁ := hd.product_hasSum (fun x => edited A d (x+v))
  have h₂ := hd.product_hasSum (fun x => reference A (x-v))
  have h₂' := (Equiv.addRight v).hasSum_iff.mpr h₂
  simp only [mul_add,sum_add_distrib]
  apply (h₁.add h₂').congr_fun
  intro p
  simp only [pairChange,edited,Function.comp_apply,Equiv.coe_addRight,add_sub_cancel_right]
  ring

theorem deltaCorr_eq (v : Site) :
    deltaCorr A d v = ∑ p ∈ hd.sites, d p * (edited A d (p+v) + reference A (p-v)) :=
  (hd.change_hasSum v).tsum_eq

theorem corr_bound (v : Site) : |deltaCorr A d v| ≤ (hd.sites.card:ℝ)*2 := by
  rw [hd.deltaCorr_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun p _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul (hd.d_abs p) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rcases hd.binary (p+v) with h|h <;> rcases reference_binary A (p-v) with g|g <;>
    rw [h,g] <;> norm_num

theorem corr_summable {V : Site → ℝ} (hs : Summable V) :
    Summable (fun v => V v * deltaCorr A d v) := by
  refine Summable.of_norm_bounded _ (hs.abs.mul_right ((hd.sites.card:ℝ)*2)) (fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hd.corr_bound v) (abs_nonneg _)

end Edit
end Stripe.Local
