import Stripe.LawTransfer

/-!
# Rigidity of all minimizing laws

A zero expectation of each nonnegative local penalty forces simultaneous
zero loss at every site outside a single null set. The two-step equalities
then descend to the four parity classes.
-/
noncomputable section
namespace Stripe
open Finset MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Ω → Site → ℝ} {V η : Site → ℝ} {a b : ℝ} {m : ℕ}

theorem integer_period (η : Site → ℝ) {v : Site} (hv : ∀ p, η (p+v) = η p)
    (p : Site) (n : ℤ) : η (p+n • v) = η p := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih => rw [add_smul,one_smul,← add_assoc,hv,ih]
  | hn n ih =>
    rw [sub_smul,one_smul,← hv (p + ((_ : ℤ) • v - v)),add_assoc,sub_add_cancel,ih]

theorem parity_even {z : ℤ} (hz : (z : ZMod 2) = 0) : ∃ t : ℤ, t*2 = z := by
  have hd : ((0:ℤ) : ZMod 2) = (z:ZMod 2) := by rw [hz,Int.cast_zero]
  have h := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hd)
  rw [sub_zero,Nat.cast_ofNat] at h
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [mul_comm,hk]⟩

theorem parity_same_site (hd : ∀ p, defectAt η p = 0)
    (x y : Site) (h : red 2 x = red 2 y) : η x = η y := by
  have hp (p : Site) : η (p+(2,0)) = η p ∧ η (p+(0,2)) = η p := by
    have he := hd p
    rw [defectAt,add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at he
    simpa only [sq_eq_zero_iff,sub_eq_zero] using he.1
  have hz : red 2 (x-y) = 0 := by
    have eq : red 2 (x-y) = red 2 x - red 2 y := by simp [red,Prod.mk_sub_mk]
    rw [eq,h,sub_self]
  obtain ⟨n,hn⟩ := parity_even (z := (x-y).1) (congrArg Prod.fst hz)
  obtain ⟨k,hk⟩ := parity_even (z := (x-y).2) (congrArg Prod.snd hz)
  have he : n • ((2,0):Site) + k • ((0,2):Site) = x-y := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
      simp only [zsmul_eq_mul,Int.cast_id,mul_zero,add_zero,zero_add,hn,hk]
  have eq : y + n • ((2,0):Site) + k • ((0,2):Site) = x := by
    rw [add_assoc,he,add_sub_cancel]
  rw [← eq,integer_period η (fun p => (hp p).2),integer_period η (fun p => (hp p).1)]

theorem blockAt_localOcc (A : Motif) :
    blockAt (periodicLift (localOcc A)) 0 = (A.card:ℝ) := by
  have h : (∑ p : Cell 2, localOcc A p) = (A.card:ℝ) := by
    unfold localOcc
    rw [sum_boole]
    simp
  have he : (univ : Finset (Cell 2)) = {(0,0),(1,0),(0,1),(1,1)} := by decide
  rw [he,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  rw [← h]
  simp only [blockAt,periodicLift,zero_add,red,Prod.fst_zero,Prod.snd_zero,
    Int.cast_zero,Int.cast_one,add_assoc]

theorem binary_parity_field (h : BinaryField η) (hd : ∀ p, defectAt η p = 0)
    (hb : blockAt η 0 = m) : ∃ A ∈ motifs m, η = periodicLift (localOcc A) := by
  let A := (univ : Finset (Cell 2)).filter (fun q => η (boxPoint 1 q) = 1)
  have eq : η = periodicLift (localOcc A) := by
    funext x
    have hx : η (boxPoint 1 (red 2 x)) = η x :=
      parity_same_site hd _ _ (red_boxPoint 1 (red 2 x))
    rcases h x with he|he <;> simp [periodicLift,localOcc,A,hx,he]
  refine ⟨A,motif_mem.mpr ?_,eq⟩
  rw [eq,blockAt_localOcc] at hb
  exact_mod_cast hb

namespace StationaryBinary
variable (h : StationaryBinary μ F)
include h

theorem from_zero_loss (hB : lawLoss μ F m = 0) (hD : lawDefect μ F = 0) :
    LawCrystals μ F m := by
  have h₀ : ∀ᵐ ω ∂μ, blockAt (F ω) 0 = (m:ℝ) := by
    have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((h.block_square m).integrable 0)).mp hB
    exact he.mono (fun ω hω => sub_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hall : ∀ᵐ ω ∂μ, ∀ p, defectAt (F ω) p = 0 := by
    rw [ae_all_iff]
    intro p
    have hd := (h.defect_mean.mean p).trans hD
    exact (integral_eq_zero_iff_of_nonneg (fun ω => defectAt_nonneg (F ω) p)
      (h.defect_mean.integrable p)).mp hd
  filter_upwards [h₀,hall] with ω hω hh
  exact binary_parity_field (h.binary ω) hh hω

theorem equality_rigidity (hs : Summable V) (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hd : lawDensity μ F = refDensity m)
    (he : lawEnergy μ F V = refEnergy V m) : LawCrystals μ F m := by
  have hl := h.law_gap hs ha.le hb.le hc h1 h3
  rw [hd,he,sub_self,mul_zero,add_zero] at hl
  have hp := gapDelta_pos ha hb
  have hg := div_pos hp (by norm_num : (0:ℝ) < 2)
  have hq := div_pos hb (by norm_num : (0:ℝ) < 4)
  have hzero : gapDelta a b/2 * lawLoss μ F m + b/4 * lawDefect μ F = 0 :=
    le_antisymm (by linarith only [hl]) (add_nonneg
      (mul_nonneg hg.le (lawLoss_nonneg _ _ _)) (mul_nonneg hq.le (lawDefect_nonneg _ _)))
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hg.le (lawLoss_nonneg _ _ _))
    (mul_nonneg hq.le (lawDefect_nonneg _ _))] at hzero
  exact h.from_zero_loss ((mul_eq_zero.mp hzero.1).resolve_left hg.ne')
    ((mul_eq_zero.mp hzero.2).resolve_left hq.ne')

end StationaryBinary
end Stripe
