import Stripe.LawQuadratic

/-!
# Local penalties inside a large periodic restriction

A fixed padding of two sites in each direction suffices for each local
loss. The finite inequality applies on the padded box, so the restriction
to true bulk terms discards only nonnegative contributions.
-/
noncomputable section
namespace Stripe
open Finset Filter Topology

variable {η V : Site → ℝ} {a b : ℝ} {m : ℕ}

def boxCenter (p : Site) : Site := p + (2,2)
def boxIndex (n : ℕ) (p : Site) : Cell (n+4+1) := red (n+4+1) (boxCenter p)

theorem boxCenter_mem (n : ℕ) {p : Site} (hp : p ∈ boxSites n) :
    boxCenter p ∈ boxSites (n+4) := by
  rw [boxSites_mem] at hp ⊢
  simp only [boxCenter,Prod.fst_add,Prod.snd_add]
  omega

theorem boxIndex_inj (n : ℕ) : Set.InjOn (boxIndex n) (boxSites n : Set Site) := by
  intro x hx y hy he
  have h := congrArg (boxPoint (n+4)) he
  unfold boxIndex at h
  rw [boxPoint_red _ (boxCenter_mem _ hx),boxPoint_red _ (boxCenter_mem _ hy)] at h
  exact add_right_cancel h

theorem padded_center (n : ℕ) (η : Site → ℝ) {p : Site} (hp : p ∈ boxSites n) :
    restrictBox (n+4) η (boxIndex n p) = η (boxCenter p) :=
  congrArg η (boxPoint_red _ (boxCenter_mem _ hp))

theorem padded_neighbor (n : ℕ) (η : Site → ℝ) {p : Site} (hp : p ∈ boxSites n)
    (v : Site) (hv : (-2 ≤ v.1 ∧ v.1 ≤ 2) ∧ (-2 ≤ v.2 ∧ v.2 ≤ 2)) :
    restrictBox (n+4) η (boxIndex n p + red (n+4+1) v) = η (boxCenter p+v) := by
  have h : boxCenter p + v ∈ boxSites (n+4) := by
    rw [boxSites_mem] at hp ⊢
    simp only [boxCenter,Prod.fst_add,Prod.snd_add]
    omega
  rw [boxIndex,← red_add_box]
  exact congrArg η (boxPoint_red _ h)

theorem padded_sum_le (n : ℕ) (P : Site → ℝ) (Q : Cell (n+4+1) → ℝ)
    (hn : ∀ q, 0 ≤ Q q)
    (he : ∀ p ∈ boxSites n, P (boxCenter p) = Q (boxIndex n p)) :
    (∑ p ∈ boxSites n, P (boxCenter p)) ≤ ∑ q, Q q := by
  rw [Finset.sum_congr rfl he,← Finset.sum_image (boxIndex_inj n)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => hn q)

def cellDefect {L : ℕ} (f : Cell L → ℝ) (p : Cell L) : ℝ :=
  (f (p+(2,0)) - f p)^2 + (f (p+(0,2)) - f p)^2 + (f (p+(2,-2)) - f p)^2

theorem sum_cellDefect {L : ℕ} [NeZero L] (f : Cell L → ℝ) :
    (∑ p, cellDefect f p) = defects f := by
  simp only [cellDefect,defects,diffSq,sum_add_distrib]

theorem padded_block (n : ℕ) (η : Site → ℝ) (m : ℕ) :
    (∑ p ∈ boxSites n, (blockAt η (boxCenter p) - (m:ℝ))^2) ≤
      blockLoss (restrictBox (n+4) η) m := by
  apply padded_sum_le n (fun p => (blockAt η p - (m:ℝ))^2)
    (fun q => (blockCount (restrictBox (n+4) η) q - (m:ℝ))^2) (fun _ => sq_nonneg _)
  intro p hp
  have hx := padded_neighbor n η hp (1,0) (by decide)
  have hy := padded_neighbor n η hp (0,1) (by decide)
  have hz := padded_neighbor n η hp (1,1) (by decide)
  simp only [red,Int.cast_one,Int.cast_zero] at hx hy hz
  simp only [blockCount,blockAt,hx,hy,hz,padded_center _ _ hp]

theorem padded_defect (n : ℕ) (η : Site → ℝ) :
    (∑ p ∈ boxSites n, defectAt η (boxCenter p)) ≤ defects (restrictBox (n+4) η) := by
  rw [← sum_cellDefect]
  apply padded_sum_le n (defectAt η) (cellDefect (restrictBox (n+4) η))
    (fun _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  intro p hp
  have hx := padded_neighbor n η hp (2,0) (by decide)
  have hy := padded_neighbor n η hp (0,2) (by decide)
  have hz := padded_neighbor n η hp (2,-2) (by decide)
  simp only [red,Int.cast_ofNat,Int.cast_zero,Int.cast_neg] at hx hy hz
  simp only [cellDefect,defectAt,hx,hy,hz,padded_center _ _ hp]

def fieldPenalty (a b : ℝ) (m : ℕ) (η : Site → ℝ) (p : Site) : ℝ :=
  gapDelta a b/2 * (blockAt η p - (m:ℝ))^2 + b/4 * defectAt η p

theorem fieldPenalty_bound (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Supports V a b)
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (hη : BinaryField η) (n : ℕ) :
    refEnergy V m + gapSlope V a b m * (openDensity (n+4) η - refDensity m) +
      (∑ p ∈ boxSites n, fieldPenalty a b m η (boxCenter p)) / boxVolume (n+4) ≤
      openEnergy (n+4) V η + boxError (n+4) V := by
  have hd : 0 ≤ gapDelta a b := le_min ha hb
  have hblock := mul_le_mul_of_nonneg_left (padded_block n η m) (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  have hstep := mul_le_mul_of_nonneg_left (padded_defect n η) (div_nonneg hb (by norm_num : (0:ℝ) ≤ 4))
  have hgap := finite_gap hs ha hb hc (hη.restrict (n+4)) h1 h3
  have hE : energy V (restrictBox (n+4) η) / boxVolume (n+4) ≤
      openEnergy (n+4) V η + boxError (n+4) V := by
    linarith only [(abs_le.mp (box_energy_error hs hη (n+4))).1]
  refine le_trans ?_ hE
  rw [le_div_iff₀ (boxVolume_pos _),add_mul,div_mul_cancel₀ _ (boxVolume_pos _).ne']
  rw [density_restrict] at hgap
  simp only [fieldPenalty,sum_add_distrib,← Finset.mul_sum]
  have hγ := mul_nonneg (volume_pos (n+4+1)).le
    (mul_nonneg (gamma_nonneg hc) (sq_nonneg (openDensity (n+4) η - refDensity m)))
  unfold boxVolume
  linarith only [hblock,hstep,hgap,hγ]

theorem box_padded_limit :
    Tendsto (fun n => boxVolume n / boxVolume (n+4)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => ((n+4+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5)
  have hr := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hu)
  have h := hr.pow 2
  rw [sub_zero,one_pow] at h
  apply h.congr
  intro n
  rw [boxVolume,boxVolume,volume_eq,volume_eq,← div_pow]
  have ht : (((n+4+1:ℕ):ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  congr 1
  field_simp
  ring

end Stripe
