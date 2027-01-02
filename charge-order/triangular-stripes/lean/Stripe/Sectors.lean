import Stripe.Charge

/-!
# Attainment of adjacent particle-number minima

The particle and hole configurations in a charge second difference
exist for every nontrivial commensurate filling, including the smallest
allowed tori. The reference minimizer need not be specified in advance.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical

variable {L : ℕ} [NeZero L] {V : Site → ℝ} {ν : ℝ}

def occupied (A : Finset (Cell L)) (x : Cell L) : ℝ := if x ∈ A then 1 else 0

omit [NeZero L] in
theorem occupied_binary (A : Finset (Cell L)) : IsBinary (occupied A) := by
  intro x
  by_cases h : x ∈ A <;> simp [occupied,h]

theorem occupied_density (A : Finset (Cell L)) :
    density (occupied A) = (A.card:ℝ)/volume L := by
  unfold density occupied
  rw [Finset.sum_boole]
  simp

theorem all_occupied {f : Cell L → ℝ} (hf : IsBinary f) :
    ∃ A : Finset (Cell L), occupied A = f := by
  refine ⟨univ.filter (fun x => f x = 1),?_⟩
  funext x
  rcases hf x with h|h <;> simp [occupied,h]

theorem sector_minimum (V : Site → ℝ) (n : ℕ) (hn : n ≤ Fintype.card (Cell L)) :
    ∃ f : Cell L → ℝ, Minimizes V ((n:ℝ)/volume L) f := by
  have hu : ((univ : Finset (Cell L)).powersetCard n).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image _ (fun A => energy V (occupied A)) hu
  have ha := (mem_powersetCard.mp hA).2
  refine ⟨occupied A,occupied_binary A,by rw [occupied_density,ha],?_⟩
  intro f hf hd
  obtain ⟨B,rfl⟩ := all_occupied hf
  rw [occupied_density] at hd
  have hB : B.card = n := by
    exact_mod_cast (div_left_inj' (volume_pos L).ne').mp hd
  exact hmin B (mem_powersetCard.mpr ⟨subset_univ _,hB⟩)

def ChargeGapAt (V : Site → ℝ) (L : ℕ) [NeZero L] (ν c : ℝ) : Prop :=
  (∃ fp f₀ fm : Cell L → ℝ, Minimizes V (ν + 1/volume L) fp ∧
    Minimizes V ν f₀ ∧ Minimizes V (ν - 1/volume L) fm) ∧
  ∀ fp f₀ fm : Cell L → ℝ, Minimizes V (ν + 1/volume L) fp → Minimizes V ν f₀ →
    Minimizes V (ν - 1/volume L) fm → c ≤ Ephys V fp + Ephys V fm - 2 * Ephys V f₀

theorem adjacent_sectors (h0 : 0 < ν) (h1 : ν < 1)
    (hf : ∃ f : Cell L → ℝ, Minimizes V ν f) :
    ∃ fp f₀ fm : Cell L → ℝ, Minimizes V (ν + 1/volume L) fp ∧
      Minimizes V ν f₀ ∧ Minimizes V (ν - 1/volume L) fm := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨A,rfl⟩ := all_occupied hf.1
  have hd := hf.2.1
  rw [occupied_density] at hd
  have hA : 0 < A.card := by
    have h : (0:ℝ) < A.card := (div_pos_iff_of_pos_right (volume_pos L)).mp (hd.symm ▸ h0)
    exact_mod_cast h
  have hB : A.card < Fintype.card (Cell L) := by
    have h : (A.card:ℝ) < volume L := (div_lt_one (volume_pos L)).mp (hd.symm ▸ h1)
    unfold volume at h
    exact_mod_cast h
  obtain ⟨fp,hp⟩ := sector_minimum V (A.card+1) (L := L) (by omega)
  obtain ⟨fm,hm⟩ := sector_minimum V (A.card-1) (L := L) (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_div,hd] at hp
  rw [Nat.cast_sub hA,Nat.cast_one,sub_div,hd] at hm
  exact ⟨fp,occupied A,fm,hp,hf,hm⟩

theorem attained_four {a b : ℝ} {m : ℕ} (he : 2 ∣ L) (hs : Summable V) (hM : equalM V)
    (ha : 0 < a) (hb : 0 < b) (hc : Supports V a b) (h1 : 1 ≤ m) (h3 : m ≤ 3)
    {c : ℝ} (hle : c ≤ 2*gapDelta a b) :
    ChargeGapAt V L (refDensity m) c := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h1
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast h3
  refine ⟨adjacent_sectors (by unfold refDensity; positivity)
    (by unfold refDensity;linarith) (exists_minimizer he hs hM ⟨a,b,ha,hb,hc⟩ h1 h3),?_⟩
  intro fp f₀ fm hp h0 hn
  exact le_trans (hle.trans (le_add_of_nonneg_right
    (div_nonneg (gamma_nonneg hc) (volume_pos L).le)))
    (charge_four_min he hs hM ha hb hc h1 h3 hp h0 hn)

theorem attained_three {k : ℝ} {m : ℕ} (he : 3 ∣ L) (hs : Summable V)
    (hk : 0 < k) (hc : KSupports V k) (h1 : 1 ≤ m) (h2 : m ≤ 2)
    {c : ℝ} (hle : c ≤ 3*k) :
    ChargeGapAt V L (kDensity m) c := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h1
  have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast h2
  have h3 : m ≤ 3 := by omega
  obtain ⟨f,hf⟩ := kCandidates_nonempty he h3
  refine ⟨adjacent_sectors (by unfold kDensity; positivity)
    (by unfold kDensity;linarith) ⟨f,(kMinimizes_iff he ⟨hs,k,hk,hc⟩ h3 f).mpr hf⟩,?_⟩
  intro fp f₀ fm hp h0 hn
  exact le_trans (hle.trans (le_add_of_nonneg_right
    (div_nonneg (kGamma_nonneg hc) (volume_pos L).le)))
    (charge_three_min he hs hk hc h3 hp h0 hn)

end Stripe
