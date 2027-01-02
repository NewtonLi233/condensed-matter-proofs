import Stripe.HubbardQuarters
import Stripe.HubbardThirds
import Stripe.HubbardTight

/-!
# Five commensurate charge orders at finite on-site repulsion

A positive value at K of the M-point supporting polynomial suffices. The
conclusion applies both to arbitrary nonnegative integer occupations and to
the two-flavor cap, and counts charge patterns only. No such positivity
restriction is required by the two-flavor transition theorem at two thirds.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {V W : Site → ℝ} {a b : ℝ} {ν : ℝ}

def OccupationClassified (V : Site → ℝ) (ν : ℝ) (A : Finset (Cell L → ℝ)) (n : ℕ) : Prop :=
  A.card = n ∧
  (∀ f, OccupationMinimizes IsOccupation V ν f ↔ f ∈ A) ∧
  (∀ f, OccupationMinimizes IsTwoFlavor V ν f ↔ f ∈ A)

def HubbardFive (V : Site → ℝ) : Prop :=
  (∀ (L : ℕ) [NeZero L] (hL : 2 ∣ L),
    OccupationClassified V (1/4) (candidates hL 1) 4 ∧
    OccupationClassified V (1/2) (candidates hL 2) 6 ∧
    OccupationClassified V (3/4) (candidates hL 3) 4) ∧
  (∀ (L : ℕ) [NeZero L] (hL : 3 ∣ L),
    OccupationClassified V (1/3) (kCandidates hL 1) 3 ∧
    OccupationClassified V (2/3) (kCandidates hL 2) 3)

theorem occupation_classified_of_binary {A : Finset (Cell L → ℝ)} {n : ℕ}
    (hn : A.card = n) (hne : A.Nonempty) (hb : ∀ f ∈ A, IsBinary f)
    (h : ∀ f, OccupationMinimizes IsOccupation V ν f ↔ f ∈ A) :
    OccupationClassified V ν A n := by
  refine ⟨hn,h,fun f => ?_⟩
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨q,hq⟩ := hne
    obtain ⟨_,hqd,hqm⟩ := (h q).mpr hq
    exact (h f).mp ⟨hf.1,hd,fun g hg hgd =>
      (hmin q (hb q hq).twoFlavor hqd).trans (hqm g hg hgd)⟩
  · intro hf
    obtain ⟨_,hd,hmin⟩ := (h f).mpr hf
    exact ⟨(hb f hf).twoFlavor,hd,fun g hg hgd => hmin g hg.1 hgd⟩

theorem hubbard_five_of_quarters (hK : KAdmissible V) (he : 0 < symbol V Kx Ky)
    (h : ∀ (L : ℕ) [NeZero L] (hL : 2 ∣ L) (m : ℕ), 1 ≤ m → m ≤ 3 →
      ∀ f : Cell L → ℝ, OccupationMinimizes IsOccupation V (refDensity m) f ↔
        f ∈ candidates hL m) : HubbardFive V := by
  constructor
  · intro L _ hL
    have hc (m : ℕ) (h1 : 1 ≤ m) (h3 : m ≤ 3) :=
      occupation_classified_of_binary (candidates_card hL m)
        (candidates_nonempty hL (show m ≤ 4 by omega))
        (fun f hf => ((candidates_iff hL m f).mp hf).1) (h L hL m h1 h3)
    have hq := hc 1 (by decide) (by decide)
    have hh := hc 2 (by decide) (by decide)
    have ht := hc 3 (by decide) (by decide)
    rw [refDensity,Nat.cast_one,show Nat.choose 4 1 = 4 by decide] at hq
    rw [refDensity,show ((2:ℕ):ℝ)/4=1/2 by norm_num,show Nat.choose 4 2 = 6 by decide] at hh
    rw [refDensity,Nat.cast_ofNat,show Nat.choose 4 3 = 4 by decide] at ht
    exact ⟨hq,hh,ht⟩
  · intro L _ hL
    have hc (m : ℕ) (h3 : m ≤ 3) :=
      occupation_classified_of_binary (kCandidates_card hL m) (kCandidates_nonempty hL h3)
        (fun f hf => ((kCandidates_iff hL m f).mp hf).1)
        (hubbard_three_minimizes_iff hL hK he h3)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    rw [kDensity,Nat.cast_one,show Nat.choose 3 1 = 3 by decide] at h1
    rw [kDensity,Nat.cast_ofNat,show Nat.choose 3 2 = 3 by decide] at h2
    exact ⟨h1,h2⟩

theorem hubbard_five (hV : KAdmissible V) (hm : equalM V)
    (hb : 0 < b) (hc : Supports V a b) (he : 0 < cornerFloor V a b) : HubbardFive V := by
  apply hubbard_five_of_quarters hV (he.trans_le (cornerFloor_le hc))
  obtain ⟨hs,k,hk,hK⟩ := hV
  intro L _ hL m _ h3
  have hr := hubbardReserve_pos hb he
  have ht := hc.trade (show hubbardReserve V a b ≤ b from min_le_left _ _)
  have ha := hr.trans (tradedSlope_delta hc hK hk hr.le)
  have hp := (div_pos he (by norm_num : (0:ℝ) < 2)).trans_le
    (hubbardReserve_bound hc hK hk hb he)
  exact hubbard_four_minimizes_iff hL hs hm ha.le hr ht hp (by omega)

/-- A finite sufficient U for any fixed summable off-site interaction
with the two spectral certificates. -/
theorem BothBounds.hubbard_above (hV : BothBounds V) :
    ∃ U₀ : ℝ, ∀ W : Site → ℝ, (∀ z, z ≠ 0 → W z = V z) → U₀ < W 0 → HubbardFive W := by
  obtain ⟨⟨hs,hm,a,b,_,hb,hc⟩,_,k,hk,hK⟩ := hV
  refine ⟨V 0 - cornerFloor V a b,?_⟩
  intro W hw hu
  have hW : Summable W := by
    have hd : Summable (fun z : Site => if z = 0 then W 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun z hz => if_neg (by simpa using hz)
    have he : W = (fun z : Site => if z = 0 then W 0 else 0) + off V := by
      funext z
      by_cases h : z = 0
      · simp [h,off]
      · simp [off,h,hw z h]
    exact he.symm ▸ hd.add (off_sum hs)
  have ho : off W = off V := by
    funext z
    by_cases h : z = 0
    · simp [off,h]
    · simp [off,h,hw z h]
  have ht (x y : ℝ) : symbol W x y = W 0 - V 0 + symbol V x y := by
    rw [hubbard_symbol hW,hubbard_symbol hs,ho]
    ring
  have hKW : KSupports W k := by
    intro x y
    rw [ht,ht]
    linarith only [hK x y]
  have hcW : Supports W a b := by
    intro x y
    rw [ht,ht]
    linarith only [hc x y]
  have hmW : equalM W := by
    unfold equalM
    rw [ht,ht,ht,hm.1,hm.2]
    exact ⟨rfl,rfl⟩
  refine hubbard_five ⟨hW,k,hk,hKW⟩ hmW hb hcW ?_
  unfold cornerFloor at hu ⊢
  rw [ht]
  linarith only [hu]

end Stripe
