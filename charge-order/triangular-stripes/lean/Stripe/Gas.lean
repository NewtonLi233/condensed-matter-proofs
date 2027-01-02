import Stripe.GasMinima

/-!
# Complete finite-volume classification

'Minimizes' quantifies over all binary occupations at the prescribed
density, without placing any translation symmetry on the competitor.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical
variable {L : ℕ} [NeZero L] {V : Site → ℝ}

def classified (V : Site → ℝ) (ν : ℝ) (hL : 2 ∣ L) (F : Finset Motif) (n : ℕ) : Prop :=
  (F.image (liftOcc hL)).card = n ∧
    ∀ f, Minimizes V ν f ↔ f ∈ F.image (liftOcc hL)

theorem classified_quarter (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    classified V ((m:ℝ)/4) hL (motifs m) (Nat.choose 4 m) :=
  ⟨candidates_card _ _,minimizes_iff hL hs hm hc h1 h3⟩

/-- Four translated crystals, six stripes, and four complementary crystals. -/
theorem gas_ground_states (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) :
    classified V (1/4) hL singleMotifs 4 ∧
    classified V (1/2) hL stripeMotifs 6 ∧
    classified V (3/4) hL tripleMotifs 4 := by
  have hq := classified_quarter hL hs hm hc (m := 1) (by decide) (by decide)
  have hh := classified_quarter hL hs hm hc (m := 2) (by decide) (by decide)
  have ht := classified_quarter hL hs hm hc (m := 3) (by decide) (by decide)
  rw [motifs_one,show Nat.choose 4 1 = 4 by decide,Nat.cast_one] at hq
  rw [motifs_two,show Nat.choose 4 2 = 6 by decide,
      show ((2:ℕ):ℝ) / 4 = 1/2 by norm_num] at hh
  rw [motifs_three,show Nat.choose 4 3 = 4 by decide,Nat.cast_ofNat] at ht
  exact ⟨hq,hh,ht⟩

/-- Excess for the lowest unconstrained-density envelope, including the on-site constant. -/
theorem gas_commensurate_excess {a b : ℝ} (hs : Summable V)
    (ha : 0 ≤ a) (hc : Supports V a b) {f : Cell L → ℝ} (hf : IsBinary f)
    (hd : commensurate (density f)) :
    volume L * (symbol V 0 0 * density f ^2 +
      symbol V Real.pi 0 * density f * (1-density f)) + b/2 * defects f ≤ energy V f := by
  rw [← gasFloor_commensurate V a hd]
  exact gas_bound hs ha hc hf

end Stripe
