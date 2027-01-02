import Stripe.NeutralBound

/-!
# Complete periodic minimizer classification for the neutralized inverse powers
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {s : ℝ}

def NeutralMinimizes (s ν : ℝ) (f : Cell L → ℝ) : Prop :=
  IsBinary f ∧ density f = ν ∧
  ∀ g : Cell L → ℝ, IsBinary g → density g = ν → neutralEnergy s f ≤ neutralEnergy s g

def NeutralClassified (s ν : ℝ) (hL : 2 ∣ L) (F : Finset Motif) (n : ℕ) : Prop :=
  (F.image (liftOcc hL)).card = n ∧ ∀ f, NeutralMinimizes s ν f ↔ f ∈ F.image (liftOcc hL)

theorem neutral_lower (hs : 0 < s) (hf : IsBinary f) (hd : commensurate (density f)) :
    neutralFloor s (density f) ≤ neutralEnergy s f :=
  le_trans (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (neutralConstant_pos hs).le (defects_nonneg f)) (volume_pos L).le))
    (neutral_excess hs hf hd)

theorem neutral_minimizes_iff (hL : 2 ∣ L) (hs : 0 < s) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    NeutralMinimizes s ((m:ℝ)/4) f ↔ f ∈ candidates hL m := by
  rw [candidates_iff]
  have hc := quarter_commensurate h1 h3
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨g,hg⟩ := candidates_nonempty hL (show m ≤ 4 by omega)
    obtain ⟨hg,hdg,hpg⟩ := (candidates_iff hL m g).mp hg
    have hu := hmin g hg hdg
    rw [neutral_periodTwo hg hpg,hdg,←hd] at hu
    have hdf : commensurate (density f) := hd.symm ▸ hc
    exact ⟨hf,hd,(neutral_eq_iff hs hf hdf).mp (le_antisymm hu (neutral_lower hs hf hdf))⟩
  · rintro ⟨hf,hd,hp⟩
    refine ⟨hf,hd,?_⟩
    intro g hg he
    rw [neutral_periodTwo hf hp,hd,←he]
    exact neutral_lower hs hg (he.symm ▸ hc)

theorem neutral_classified_quarter (hL : 2 ∣ L) (hs : 0 < s) {m : ℕ}
    (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    NeutralClassified s ((m:ℝ)/4) hL (motifs m) (Nat.choose 4 m) :=
  ⟨candidates_card _ _,neutral_minimizes_iff hL hs h1 h3⟩

/-- One theorem for all exponents, including bare 1/r (s = 1/2), arbitrary even L. -/
theorem neutral_ground_states (hL : 2 ∣ L) (hs : 0 < s) :
    NeutralClassified s (1/4) hL singleMotifs 4 ∧
    NeutralClassified s (1/2) hL stripeMotifs 6 ∧
    NeutralClassified s (3/4) hL tripleMotifs 4 := by
  have hq := neutral_classified_quarter hL hs (m := 1) (by decide) (by decide)
  have hh := neutral_classified_quarter hL hs (m := 2) (by decide) (by decide)
  have ht := neutral_classified_quarter hL hs (m := 3) (by decide) (by decide)
  rw [motifs_one,show Nat.choose 4 1 = 4 by decide,Nat.cast_one] at hq
  rw [motifs_two,show Nat.choose 4 2 = 6 by decide,
      show ((2:ℕ):ℝ) / 4 = 1/2 by norm_num] at hh
  rw [motifs_three,show Nat.choose 4 3 = 4 by decide,Nat.cast_ofNat] at ht
  exact ⟨hq,hh,ht⟩

theorem neutral_coulomb_stripes (hL : 2 ∣ L) :
    NeutralClassified (1/2) (1/2) hL stripeMotifs 6 :=
  (neutral_ground_states hL (by norm_num : (0:ℝ) < 1/2)).2.1

end Stripe

