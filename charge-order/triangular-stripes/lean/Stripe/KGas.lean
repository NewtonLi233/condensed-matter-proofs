import Stripe.KGasModes
import Stripe.KGasColor

/-!
# One-third and two-thirds order on arbitrary compatible tori

The minimizing subsets are respectively one of the three colors or its
complement. Every competitor at the prescribed density is admitted.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical

variable {L : ℕ} [NeZero L] {V : Site → ℝ} {f : Cell L → ℝ} {m : ℕ}

def kCandidates (hL : 3 ∣ L) (m : ℕ) : Finset (Cell L → ℝ) :=
  (kMotifs m).image (kLiftOcc hL)

theorem kCandidates_card (hL : 3 ∣ L) (m : ℕ) :
    (kCandidates hL m).card = Nat.choose 3 m := by
  rw [kCandidates,card_image_of_injective _ (kLiftOcc_injective hL),kMotifs,
    card_powersetCard,card_univ,ZMod.card]

theorem kCandidates_nonempty (hL : 3 ∣ L) {m : ℕ} (hm : m ≤ 3) :
    (kCandidates hL m).Nonempty := by
  have h : (kMotifs m).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_univ,ZMod.card];exact hm)
  exact h.image _

theorem kCandidates_iff (hL : 3 ∣ L) (m : ℕ) (f : Cell L → ℝ) :
    f ∈ kCandidates hL m ↔ IsBinary f ∧ kLoss f m = 0 := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    rw [← kMotifs_mem.mp hA]
    exact ⟨kLiftOcc_binary hL _,kLiftOcc_loss hL _⟩
  · rintro ⟨hf,hl⟩
    obtain ⟨A,hA,e⟩ := kFinite_classify hL hf hl
    exact mem_image.mpr ⟨A,hA,e.symm⟩

theorem kGas_lower (hV : KAdmissible V) (hf : IsBinary f) (hd : density f = kDensity m) :
    volume L * kEnergy V m ≤ energy V f := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg ha.le (by norm_num))
    (kLoss_nonneg f m))) (kFinite_at_density hs hc hf hd)

theorem kGas_eq_iff (hV : KAdmissible V) (hf : IsBinary f) (hd : density f = kDensity m) :
    energy V f = volume L * kEnergy V m ↔ kLoss f m = 0 := by
  obtain ⟨hs,a,ha,hc⟩ := hV
  exact ⟨kFinite_rigidity hs ha hc hf hd,kEnergy_exact hs hf⟩

theorem kMinimizes_iff (hL : 3 ∣ L) (hV : KAdmissible V) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    Minimizes V (kDensity m) f ↔ f ∈ kCandidates hL m := by
  rw [kCandidates_iff]
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨g,hg⟩ := kCandidates_nonempty hL h3
    obtain ⟨hg,hl⟩ := (kCandidates_iff hL m g).mp hg
    have hu := hmin g hg (kLoss_density g _ hl)
    rw [kEnergy_exact hV.1 hg hl] at hu
    exact ⟨hf,(kGas_eq_iff hV hf hd).mp (le_antisymm hu (kGas_lower hV hf hd))⟩
  · rintro ⟨hf,hl⟩
    refine ⟨hf,kLoss_density _ _ hl,?_⟩
    intro g hg he
    rw [kEnergy_exact hV.1 hf hl]
    exact kGas_lower hV hg he

def kClassified (V : Site → ℝ) (ν : ℝ) (hL : 3 ∣ L) (F : Finset KMotif) (n : ℕ) : Prop :=
  (F.image (kLiftOcc hL)).card = n ∧
    ∀ f, Minimizes V ν f ↔ f ∈ F.image (kLiftOcc hL)

theorem kClassified_thirds (hL : 3 ∣ L) (hV : KAdmissible V) (h3 : m ≤ 3) :
    kClassified V (kDensity m) hL (kMotifs m) (Nat.choose 3 m) :=
  ⟨kCandidates_card _ _,kMinimizes_iff hL hV h3⟩

theorem kSingle_templates :
    kMotifs 1 = univ.image (fun t : ZMod 3 => ({t} : KMotif)) := by decide
theorem kDouble_templates :
    kMotifs 2 = univ.image (fun t : ZMod 3 => (univ.erase t : KMotif)) := by decide

theorem kGas_ground_states (hL : 3 ∣ L) (hV : KAdmissible V) :
    kClassified V (1/3) hL (kMotifs 1) 3 ∧
    kClassified V (2/3) hL (kMotifs 2) 3 := by
  have h1 := kClassified_thirds hL hV (by decide : 1 ≤ 3)
  have h2 := kClassified_thirds hL hV (by decide : 2 ≤ 3)
  rw [kDensity,Nat.cast_one, show Nat.choose 3 1 = 3 by decide] at h1
  rw [kDensity,Nat.cast_ofNat, show Nat.choose 3 2 = 3 by decide] at h2
  exact ⟨h1,h2⟩

end Stripe
