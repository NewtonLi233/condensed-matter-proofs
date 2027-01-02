import Stripe.HubbardKPlateau

/-!
# Exact all-U transition at two thirds in the atomic two-flavor problem

For positive K eigenvalue the three ground-state charge configurations
are the translates of (1,1,0). For negative eigenvalue they are the three
translates of (2,0,0). Both families and only those families minimize at
zero eigenvalue. The count concerns charge, without resolving spin states.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ}

def twoFlavorPatterns (V : Site → ℝ) (hL : 3 ∣ L) : Finset (Cell L → ℝ) :=
  if 0 < symbol V Kx Ky then kCandidates hL 2
  else if symbol V Kx Ky < 0 then doubleCandidates hL
  else kCandidates hL 2 ∪ doubleCandidates hL

theorem twoFlavorPatterns_high (hL : 3 ∣ L) (h : 0 < symbol V Kx Ky) :
    twoFlavorPatterns V hL = kCandidates hL 2 := by
  rw [twoFlavorPatterns,if_pos h]

theorem twoFlavorPatterns_low (hL : 3 ∣ L) (h : symbol V Kx Ky < 0) :
    twoFlavorPatterns V hL = doubleCandidates hL := by
  rw [twoFlavorPatterns,if_neg (not_lt.mpr h.le),if_pos h]

theorem twoFlavorPatterns_critical (hL : 3 ∣ L) (h : symbol V Kx Ky = 0) :
    twoFlavorPatterns V hL = kCandidates hL 2 ∪ doubleCandidates hL := by
  simp [twoFlavorPatterns,h]

theorem twoFlavorPatterns_card (V : Site → ℝ) (hL : 3 ∣ L) :
    (twoFlavorPatterns V hL).card = if symbol V Kx Ky = 0 then 6 else 3 := by
  rcases lt_trichotomy (symbol V Kx Ky) 0 with h|h|h
  · rw [twoFlavorPatterns_low hL h,if_neg h.ne,doubleCandidates_card]
  · rw [twoFlavorPatterns_critical hL h,if_pos h,two_triangle_card]
  · rw [twoFlavorPatterns_high hL h,if_neg h.ne',kCandidates_card]
    decide

theorem twoFlavorPatterns_nonempty (V : Site → ℝ) (hL : 3 ∣ L) :
    (twoFlavorPatterns V hL).Nonempty := by
  rw [← Finset.card_pos,twoFlavorPatterns_card]
  split <;> decide

theorem twoFlavorPatterns_iff (V : Site → ℝ) (hL : 3 ∣ L) (f : Cell L → ℝ) :
    f ∈ twoFlavorPatterns V hL ↔ IsTwoFlavor f ∧ kLoss f 2 = 0 ∧ twoFlavorSlack V f = 0 := by
  rcases lt_trichotomy (symbol V Kx Ky) 0 with h|h|h
  · rw [twoFlavorPatterns_low hL h,doubleCandidates_iff,slack_zero_low f h]
  · rw [twoFlavorPatterns_critical hL h,two_triangle_candidates,slack_zero_critical f h,
      eq_self,and_true]
    exact ⟨fun ⟨hf,hl⟩ => ⟨⟨hf,fun x => by simpa using hf.le_triangle hl x⟩,hl⟩,
      fun ⟨hf,hl⟩ => ⟨hf.1,hl⟩⟩
  · rw [twoFlavorPatterns_high hL h,kCandidates_iff]
    exact ⟨fun ⟨hf,hl⟩ => ⟨hf.twoFlavor,hl,(hf.twoFlavor.slack_zero_high h).mpr hf⟩,
      fun ⟨hf,hl,hz⟩ => ⟨(hf.slack_zero_high h).mp hz,hl⟩⟩

theorem twoFlavor_attains (hL : 3 ∣ L) (hV : KAdmissible V)
    (hf : f ∈ twoFlavorPatterns V hL) :
    IsTwoFlavor f ∧ density f = kDensity 2 ∧ energy V f = volume L * twoFlavorEnergy V 2 := by
  obtain ⟨ht,hl,hz⟩ := (twoFlavorPatterns_iff V hL f).mp hf
  have hd := kLoss_density f 2 hl
  exact ⟨ht,hd,(twoFlavor_eq_iff hV ht hd).mpr ⟨hl,hz⟩⟩

theorem twoFlavor_minimizes_iff (hL : 3 ∣ L) (hV : KAdmissible V) (f : Cell L → ℝ) :
    OccupationMinimizes IsTwoFlavor V (kDensity 2) f ↔ f ∈ twoFlavorPatterns V hL := by
  obtain ⟨g,hg⟩ := twoFlavorPatterns_nonempty V hL
  rw [occupation_minimizes_at (fun _ hf hd => twoFlavor_lower hV hf hd)
    ⟨g,twoFlavor_attains hL hV hg⟩]
  constructor
  · rintro ⟨hf,hd,he⟩
    exact (twoFlavorPatterns_iff V hL f).mpr ⟨hf,(twoFlavor_eq_iff hV hf hd).mp he⟩
  · exact twoFlavor_attains hL hV

theorem hubbard_two_thirds_threshold (hL : 3 ∣ L) (hV : KAdmissible V) :
    (∀ f : Cell L → ℝ, OccupationMinimizes IsTwoFlavor V (2/3) f ↔
      f ∈ twoFlavorPatterns V hL) ∧
    (twoFlavorPatterns V hL).card = (if symbol V Kx Ky = 0 then 6 else 3) ∧
    (0 < symbol V Kx Ky → twoFlavorPatterns V hL = kCandidates hL 2) ∧
    (symbol V Kx Ky = 0 → twoFlavorPatterns V hL = kCandidates hL 2 ∪ doubleCandidates hL) ∧
    (symbol V Kx Ky < 0 → twoFlavorPatterns V hL = doubleCandidates hL) := by
  refine ⟨?_,twoFlavorPatterns_card _ _,twoFlavorPatterns_high _,twoFlavorPatterns_critical _,
    twoFlavorPatterns_low _⟩
  simpa only [kDensity,Nat.cast_ofNat] using twoFlavor_minimizes_iff hL hV

/-- The energy splitting has a fixed slope in the on-site coupling. -/
theorem doubleCandidates_splitting (hL : 3 ∣ L) (hs : Summable V)
    {g : Cell L → ℝ} (hf : f ∈ doubleCandidates hL) (hg : g ∈ kCandidates hL 2) :
    energy V f - energy V g = symbol V Kx Ky * (volume L * (2 / 3)) := by
  obtain ⟨_,hl,hp⟩ := (doubleCandidates_iff hL _).mp hf
  obtain ⟨hb,hl'⟩ := (kCandidates_iff hL _ _).mp hg
  rw [hubbard_three_exact hs hl,kEnergy_exact hs hb hl',hp,kLoss_density f 2 hl,
    kDensity,Nat.cast_ofNat]
  ring

end Stripe
