import Stripe.HubbardKReduced

/-!
# Rigidity through the transition without a hard cap

At one third, every exact triangle carries one particle and already
forces a binary crystal. At two thirds, an exact triangle allows at
most two particles at a site. These implications recover the same
classification in any larger occupation space for positive reducedK.
-/
noncomputable section
namespace Stripe
variable {L : ℕ} [NeZero L] {V : Site → ℝ} {u k : ℝ} {P : (Cell L → ℝ) → Prop}

theorem one_third_attains (hL : 3 ∣ L) (hs : Summable V)
    (hP : ∀ q, IsBinary q → P q) :
    ∃ q, P q ∧ density q = kDensity 1 ∧ energy V q = volume L * reducedEnergy V 1 := by
  obtain ⟨q,hq⟩ := kCandidates_nonempty hL (by decide : 1 ≤ 3)
  obtain ⟨hb,hl⟩ := (kCandidates_iff hL 1 q).mp hq
  rw [reducedEnergy_one]
  exact ⟨q,hP q hb,kLoss_density _ _ hl,kEnergy_exact hs hb hl⟩

theorem one_third_for (hL : 3 ∣ L) (hs : Summable V) (hc : KSupports V k)
    (hr : 0 < reducedK V k) (hP : ∀ q, IsBinary q → P q)
    (hI : ∀ q, P q → IsOccupation q) (f : Cell L → ℝ) :
    OccupationMinimizes P V (kDensity 1) f ↔ f ∈ kCandidates hL 1 := by
  rw [occupation_minimizes_at (fun q hq hd => reducedK_lower hs hc hr.le (hI q hq) hd)
    (one_third_attains hL hs hP),kCandidates_iff]
  constructor
  · rintro ⟨hf,hd,he⟩
    have hl := reducedK_rigid hs hc hr (hI f hf) hd he
    exact ⟨(hI f hf).single_triangle hl,hl⟩
  · rintro ⟨hf,hl⟩
    rw [reducedEnergy_one]
    exact ⟨hP f hf,kLoss_density _ _ hl,kEnergy_exact hs hf hl⟩

theorem one_third_grand_for (hL : 3 ∣ L) (hs : Summable V) (hc : KSupports V k)
    (hr : 0 < reducedK V k) (hP : ∀ q, IsBinary q → P q)
    (hI : ∀ q, P q → IsOccupation q)
    (hu : |u - physicalCenter V (reducedSlope V k 1)| < 3 * reducedK V k / 2)
    (f : Cell L → ℝ) :
    OccupationGrandMinimizes P V u f ↔ f ∈ kCandidates hL 1 := by
  rw [occupation_grand_classify (fun q hq => reducedK_floor hs hc hr.le (hI q hq) 1)
    (kGamma_nonneg hc) hu (one_third_attains hL hs hP)]
  exact one_third_for hL hs hc hr hP hI f

theorem hubbard_one_third_minimizes_iff (hL : 3 ∣ L) (hs : Summable V)
    (hc : KSupports V k) (hr : 0 < reducedK V k) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (kDensity 1) f ↔ f ∈ kCandidates hL 1 :=
  one_third_for hL hs hc hr (fun _ h => h.occupation) (fun _ h => h) f

theorem twoFlavor_one_third_minimizes_iff (hL : 3 ∣ L) (hs : Summable V)
    (hc : KSupports V k) (hr : 0 < reducedK V k) (f : Cell L → ℝ) :
    OccupationMinimizes IsTwoFlavor V (kDensity 1) f ↔ f ∈ kCandidates hL 1 :=
  one_third_for hL hs hc hr (fun _ h => h.twoFlavor) (fun _ h => h.1) f

theorem two_thirds_attains (hL : 3 ∣ L) (hV : KAdmissible V) :
    ∃ f : Cell L → ℝ, IsOccupation f ∧ density f = kDensity 2 ∧
      energy V f = volume L * reducedEnergy V 2 := by
  obtain ⟨q,hq⟩ := twoFlavorPatterns_nonempty V hL
  obtain ⟨hf,hd,he⟩ := twoFlavor_attains hL hV hq
  rw [reducedEnergy_two]
  exact ⟨q,hf.1,hd,he⟩

theorem hubbard_two_thirds_minimizes_iff (hL : 3 ∣ L) (hs : Summable V) (hk : 0 < k)
    (hc : KSupports V k) (hr : 0 < reducedK V k) (f : Cell L → ℝ) :
    OccupationMinimizes IsOccupation V (kDensity 2) f ↔ f ∈ twoFlavorPatterns V hL := by
  have hV : KAdmissible V := ⟨hs,k,hk,hc⟩
  rw [occupation_minimizes_at (fun _ hf hd => reducedK_lower hs hc hr.le hf hd)
    (two_thirds_attains hL hV)]
  constructor
  · rintro ⟨hf,hd,he⟩
    have hl := reducedK_rigid hs hc hr hf hd he
    have ht : IsTwoFlavor f := ⟨hf,fun x => by simpa using hf.le_triangle hl x⟩
    rw [reducedEnergy_two] at he
    exact (twoFlavorPatterns_iff V hL f).mpr ⟨ht,(twoFlavor_eq_iff hV ht hd).mp he⟩
  · intro h
    obtain ⟨ht,hd,he⟩ := twoFlavor_attains hL hV h
    rw [reducedEnergy_two]
    exact ⟨ht.1,hd,he⟩

theorem hubbard_two_thirds_grand_iff (hL : 3 ∣ L) (hs : Summable V) (hk : 0 < k)
    (hc : KSupports V k) (hr : 0 < reducedK V k)
    (hu : |u - physicalCenter V (reducedSlope V k 2)| < 3 * reducedK V k / 2)
    (f : Cell L → ℝ) :
    OccupationGrandMinimizes IsOccupation V u f ↔ f ∈ twoFlavorPatterns V hL := by
  have hV : KAdmissible V := ⟨hs,k,hk,hc⟩
  rw [occupation_grand_classify (fun _ hf => reducedK_floor hs hc hr.le hf 2)
    (kGamma_nonneg hc) hu (two_thirds_attains hL hV)]
  exact hubbard_two_thirds_minimizes_iff hL hs hk hc hr f

end Stripe
