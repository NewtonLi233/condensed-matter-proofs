import Stripe.TripleSector

/-!
# Attained canonical second differences for general occupation families

A supporting charge window bounds the actual canonical second difference
whenever its reference energy is attained. If the reference is binary,
hard-core single-site trials also give the usual upper bound. Both bounds
are simultaneous for every intermediate cap between the binary and the
unrestricted integer occupation spaces.
-/
noncomputable section
namespace Stripe
open Real KNeutral
variable {L : ℕ} [NeZero L] {P : (Cell L → ℝ) → Prop} {V : Site → ℝ}
variable {ν e w g v u : ℝ} {m : ℕ}

theorem ChargeWindow.gap_lower (h : ChargeWindow V ν e w) (hP : OccupationFamily P)
    (htrial : ∃ f, P f ∧ density f = ν ∧ energy V f = volume L * e)
    (hg : IsOccupationGap P V ν g) : w ≤ g := by
  obtain ⟨fp,f₀,fm,hp,h₀,hm,rfl⟩ := hg
  obtain ⟨q,hq,hd,he⟩ := htrial
  have hh := h.charge (hP.2 _ hp.1) (hP.2 _ hm.1) hp.2.1 hm.2.1
  have hle : Ephys V f₀ ≤ volume L * physicalSite V ν e := by
    rw [Ephys,h₀.2.1,physicalSite]
    linarith only [h₀.2.2 q hq hd,he]
  linarith only [hh,hle]

theorem ChargeWindow.attained (h : ChargeWindow V ν e w) (hP : OccupationFamily P)
    (h0 : 0 < ν) (h1 : ν < 1)
    (htrial : ∃ f, P f ∧ density f = ν ∧ energy V f = volume L * e) :
    ∃! g, IsOccupationGap P V ν g ∧ w ≤ g := by
  obtain ⟨q,hq,hd,hE⟩ := htrial
  obtain ⟨g,hg,_⟩ := occupation_gap_exists V hP h0 h1 ⟨q,hq,hd⟩
  exact ⟨g,⟨hg,h.gap_lower hP ⟨q,hq,hd,hE⟩ hg⟩,fun _ h' => h'.1.unique hg⟩

theorem ChargeWindow.gap_upper (h : ChargeWindow V ν e w) (hP : OccupationFamily P)
    (hs : Summable V) (h0 : 0 < ν) (h1 : ν < 1)
    (htrial : ∃ q : Cell L → ℝ, IsBinary q ∧ density q = ν ∧ energy V q = volume L * e)
    (he : e = symbol V 0 0 * ν^2 + v * ν * (1-ν))
    (hg : IsOccupationGap P V ν g) : g ≤ energy V (pin L) - v := by
  obtain ⟨fp,f₀,fm,hp,h₀,hm,rfl⟩ := hg
  obtain ⟨q,hq,hd,hE⟩ := htrial
  obtain ⟨c,hc⟩ := h
  have hmin : OccupationMinimizes P V ν q := by
    refine ⟨hP.1 _ hq,hd,?_⟩
    intro z hz hdz
    rw [hE]
    simpa only [hdz,sub_self,mul_zero,abs_zero,add_zero] using hc (hP.2 _ hz)
  obtain ⟨p,_,r,hp',_,hr⟩ := adjacent_sectors h0 h1 (hq.occupation.binary_minimum V hd h1.le)
  have htop := Flip.trial_bound hs hq hd h0 h1 hp' hr (hE.trans (congrArg (volume L * ·) he))
  have hpp := hp.physical_le (hP.1 _ hp'.1) hp'.2.1
  have hmm := hm.physical_le (hP.1 _ hr.1) hr.2.1
  rw [h₀.physical_eq hmin]
  linarith only [htop,hpp,hmm]

theorem ChargeWindow.sandwich (h : ChargeWindow V ν e w) (hP : OccupationFamily P)
    (hs : Summable V) (h0 : 0 < ν) (h1 : ν < 1)
    (htrial : ∃ q : Cell L → ℝ, IsBinary q ∧ density q = ν ∧ energy V q = volume L * e)
    (he : e = symbol V 0 0 * ν^2 + v * ν * (1-ν)) :
    ∃! g, IsOccupationGap P V ν g ∧ w ≤ g ∧ g ≤ energy V (pin L) - v := by
  obtain ⟨q,hq,hd,hE⟩ := htrial
  obtain ⟨g,⟨hg,hl⟩,_⟩ := h.attained hP h0 h1 ⟨q,hP.1 _ hq,hd,hE⟩
  exact ⟨g,⟨hg,hl,h.gap_upper hP hs h0 h1 ⟨q,hq,hd,hE⟩ he hg⟩,fun _ h' => h'.1.unique hg⟩

/-- The same lower constant works for all compatible periods and all
occupation families containing the binary fields. -/
def CanonicalWindow (V : Site → ℝ) (ν w v : ℝ) (d : ℕ) : Prop :=
  ∃ c : ℝ, w < c ∧ ∀ (L : ℕ) [NeZero L], d ∣ L →
    ∀ P : (Cell L → ℝ) → Prop, OccupationFamily P →
      ∃! g, IsOccupationGap P V ν g ∧ c ≤ g ∧ g ≤ energy V (pin L) - v

theorem FourWindow.canonical (h : FourWindow V m w)
    (hs : Summable V) (hm : equalM V) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    CanonicalWindow V (refDensity m) w (symbol V π 0) 2 := by
  obtain ⟨c,hc,hW⟩ := h.larger
  have ha : (1:ℝ) ≤ m := by exact_mod_cast h1
  have hb : (m:ℝ) ≤ 3 := by exact_mod_cast h3
  refine ⟨c,hc,?_⟩
  intro L _ hL P hP
  obtain ⟨f,hf⟩ := candidates_nonempty hL (show m ≤ 4 by omega)
  obtain ⟨_,hd,he⟩ := occupation_four_attains hL hs hm hf
  exact hW.sandwich hP hs (by unfold refDensity;linarith only [ha])
    (by unfold refDensity;linarith only [hb]) ⟨f,((candidates_iff _ _ _).mp hf).1,hd,he⟩ rfl

theorem ThreeWindow.canonical (h : ThreeWindow V m w)
    (hs : Summable V) (h1 : 1 ≤ m) (h2 : m ≤ 2) :
    CanonicalWindow V (kDensity m) w (symbol V Kx Ky) 3 := by
  obtain ⟨c,hc,hW⟩ := h.larger
  have ha : (1:ℝ) ≤ m := by exact_mod_cast h1
  have hb : (m:ℝ) ≤ 2 := by exact_mod_cast h2
  refine ⟨c,hc,?_⟩
  intro L _ hL P hP
  obtain ⟨f,hf⟩ := kCandidates_nonempty hL (show m ≤ 3 by omega)
  obtain ⟨hbin,hl⟩ := (kCandidates_iff _ _ _).mp hf
  exact hW.sandwich hP hs (by unfold kDensity;linarith only [ha])
    (by unfold kDensity;linarith only [hb]) ⟨f,hbin,kLoss_density _ _ hl,kEnergy_exact hs hbin hl⟩ rfl

theorem FiveWindows.canonical (h : FiveWindows V w u) (hs : Summable V) (hm : equalM V) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → CanonicalWindow V (refDensity m) w (symbol V π 0) 2) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 → CanonicalWindow V (kDensity m) u (symbol V Kx Ky) 3) :=
  ⟨fun m h1 h3 => (h.1 m h1 h3).canonical hs hm h1 h3,
    fun m h1 h2 => (h.2 m h1 h2).canonical hs h1 h2⟩

theorem AtomicFiveGaps.periodic_windows (h : AtomicFiveGaps V) : FiveWindows V 0 0 := by
  constructor
  · intro m h1 h3
    obtain ⟨c,w,hw,hc⟩ := h.1 m h1 h3
    refine ⟨c,w,hw,?_⟩
    intro L _ f hf
    simpa only [zero_mul,add_zero] using hc hf
  · intro m h1 h2
    obtain ⟨c,w,hw,hc⟩ := h.2 m h1 h2
    refine ⟨c,w,hw,?_⟩
    intro L _ f hf
    simpa only [zero_mul,add_zero] using hc hf

end Stripe
