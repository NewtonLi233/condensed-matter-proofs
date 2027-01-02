import Stripe.GasParity

/-!
# Exact minimization on arbitrary even tori

The admissible states are arbitrary Boolean occupations at the given mean.
No period-two hypothesis is imposed on competitors. The hypotheses on the
kernel and the filling imply this periodicity at equality.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ}

def Minimizes (V : Site → ℝ) (ν : ℝ) (f : Cell L → ℝ) : Prop :=
  IsBinary f ∧ density f = ν ∧
    ∀ g : Cell L → ℝ, IsBinary g → density g = ν → energy V f ≤ energy V g

def motifs (m : ℕ) : Finset Motif := (univ : Finset (Cell 2)).powersetCard m

def candidates (hL : 2 ∣ L) (m : ℕ) : Finset (Cell L → ℝ) :=
  (motifs m).image (liftOcc hL)

theorem motif_mem {m : ℕ} {A : Motif} : A ∈ motifs m ↔ A.card = m := by
  simp [motifs]

theorem motifs_card (m : ℕ) : (motifs m).card = Nat.choose 4 m := by
  rw [motifs,card_powersetCard,card_univ,show Fintype.card (Cell 2) = 4 by decide]

theorem candidates_card (hL : 2 ∣ L) (m : ℕ) :
    (candidates hL m).card = Nat.choose 4 m := by
  unfold candidates
  rw [card_image_of_injective _ (liftOcc_injective hL),motifs_card]

theorem candidates_nonempty (hL : 2 ∣ L) {m : ℕ} (hm : m ≤ 4) :
    (candidates hL m).Nonempty := by
  have h : (motifs m).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_univ,show Fintype.card (Cell 2) = 4 by decide]
    exact hm)
  exact h.image _

theorem candidates_iff (hL : 2 ∣ L) (m : ℕ) (f : Cell L → ℝ) :
    f ∈ candidates hL m ↔ IsBinary f ∧ density f = (m:ℝ)/4 ∧ periodTwo f := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    exact ⟨liftOcc_binary hL _,by rw [liftOcc_density,motif_mem.mp hA],liftOcc_period hL _⟩
  · rintro ⟨hf,hd,hp⟩
    obtain ⟨A,rfl⟩ := (periodTwo_iff_lift hL hf).mp hp
    rw [liftOcc_density] at hd
    have hcard : A.card = m := by
      have he : (A.card : ℝ) = (m:ℝ) := by linarith
      exact_mod_cast he
    exact mem_image.mpr ⟨A,motif_mem.mpr hcard,rfl⟩

theorem quarter_commensurate {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    commensurate ((m:ℝ)/4) := by
  have h : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [commensurate]

theorem periodTwo_minimizes (hs : Summable V) (hm : equalM V) (hc : Certificate V)
    (hf : IsBinary f) (hp : periodTwo f) (hd : commensurate (density f)) :
    Minimizes V (density f) f := by
  obtain ⟨a,b,ha,hb,hsup⟩ := hc
  refine ⟨hf,rfl,?_⟩
  intro g hg he
  rw [energy_at_floor hs hm hf hp hd a]
  have h := gas_bound_plain hs ha.le hb.le hsup hg
  rwa [he] at h

theorem minimizes_iff (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) (f : Cell L → ℝ) :
    Minimizes V ((m:ℝ)/4) f ↔ f ∈ candidates hL m := by
  rw [candidates_iff]
  have hcomm := quarter_commensurate h1 h3
  constructor
  · rintro ⟨hf,hd,hmin⟩
    obtain ⟨g,hg⟩ := candidates_nonempty hL (show m ≤ 4 by omega)
    obtain ⟨hg,hdg,hpg⟩ := (candidates_iff hL m g).mp hg
    obtain ⟨a,b,ha,hb,hsup⟩ := hc
    have hu := hmin g hg hdg
    rw [energy_at_floor hs hm hg hpg (hdg.symm ▸ hcomm) a,hdg,← hd] at hu
    exact ⟨hf,hd,gas_lower_rigidity hs ha.le hb hsup hf
      (le_antisymm hu (gas_bound_plain hs ha.le hb.le hsup hf))⟩
  · rintro ⟨hf,hd,hp⟩
    rw [← hd]
    exact periodTwo_minimizes hs hm hc hf hp (hd.symm ▸ hcomm)

/-- An exact cardinality statement for the physical minimizer predicate. -/
theorem minimizers_card (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    ∃ F : Finset (Cell L → ℝ), F.card = Nat.choose 4 m ∧
      ∀ f, f ∈ F ↔ Minimizes V ((m:ℝ)/4) f :=
  ⟨candidates hL m,candidates_card _ _,fun f => (minimizes_iff hL hs hm hc h1 h3 f).symm⟩

theorem exists_minimizer (hL : 2 ∣ L) (hs : Summable V) (hm : equalM V)
    (hc : Certificate V) {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    ∃ f : Cell L → ℝ, Minimizes V ((m:ℝ)/4) f := by
  obtain ⟨f,hf⟩ := candidates_nonempty hL (show m ≤ 4 by omega)
  exact ⟨f,(minimizes_iff hL hs hm hc h1 h3 f).mpr hf⟩

def rowMotif (s : ZMod 2) : Motif := univ.filter (fun p : Cell 2 => p.1 = s)
def colMotif (s : ZMod 2) : Motif := univ.filter (fun p : Cell 2 => p.2 = s)
def diagMotif (s : ZMod 2) : Motif := univ.filter (fun p : Cell 2 => p.1 + p.2 = s)

def stripeMotifs : Finset Motif :=
  {rowMotif 0,rowMotif 1,colMotif 0,colMotif 1,diagMotif 0,diagMotif 1}

def singleMotifs : Finset Motif := univ.image (fun p : Cell 2 => ({p}:Motif))
def tripleMotifs : Finset Motif := univ.image (fun p : Cell 2 => (univ.erase p : Motif))

theorem motifs_one : motifs 1 = singleMotifs := by decide
theorem motifs_two : motifs 2 = stripeMotifs := by decide
theorem motifs_three : motifs 3 = tripleMotifs := by decide

end Stripe
