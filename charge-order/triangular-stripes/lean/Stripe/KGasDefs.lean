import Stripe.KBase
import Stripe.GapBlock

/-!
# Three-colour occupations and triangle deficits

Both orientations of an elementary triangle are counted exactly once.
The two triangles at a given base point share the edge between its two
forward primitive neighbours.
-/
noncomputable section
namespace Stripe
open Real Finset

def kGamma (V : Site → ℝ) (a : ℝ) := symbol V 0 0 - symbol V Kx Ky - 9*a

def kDensity (m : ℕ) : ℝ := (m:ℝ)/3
def kEnergy (V : Site → ℝ) (m : ℕ) : ℝ :=
  symbol V 0 0 * kDensity m ^2 + symbol V Kx Ky * kDensity m * (1-kDensity m)

def kSlope (V : Site → ℝ) (a : ℝ) (m : ℕ) : ℝ :=
  2 * kGamma V a * kDensity m + symbol V Kx Ky + 6*a*m

def kFloor (V : Site → ℝ) (a : ℝ) (m : ℕ) (ν : ℝ) : ℝ :=
  kEnergy V m + kSlope V a m * (ν-kDensity m) +
    kGamma V a * (ν-kDensity m)^2 + 3*a*|ν-kDensity m|

def triUp {P : Type*} [Add P] (f : P → ℝ) (e g x : P) : ℝ :=
  f x + f (x+e) + f (x+g)

def triDown {P : Type*} [Add P] (f : P → ℝ) (e g x : P) : ℝ :=
  f (x+e+g) + f (x+e) + f (x+g)

def triLoss {P : Type*} [Add P] (f : P → ℝ) (e g : P) (m : ℕ) (x : P) : ℝ :=
  (triUp f e g x - m)^2 + (triDown f e g x - m)^2

def triExact {P : Type*} [Add P] (f : P → ℝ) (e g : P) (m : ℕ) : Prop :=
  ∀ x, triUp f e g x = m ∧ triDown f e g x = m

def kLoss {L : ℕ} [NeZero L] (f : Cell L → ℝ) (m : ℕ) : ℝ :=
  ∑ x, triLoss f (1,0) (0,1) m x

abbrev KMotif := Finset (ZMod 3)
def kMotifs (m : ℕ) : Finset KMotif := (univ : Finset (ZMod 3)).powersetCard m

def kColor (x : Site) : ZMod 3 := (x.1 : ZMod 3) - x.2
def kLocalOcc (A : KMotif) (i : ZMod 3) : ℝ := if i ∈ A then 1 else 0
def kOcc (A : KMotif) (x : Site) : ℝ := kLocalOcc A (kColor x)

def kLiftOcc {L : ℕ} (hL : 3 ∣ L) (A : KMotif) (p : Cell L) : ℝ :=
  kLocalOcc A (ZMod.castHom hL (ZMod 3) (p.1 - p.2))

theorem kGamma_nonneg {V : Site → ℝ} {a : ℝ} (hc : KSupports V a) : 0 ≤ kGamma V a := by
  have h := hc 0 0
  simp [nn] at h
  unfold kGamma
  linarith

theorem triLoss_nonneg {P : Type*} [Add P] (f : P → ℝ) (e g : P) (m : ℕ) (x : P) :
    0 ≤ triLoss f e g m x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem triLoss_zero {P : Type*} [Add P] (f : P → ℝ) (e g : P) (m : ℕ) (x : P) :
    triLoss f e g m x = 0 ↔ triUp f e g x = m ∧ triDown f e g x = m := by
  rw [triLoss,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff,sub_eq_zero]

theorem kLoss_nonneg {L : ℕ} [NeZero L] (f : Cell L → ℝ) (m : ℕ) : 0 ≤ kLoss f m :=
  Finset.sum_nonneg (fun _ _ => triLoss_nonneg _ _ _ _ _)

theorem kLoss_zero {L : ℕ} [NeZero L] (f : Cell L → ℝ) (m : ℕ) :
    kLoss f m = 0 ↔ triExact f (1,0) (0,1) m := by
  rw [kLoss,sum_eq_zero_iff_of_nonneg (fun _ _ => triLoss_nonneg _ _ _ _ _)]
  simp only [triExact,mem_univ,forall_const,triLoss_zero]

theorem triExact.diag {P : Type*} [Add P] {f : P → ℝ} {e g : P} {m : ℕ}
    (h : triExact f e g m) (x : P) : f (x+e+g) = f x := by
  have hh := h x
  unfold triUp triDown at hh
  linarith only [hh.1,hh.2]

theorem triExact.row {P : Type*} [Add P] {f : P → ℝ} {e g : P} {m : ℕ}
    (h : triExact f e g m) (x : P) : f x + f (x+e) + f (x+e+e) = m := by
  have hh := (h (x+e)).1
  rw [triUp,h.diag x] at hh
  linarith only [hh]

theorem triExact.period {P : Type*} [Add P] {f : P → ℝ} {e g : P} {m : ℕ}
    (h : triExact f e g m) (x : P) : f (x+e+e+e) = f x := by
  linarith only [h.row x,h.row (x+e)]

theorem kMotifs_mem {m : ℕ} {A : KMotif} : A ∈ kMotifs m ↔ A.card = m := by
  simp [kMotifs]

end Stripe
