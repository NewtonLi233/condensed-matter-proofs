import Stripe.Model
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod

/-!
# Finite triangular tori and binary lattice gases

The energy here counts ordered pairs including the on-site and all period
images, without the factor 1/2. This convention makes the Fourier symbol
exactly the one in Model. The usual interaction energy per site is obtained
by subtracting the on-site term and dividing by twice the cell volume.
-/
noncomputable section
namespace Stripe
open Real Finset

abbrev Cell (L : ℕ) := ZMod L × ZMod L

variable {L : ℕ} [NeZero L]

def volume (L : ℕ) [NeZero L] : ℝ := Fintype.card (Cell L)

def red (L : ℕ) (v : Site) : Cell L := (v.1,v.2)

def IsBinary (f : Cell L → ℝ) : Prop := ∀ p, f p = 0 ∨ f p = 1

def density (f : Cell L → ℝ) : ℝ := (∑ p, f p) / volume L

def corr (f : Cell L → ℝ) (v : Cell L) : ℝ := ∑ p, f p * f (p+v)

def NN (f : Cell L → ℝ) : ℝ := corr f (1,0) + corr f (0,1) + corr f (1,-1)

def diffSq (f : Cell L → ℝ) (v : Cell L) : ℝ :=
  ∑ p, (f (p+v) - f p)^2

def defects (f : Cell L → ℝ) : ℝ :=
  diffSq f (2,0) + diffSq f (0,2) + diffSq f (2,-2)

def energy (V : Site → ℝ) (f : Cell L → ℝ) : ℝ :=
  ∑' v : Site, V v * corr f (red L v)

def nnFloor (ν : ℝ) : ℝ := max (max 0 (3*ν-1)) (6*ν-3)

def gasFloor (V : Site → ℝ) (a ν : ℝ) : ℝ :=
  symbol V 0 0 * ν^2 + symbol V π 0 * ν*(1-ν) +
    a * (2 * nnFloor ν - 6*ν^2 + 2*ν*(1-ν))

def periodTwo (f : Cell L → ℝ) : Prop :=
  (∀ p, f (p + (2,0)) = f p) ∧ (∀ p, f (p + (0,2)) = f p)

def equalM (V : Site → ℝ) : Prop :=
  symbol V 0 π = symbol V π 0 ∧ symbol V π π = symbol V π 0

theorem volume_pos (L : ℕ) [NeZero L] : 0 < volume L :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem volume_eq (L : ℕ) [NeZero L] : volume L = (L:ℝ)^2 := by
  simp [volume, Cell, Fintype.card_prod, ZMod.card, sq]

end Stripe
