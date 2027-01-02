import Stripe.Gaussian

/-! Triangular three-sublattice ordering. Coordinates are modulo the reciprocal lattice. -/
noncomputable section
namespace Stripe
open Real

def Kx : ℝ := 4*π/3
def Ky : ℝ := 2*π/3

def KSupports (V : Site → ℝ) (a : ℝ) : Prop :=
  ∀ x y : ℝ, symbol V Kx Ky + a * (nn x y + 3) ≤ symbol V x y

def KCertificate (V : Site → ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ KSupports V a

def KAdmissible (V : Site → ℝ) : Prop := Summable V ∧ KCertificate V

end Stripe
