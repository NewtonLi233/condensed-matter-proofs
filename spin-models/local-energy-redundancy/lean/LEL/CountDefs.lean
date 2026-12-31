import LEL.Model
import LEL.Hexagon

/-! Nonempty support counts for point-group traces. -/
noncomputable section
namespace LEL
open Finset
open scoped Classical

/-- Count all nonempty subsets satisfying a predicate, without identifying translations. -/
def countNE (S : Patch) (Q : Patch → Prop) : ℕ :=
  ((S.powerset.erase ∅).filter Q).card

/-- The trace on local nonconstant monomials of the radius-r hexagon. -/
def ev (r : ℕ) (g : Sym) : ℕ :=
  countNE (hex r) (fun A => A.image g = A)

end LEL
