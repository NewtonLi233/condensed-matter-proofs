import SingleCell.Basic

namespace SingleCell

/-- Finite sets of unit-weight displacements. A shift k takes (t,i) to (t+k,j). -/
abbrev Hops (T : Type) (n : ℕ) := Fin n → Fin n → Finset T

variable {T : Type} [AddCommGroup T] {n : ℕ}

def edge (G : Hops T n) (a b : T × Fin n) : Prop :=
  b.1 - a.1 ∈ G a.2 b.2

structure Valid (G : Hops T n) : Prop where
  loopless : ∀ i, 0 ∉ G i i
  undirected : ∀ i j k, k ∈ G i j ↔ -k ∈ G j i
  connected : ∀ a b, Relation.ReflTransGen (edge G) a b

theorem shift_invariance (G : Hops T n) (a b : T × Fin n) (r : T) :
    edge G (a.1 + r,a.2) (b.1 + r,b.2) ↔ edge G a b := by
  simp [edge]

variable [DecidableEq T]

/-- The eigen-equation on the entire lattice, for a state zero outside the origin cell. -/
def Localized (G : Hops T n) (x : ℝ) (u : Fin n → ℝ) : Prop :=
  (∃ i, u i ≠ 0) ∧ ∀ (t : T) (i : Fin n),
    (∑ j, ∑ k ∈ G i j, if t + k = 0 then u j else 0) = x * (if t = 0 then u i else 0)

end SingleCell
