import SingleCell.Model
import Mathlib.Algebra.BigOperators.Fin

namespace SingleCell

/-- A complete bipartite graph between {0,1,2} and {3,4}, with
the triangle {2,5,6} attached at vertex 2. -/
def sevenCore (i j : Fin 7) : Bool :=
  decide ((i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 5) ∨
    (j.val < 3 ∧ 3 ≤ i.val ∧ i.val < 5) ∨
    ((i.val = 2 ∨ 5 ≤ i.val) ∧ (j.val = 2 ∨ 5 ≤ j.val) ∧ i.val ≠ j.val))

/-- Between successive cells, all four pairs on {2,3} are joined. -/
def sevenBridge (i j : Fin 7) : Bool :=
  decide ((i.val = 2 ∨ i.val = 3) ∧ (j.val = 2 ∨ j.val = 3))

def seven : Hops ℤ 7 := fun i j =>
  if sevenCore i j then
    if sevenBridge i j then {0, 1, -1} else {0}
  else
    if sevenBridge i j then {1, -1} else ∅

theorem seven_mem (i j : Fin 7) (k : ℤ) :
    k ∈ seven i j ↔
    (k = 0 ∧ sevenCore i j) ∨ ((k = 1 ∨ k = -1) ∧ sevenBridge i j) := by
  cases hc : sevenCore i j <;> cases hb : sevenBridge i j <;> simp [seven, hc, hb]

theorem seven_connected (a b : ℤ × Fin 7) :
    Relation.ReflTransGen (edge seven) a b := by
  have inside (t : ℤ) (i j : Fin 7) (h : sevenCore i j = true) :
      edge seven (t,i) (t,j) := by
    exact (seven_mem i j _).mpr (Or.inl ⟨sub_self _, h⟩)
  have paths : ∀ i : Fin 7, i = 2 ∨
      (sevenCore i 2 = true ∧ sevenCore 2 i = true) ∨
      (sevenCore i 3 = true ∧ sevenCore 3 i = true) := by decide
  have hub (t : ℤ) (i : Fin 7) :
      Relation.ReflTransGen (edge seven) (t,i) (t,2) ∧
      Relation.ReflTransGen (edge seven) (t,2) (t,i) := by
    rcases paths i with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · subst i
      exact ⟨.refl, .refl⟩
    · exact ⟨.single (inside t i 2 h), .single (inside t 2 i h')⟩
    · exact ⟨(Relation.ReflTransGen.single (inside t i 3 h)).tail (inside t 3 2 (by decide)),
        (Relation.ReflTransGen.single (inside t 2 3 (by decide))).tail (inside t 3 i h')⟩
  have along (t d : ℤ) : Relation.ReflTransGen (edge seven) (t,2) (t+d,2) := by
    induction d using Int.induction_on with
    | hz => rw [add_zero]
    | hp k ih =>
      apply ih.tail
      change t + ((k : ℤ) + 1) - (t + k) ∈ seven 2 2
      exact (seven_mem 2 2 _).mpr (Or.inr ⟨Or.inl (by omega), by decide⟩)
    | hn k ih =>
      apply ih.tail
      change t + (-(k : ℤ) - 1) - (t + -(k : ℤ)) ∈ seven 2 2
      exact (seven_mem 2 2 _).mpr (Or.inr ⟨Or.inr (by omega), by decide⟩)
  obtain ⟨s,i⟩ := a
  obtain ⟨t,j⟩ := b
  have path := along s (t - s)
  rw [show s + (t - s) = t by omega] at path
  exact ((hub s i).1.trans path).trans (hub t j).2

theorem seven_valid : Valid seven := by
  have noLoops : ∀ i : Fin 7, sevenCore i i = false := by decide
  have coreSymm : ∀ i j : Fin 7, sevenCore i j = sevenCore j i := by decide
  have bridgeSymm : ∀ i j : Fin 7, sevenBridge i j = sevenBridge j i := by decide
  refine ⟨?_, ?_, seven_connected⟩
  · intro i
    simp [seven_mem, noLoops]
  · intro i j k
    rw [seven_mem, seven_mem, coreSymm i j, bridgeSymm i j,
      show -k = 0 ↔ k = 0 by omega, show -k = 1 ↔ k = -1 by omega,
      show -k = -1 ↔ k = 1 by omega, show k = -1 ∨ k = 1 ↔ k = 1 ∨ k = -1 by omega]

/-- Coordinates in the reference cell, extended by zero in Localized. -/
noncomputable def sevenState (x : ℝ) (i : Fin 7) : ℝ :=
  if i.val < 2 then -4 else
    if i.val = 2 then 2*x else
      if i.val < 5 then -(2*x) else 4+x

theorem seven_inside {x : ℝ} (hx : x^2 + x = 4) (i : Fin 7) :
    (∑ j, if sevenCore i j then sevenState x j else 0) = x * sevenState x i := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, sevenCore, sevenState] <;> linarith

theorem seven_outside (x : ℝ) (i : Fin 7) :
    (∑ j, if sevenBridge i j then sevenState x j else 0) = 0 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, sevenBridge, sevenState]

theorem seven_terms (t : ℤ) (i j : Fin 7) (v : ℝ) :
    (∑ k ∈ seven i j, if t + k = 0 then v else 0) =
    (if t = 0 then (if sevenCore i j then v else 0) else 0) +
    (if t + 1 = 0 then (if sevenBridge i j then v else 0) else 0) +
    (if t + -1 = 0 then (if sevenBridge i j then v else 0) else 0) := by
  cases hc : sevenCore i j <;> cases hb : sevenBridge i j <;>
    norm_num [seven, hc, hb, Finset.sum_insert, add_assoc]

/-- Both roots work. The two adjacent cells only receive the cancelling pair. -/
theorem seven_flat {x : ℝ} (hx : x^2 + x = 4) : ∃ u, Localized seven x u := by
  refine ⟨sevenState x, ⟨0, by norm_num [sevenState]⟩, ?_⟩
  intro t i
  simp_rw [seven_terms]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  by_cases ht : t = 0 <;> by_cases hp : t + 1 = 0 <;> by_cases hm : t + -1 = 0 <;>
    simp [ht, hp, hm, seven_inside hx, seven_outside]

end SingleCell
