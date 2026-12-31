import FlatBand.Graph

namespace FlatBand

/-- A nonzero finitely supported eigenstate on the full two-orbit lattice.
The two cross-orbit sums use opposite displacements. -/
def Cell.CompactAt (G : Cell) (E : ℂ) : Prop :=
  ∃ u v : ℤ → ℂ,
    (∃ x, u x ≠ 0 ∨ v x ≠ 0) ∧
    (∃ s : Finset ℤ, ∀ x, x ∉ s → u x = 0 ∧ v x = 0) ∧
    ∀ x : ℤ,
      (∑ k ∈ G.a, u (x + k)) + (∑ k ∈ G.c, v (x + k)) = E * u x ∧
      (∑ k ∈ G.b, v (x + k)) + (∑ k ∈ G.c, u (x - k)) = E * v x

variable {n : ℕ} {p q : Fin n → ℤ}

/-- The sum of unit point masses at all marks of one ruler. -/
noncomputable def pulses (p : Fin n → ℤ) (x : ℤ) : ℂ :=
  ∑ i, if x = p i then 1 else 0

theorem pulses_at (hp : Ruler p) (i : Fin n) : pulses p (p i) = 1 := by
  simp [pulses, hp.1.eq_iff]

theorem pulses_outside (x : ℤ) (hx : x ∉ Finset.univ.image p) : pulses p x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun h => hx (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))

theorem compact_expand_inside (hp : Ruler p) (f : ℤ → ℂ) :
    (∑ k ∈ inside p, f k) + (n : ℂ) * f 0 = ∑ i, ∑ j, f (p i - p j) := by
  unfold inside
  rw [Finset.sum_image]
  · let S := (Finset.univ : Finset (Fin n × Fin n))
    let off := fun ij : Fin n × Fin n => ij.1 ≠ ij.2
    let F := fun ij : Fin n × Fin n => f (p ij.1 - p ij.2)
    have hd : (∑ ij ∈ S.filter (fun ij => ¬ off ij), F ij) = (n : ℂ) * f 0 := by
      unfold S
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp [off, F]
    rw [← hd, Finset.sum_filter_add_sum_filter_not S off F]
    exact Fintype.sum_prod_type F
  · intro ij hij kl hkl heq
    exact Prod.ext
      (hp.2 _ _ _ _ (Finset.mem_filter.mp hij).2 (Finset.mem_filter.mp hkl).2 heq).1
      (hp.2 _ _ _ _ (Finset.mem_filter.mp hij).2 (Finset.mem_filter.mp hkl).2 heq).2

theorem compact_expand_cross (hc : Mixed p q) (f : ℤ → ℂ) :
    (∑ k ∈ between p q, f k) = ∑ i, ∑ j, f (p i - q j) := by
  unfold between
  rw [Finset.sum_image, Fintype.sum_prod_type]
  intro ij _ kl _ heq
  exact Prod.ext (hc _ _ _ _ heq).1 (hc _ _ _ _ heq).2

/-- In the double sums, the omitted diagonal contributes n copies of the pulse.
All other terms cancel by interchanging the last two marks. -/
theorem pulse_identity (hp : Ruler p) (hc : Mixed p q) (x : ℤ) :
    (∑ k ∈ inside p, pulses q (x + k)) + (n : ℂ) * pulses q x =
    ∑ k ∈ between p q, pulses p (x + k) := by
  have h := compact_expand_inside hp (fun k => pulses q (x + k))
  simp only [add_zero] at h
  rw [h, compact_expand_cross hc (fun k => pulses p (x + k))]
  apply Finset.sum_congr rfl
  intro i _
  unfold pulses
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  have heq : x + (p i - p l) = q j ↔ x + (p i - q j) = p l := by omega
  simp only [heq]

theorem compact_flip (hc : Mixed p q) : Mixed q p := by
  intro i j k l heq
  exact (hc j i l k (by omega)).symm

theorem compact_reverse_cross (hc : Mixed p q) (f : ℤ → ℂ) (x : ℤ) :
    (∑ k ∈ between p q, f (x - k)) = ∑ k ∈ between q p, f (x + k) := by
  rw [compact_expand_cross hc (fun k => f (x - k)),
      compact_expand_cross (compact_flip hc) (fun k => f (x + k)),
      Finset.sum_comm]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]

/-- An explicit compact eigenstate with signs (+,−) on marks (q,p). -/
theorem compact_flat (M : Marks n) (hn : 2 ≤ n) :
    M.cell.CompactAt (-(n : ℂ)) := by
  refine ⟨pulses M.q, fun x => -pulses M.p x, ?_, ?_, ?_⟩
  · let i : Fin n := ⟨0, by omega⟩
    exact ⟨M.q i, Or.inl (by rw [pulses_at M.hq]; exact one_ne_zero)⟩
  · refine ⟨Finset.univ.image M.q ∪ Finset.univ.image M.p, ?_⟩
    intro x hx
    rw [Finset.mem_union, not_or] at hx
    exact ⟨pulses_outside x hx.1, by simp only [pulses_outside x hx.2, neg_zero]⟩
  · intro x
    simp only [Marks.cell, Finset.sum_neg_distrib]
    constructor
    · rw [← pulse_identity M.hp M.hc x]
      ring
    · rw [compact_reverse_cross M.hc (pulses M.q) x, ← pulse_identity M.hq (compact_flip M.hc) x]
      ring

end FlatBand
