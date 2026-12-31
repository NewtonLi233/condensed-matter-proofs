import LEL.Model
import LEL.Symmetry

/-!
# Nested point-symmetric patches with bounded translational overlap

Keep the origin and the six axial unit vectors at each scale 1, 5, ..., 5^(N-1).
Modulo five, the six unit vectors are all different and none is zero. A shift
divisible by five descends one scale. For any other shift there are at most
two unit-to-unit pairs and at most one mixed pair in each direction.
-/

namespace LEL
open Finset

/-- The six nearest neighbours of the origin, excluding the origin. -/
def sparseUnit : Patch := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

private def quint (p : Site) : Site := (5 * p.1, 5 * p.2)

/-- At step N, the patch contains N complete six-site shells and the origin. -/
def sparse : ℕ → Patch
  | 0 => {0}
  | n + 1 => sparseUnit ∪ (sparse n).image quint

theorem sparseUnit_card : sparseUnit.card = 6 := by decide

theorem sparseUnit_mem (p : Site) :
    p ∈ sparseUnit ↔ p ≠ 0 ∧ |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1+p.2| ≤ 1 := by
  change p ∈ sparseUnit ↔ p ≠ (0, 0) ∧ _
  simp only [sparseUnit, mem_insert, mem_singleton, Ne, Prod.ext_iff, abs_le]
  omega

private theorem quint_inj : Function.Injective quint := by
  intro p q h
  simp only [quint, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private theorem quint_add (p q : Site) : quint (p + q) = quint p + quint q := by
  apply Prod.ext <;> simp only [quint, Prod.fst_add, Prod.snd_add] <;> omega

private theorem quint_sub (p q : Site) : quint (p - q) = quint p - quint q := by
  apply Prod.ext <;> simp only [quint, Prod.fst_sub, Prod.snd_sub] <;> omega

private theorem quint_not_unit (p : Site) : quint p ∉ sparseUnit := by
  simp only [sparseUnit_mem, quint, abs_le, Ne, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  omega

private theorem same_unit_residue {p q : Site} (hp : p ∈ sparseUnit) (hq : q ∈ sparseUnit)
    (w : Site) (h : p - q = quint w) : p = q := by
  simp only [sparseUnit_mem, abs_le] at hp hq
  simp only [Prod.ext_iff, quint, Prod.fst_sub, Prod.snd_sub] at h
  exact Prod.ext (by omega) (by omega)

theorem sparse_card (N : ℕ) : (sparse N).card = 6 * N + 1 := by
  induction N with
  | zero => simp [sparse]
  | succ n ih =>
    have hd : Disjoint sparseUnit ((sparse n).image quint) := by
      apply disjoint_left.mpr
      intro x hx hs
      obtain ⟨y, _, rfl⟩ := mem_image.mp hs
      exact quint_not_unit _ hx
    rw [sparse, card_union_of_disjoint hd, sparseUnit_card,
      card_image_of_injective _ quint_inj, ih]
    omega

theorem sparse_zero (n : ℕ) : (0 : Site) ∈ sparse n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih =>
    rw [sparse]
    exact mem_union_right _ (mem_image.mpr ⟨0, ih, rfl⟩)

theorem sparse_nested : Monotone sparse := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr (sparse_zero 1)
  | succ n ih =>
    change sparseUnit ∪ (sparse n).image quint ⊆ sparseUnit ∪ (sparse (n+1)).image quint
    exact union_subset_union (Subset.refl _) (image_mono quint ih)

private theorem map_quint (g : Sym) (p : Site) : g (quint p) = quint (g p) := by
  exact map_zsmul g (5 : ℤ) p

theorem sparse_stableD (N : ℕ) : Stable (sparse N) dSix := by
  induction N with
  | zero =>
    intro g _ x
    simp only [sparse, mem_singleton, map_eq_zero_iff g g.injective]
  | succ n ih =>
    intro g hg x
    have hu : g x ∈ sparseUnit ↔ x ∈ sparseUnit := by
      rw [sparseUnit_mem, sparseUnit_mem, map_ne_zero_iff g g.injective]
      exact and_congr_right' (dSix_preserves g hg x 1)
    rw [sparse, mem_union, mem_union, hu]
    apply or_congr_right'
    intro _
    constructor
    · intro h
      obtain ⟨p, hp, he⟩ := mem_image.mp h
      refine mem_image.mpr ⟨g.symm p, ?_, ?_⟩
      · exact (ih g hg _).mp (by rwa [g.apply_symm_apply])
      · apply g.injective
        rwa [map_quint, g.apply_symm_apply]
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      rw [map_quint]
      exact mem_image_of_mem _ ((ih g hg _).mpr hp)

theorem sparse_stableC (N : ℕ) : Stable (sparse N) cSix :=
  fun g hg => sparse_stableD N g (cSix_subset_dSix hg)

-- For the six-site shell every nonzero difference appears at most twice.
-- The kernel evaluates the 36 ordered pairs directly.
private theorem sparseUnit_pairs :
    ∀ x ∈ sparseUnit, ∀ y ∈ sparseUnit, x ≠ y →
      (sparseUnit.filter (fun p => p + (y-x) ∈ sparseUnit)).card ≤ 2 := by decide

private theorem sparseUnit_overlap (v : Site) (hv : v ≠ 0) :
    (sparseUnit.filter (fun p => p + v ∈ sparseUnit)).card ≤ 2 := by
  by_cases h : (sparseUnit.filter (fun p => p + v ∈ sparseUnit)).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    have hne : x ≠ x + v := fun he => hv (add_left_cancel (he.symm.trans (add_zero x).symm))
    simpa only [add_sub_cancel_left] using sparseUnit_pairs x h₁ (x+v) h₂ hne
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

private theorem quint_overlap (S : Patch) (w : Site) (hw : w ≠ 0) :
    ((sparseUnit ∪ S.image quint).filter (fun x => x + quint w ∈ sparseUnit ∪ S.image quint))
      ⊆ (S.filter (fun x => x+w ∈ S)).image quint := by
  intro x hx
  obtain ⟨hs, ht⟩ := mem_filter.mp hx
  rcases mem_union.mp hs with hu | hq
  · exfalso
    rcases mem_union.mp ht with hu' | hq'
    · have he := same_unit_residue hu' hu w (add_sub_cancel_left x (quint w))
      exact hw (quint_inj (add_left_cancel (he.trans (add_zero x).symm)))
    · obtain ⟨p, _, he⟩ := mem_image.mp hq'
      exact quint_not_unit (p-w) (by rwa [quint_sub, he, add_sub_cancel_right])
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    rw [← quint_add] at ht
    obtain ⟨z, hz, he⟩ := mem_image.mp ((mem_union.mp ht).resolve_left (quint_not_unit _))
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, quint_inj he ▸ hz⟩, rfl⟩

private theorem nonquint_overlap (S : Patch) (v : Site) (hv : v ≠ 0)
    (h : ¬∃ w, v = quint w) :
    ((sparseUnit ∪ S.image quint).filter
      (fun x => x+v ∈ sparseUnit ∪ S.image quint)).card ≤ 4 := by
  let A := sparseUnit.filter (fun x => x+v ∈ sparseUnit)
  let B := sparseUnit.filter (fun x => x+v ∈ S.image quint)
  let C := (S.image quint).filter (fun x => x+v ∈ sparseUnit)
  have ha : A.card ≤ 2 := sparseUnit_overlap v hv
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a, e⟩ := mem_filter.mp hx
    obtain ⟨b, f⟩ := mem_filter.mp hy
    obtain ⟨p, _, ep⟩ := mem_image.mp e
    obtain ⟨q, _, eq⟩ := mem_image.mp f
    exact same_unit_residue a b (p-q) (by rw [quint_sub, ep, eq, add_sub_add_right_eq_sub])
  have hc : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨e, a⟩ := mem_filter.mp hx
    obtain ⟨f, b⟩ := mem_filter.mp hy
    obtain ⟨p, _, ep⟩ := mem_image.mp e
    obtain ⟨q, _, eq⟩ := mem_image.mp f
    apply add_right_cancel (b := v)
    exact same_unit_residue a b (p-q) (by rw [quint_sub, ep, eq, add_sub_add_right_eq_sub])
  have cover : ((sparseUnit ∪ S.image quint).filter
      (fun x => x+v ∈ sparseUnit ∪ S.image quint)) ⊆ A ∪ B ∪ C := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    rcases mem_union.mp h₁ with a | a <;> rcases mem_union.mp h₂ with b | b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨a,b⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a,b⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨a,b⟩)
    · obtain ⟨p, _, ep⟩ := mem_image.mp a
      obtain ⟨q, _, eq⟩ := mem_image.mp b
      exact (h ⟨q-p, by rw [quint_sub, ep, eq, add_sub_cancel_left]⟩).elim
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ha hb)) hc))

/-- Every nonzero lattice translation has overlap at most four, uniformly in N. -/
theorem sparse_shift_le (N : ℕ) (v : Site) (hv : v ≠ 0) :
    ((sparse N).filter (fun x => x+v ∈ sparse N)).card ≤ 4 := by
  induction N generalizing v with
  | zero =>
    exact (card_le_card (filter_subset _ _)).trans (by simp [sparse])
  | succ n ih =>
    rw [sparse]
    by_cases h : ∃ w, v = quint w
    · obtain ⟨w, rfl⟩ := h
      have hw : w ≠ 0 := fun e => hv (by rw [e]; rfl)
      exact (card_le_card (quint_overlap _ w hw)).trans (card_image_le.trans (ih w hw))
    · exact nonquint_overlap _ v hv h

/-- The bound four is attained on every patch containing the first shell. -/
theorem sparse_shift_eq (N : ℕ) (hN : 1 ≤ N) :
    ((sparse N).filter (fun x => x + ((1, 0) : Site) ∈ sparse N)).card = 4 := by
  apply le_antisymm (sparse_shift_le N _ (by decide))
  have h : ((sparse 1).filter (fun x => x + ((1, 0) : Site) ∈ sparse 1)).card = 4 := by decide
  rw [← h]
  apply card_le_card
  intro x hx
  obtain ⟨ha, hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sparse_nested hN ha, sparse_nested hN hb⟩

end LEL
