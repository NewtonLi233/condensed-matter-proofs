import LEL.EffectiveUpper
import LEL.Symmetry

/-!
# Large overlaps can be lost entirely to a lattice reflection

Row `j` consists of the endpoints `(±1-3^j, 2·3^j)` of a horizontal
segment. Reflection in the perpendicular bisector exchanges its endpoints
and preserves the triangular lattice. The two horizontal translates have
overlap exactly half the patch, but all their subpatterns are mirror copies.
Every nonhorizontal translation starts in at most one row.
-/

noncomputable section
namespace LEL

open Finset
open scoped Classical

def mirrorRef : Sym := (rotN 4).trans axisSwap

theorem mirrorRef_apply (x : Site) : mirrorRef x = (-x.1 - x.2, x.2) := by
  simp only [mirrorRef, rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply,
    axisSwap_apply, Prod.mk.injEq]
  omega

theorem mirrorRef_square : mirrorRef.trans mirrorRef = AddEquiv.refl Site := by
  apply AddEquiv.ext
  intro x
  simp only [AddEquiv.trans_apply, mirrorRef_apply, AddEquiv.refl_apply, Prod.ext_iff, and_true]
  omega

def mirrorGroup : Finset Sym := {AddEquiv.refl Site, mirrorRef}

theorem mirrorGroup_subset : mirrorGroup ⊆ dSix := by
  intro g hg
  rcases mem_insert.mp hg with rfl | hg
  · exact dSix_id
  rw [mem_singleton] at hg
  exact mem_dSix.mpr (Or.inr ⟨_, rotN_mem_cSix 4, hg.symm⟩)

theorem mirrorGroup_card : mirrorGroup.card = 2 := by
  have hne : AddEquiv.refl Site ≠ mirrorRef := by
    intro he
    have h := AddEquiv.congr_fun he ((1, 0) : Site)
    rw [mirrorRef_apply, AddEquiv.refl_apply] at h
    exact (by decide : ((1, 0) : Site) ≠ (-1 - 0, 0)) h
  rw [mirrorGroup, card_insert_of_not_mem (by simpa only [mem_singleton] using hne),
    card_singleton]

def mirrorColumn (N : ℕ) (s : ℤ) : Patch :=
  (range N).image (fun j => (s - 3 ^ j, 2 * 3 ^ j))

def mirrorPatch (N : ℕ) : Patch := mirrorColumn N (-1) ∪ mirrorColumn N 1

theorem mem_mirrorColumn (N : ℕ) (s : ℤ) (x : Site) :
    x ∈ mirrorColumn N s ↔
      (∃ j < N, x.2 = 2 * (3 : ℤ)^j) ∧ 2*x.1 + x.2 = 2*s := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact ⟨⟨j, mem_range.mp hj, rfl⟩, by dsimp; omega⟩
  · rintro ⟨⟨j, hj, he⟩, h⟩
    refine mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩
    simp only [Prod.ext_iff]
    omega

theorem mem_mirrorPatch (N : ℕ) (x : Site) :
    x ∈ mirrorPatch N ↔
      (∃ j < N, x.2 = 2 * (3 : ℤ)^j) ∧ (2*x.1 + x.2 = -2 ∨ 2*x.1 + x.2 = 2) := by
  rw [mirrorPatch, mem_union, mem_mirrorColumn, mem_mirrorColumn, ← and_or_left]
  rfl

private theorem height_strict : StrictMono (fun j : ℕ => (3 : ℤ) ^ j) :=
  pow_right_strictMono₀ (by decide)

theorem mirrorColumn_card (N : ℕ) (s : ℤ) : (mirrorColumn N s).card = N := by
  unfold mirrorColumn
  rw [card_image_of_injective, card_range]
  intro i j h
  simp only [Prod.mk.injEq] at h
  apply height_strict.injective
  change (3 : ℤ)^i = 3^j
  omega

theorem mirror_card (N : ℕ) : (mirrorPatch N).card = 2 * N := by
  have hd : Disjoint (mirrorColumn N (-1)) (mirrorColumn N 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [mem_mirrorColumn] at hx hy
    omega
  rw [mirrorPatch, card_union_of_disjoint hd, mirrorColumn_card, mirrorColumn_card, two_mul]

theorem mirror_nested : Monotone mirrorPatch := by
  intro m n hmn x hx
  obtain ⟨⟨j, hj, h⟩, hp⟩ := (mem_mirrorPatch m x).mp hx
  exact (mem_mirrorPatch n x).mpr ⟨⟨j, hj.trans_le hmn, h⟩, hp⟩

theorem mirror_pointGroup (N : ℕ) : PointGroup (mirrorPatch N) mirrorGroup := by
  refine ⟨mem_insert_self _ _, ?_, ?_⟩
  · simp only [mirrorGroup, mem_insert, mem_singleton]
    rintro g (rfl | rfl) h (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl mirrorRef_square
  · intro g hg x
    simp only [mirrorGroup, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact Iff.rfl
    · rw [mem_mirrorPatch, mem_mirrorPatch, mirrorRef_apply]
      apply and_congr_right'
      omega

/-- Every nontrivial horizontal displacement between sites is exactly
    the action of the same reflection at every site in the overlap. -/
theorem mirror_horizontal {N : ℕ} {v x : Site} (hn : v ≠ 0) (hy : v.2 = 0)
    (hx : x ∈ overlap (mirrorPatch N) v) : mirrorRef x = x + v := by
  obtain ⟨ha, hb⟩ := mem_filter.mp hx
  have h1 := ((mem_mirrorPatch _ _).mp ha).2
  have h2 := ((mem_mirrorPatch _ _).mp hb).2
  change v ≠ (0, 0) at hn
  simp only [mirrorRef_apply, Ne, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hn h2 ⊢
  omega

theorem mirror_not_distinguishes (N : ℕ) {v : Site} (hn : v ≠ 0) (hy : v.2 = 0) :
    ¬ distinguishes (mirrorPatch N) mirrorGroup v := by
  rintro ⟨A, hA, hsep⟩
  apply hsep mirrorRef (mem_insert_of_mem (mem_singleton_self _))
  exact image_congr (fun _ hx => mirror_horizontal hn hy (hA hx))

private theorem mirror_column_overlap (N : ℕ) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    overlap (mirrorPatch N) (2*s, 0) = mirrorColumn N (-s) := by
  ext x
  simp only [overlap, mem_filter, mem_mirrorPatch, mem_mirrorColumn, Prod.fst_add,
    Prod.snd_add, add_zero]
  constructor
  · rintro ⟨⟨hm, h1⟩, _, h2⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, h1⟩
    exact ⟨⟨hm, by omega⟩, hm, by omega⟩

theorem mirror_right_overlap (N : ℕ) :
    (overlap (mirrorPatch N) (2, 0)).card = N :=
  (congrArg card (mirror_column_overlap N 1 (Or.inr rfl))).trans (mirrorColumn_card _ _)

theorem mirror_left_overlap (N : ℕ) :
    (overlap (mirrorPatch N) (-2, 0)).card = N :=
  (congrArg card (mirror_column_overlap N (-1) (Or.inl rfl))).trans (mirrorColumn_card _ _)

private theorem height_gap {i j : ℕ} (h : (3 : ℤ)^i < 3^j) :
    3 * (3 : ℤ)^i ≤ 3^j := by
  have hij : i < j := height_strict.lt_iff_lt.mp h
  rw [mul_comm, ← pow_succ]
  exact height_strict.monotone hij

private theorem gap_contradiction {a b c d : ℕ} (hb : (3 : ℤ)^b < 3^a)
    (hc : (3 : ℤ)^c < 3^a) (he : (3 : ℤ)^a - 3^b = 3^c - 3^d) : False := by
  have h1 := height_gap hb
  have h2 := height_gap hc
  have hd := pow_pos (by decide : (0 : ℤ) < 3) d
  omega

/-- Every nonzero ordered difference of powers of three determines
    its two endpoints. -/
theorem ternary_difference_unique {a b c d : ℕ} (hne : (3 : ℤ)^a ≠ 3^b)
    (he : (3 : ℤ)^a - 3^b = 3^c - 3^d) : a = c ∧ b = d := by
  have hh : (3 : ℤ)^a = 3^c := by
    rcases lt_or_gt_of_ne hne with h | h
    · have he' : (3 : ℤ)^b - 3^a = 3^d - 3^c := by omega
      have h' : (3 : ℤ)^c < 3^d := by omega
      have hl : ¬ (3 : ℤ)^d < 3^b := fun h₁ => gap_contradiction h h₁ he'
      have hr : ¬ (3 : ℤ)^b < 3^d := fun h₂ => gap_contradiction h' h₂ he'.symm
      omega
    · have h' : (3 : ℤ)^d < 3^c := by omega
      have hl : ¬ (3 : ℤ)^c < 3^a := fun h₁ => gap_contradiction h h₁ he
      have hr : ¬ (3 : ℤ)^a < 3^c := fun h₂ => gap_contradiction h' h₂ he.symm
      omega
  exact ⟨height_strict.injective hh, height_strict.injective (by omega)⟩

private theorem row_pair {N : ℕ} {v x : Site} (hx : x ∈ overlap (mirrorPatch N) v) :
    ∃ i j : ℕ, x.2 = 2 * (3 : ℤ)^i ∧ x.2 + v.2 = 2 * (3 : ℤ)^j := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  obtain ⟨i, _, hi⟩ := ((mem_mirrorPatch _ _).mp h1).1
  obtain ⟨j, _, hj⟩ := ((mem_mirrorPatch _ _).mp h2).1
  exact ⟨i, j, hi, hj⟩

theorem mirror_nonhorizontal (N : ℕ) {v : Site} (hv : v.2 ≠ 0) :
    (overlap (mirrorPatch N) v).card ≤ 2 := by
  by_cases h : (overlap (mirrorPatch N) v).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨i, j, hi, hj⟩ := row_pair hx
    let b := (3 : ℤ)^i
    have hsub : overlap (mirrorPatch N) v ⊆
        ({(-1-b, 2*b), (1-b, 2*b)} : Patch) := by
      intro y hy
      obtain ⟨k, l, hk, hl⟩ := row_pair hy
      have h1 : (3 : ℤ)^i ≠ 3^j := by omega
      have h2 : (3 : ℤ)^i - 3^j = 3^k - 3^l := by omega
      obtain ⟨rfl, rfl⟩ := ternary_difference_unique h1 h2
      have hm := ((mem_mirrorPatch _ _).mp (mem_filter.mp hy).1).2
      simp only [b, mem_insert, mem_singleton, Prod.ext_iff]
      omega
    exact (card_le_card hsub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    decide

theorem mirror_max_le (N : ℕ) : maxOverlap (mirrorPatch N) mirrorGroup ≤ 2 := by
  apply Finset.sup_le
  intro v hv
  obtain ⟨hd, he⟩ := mem_filter.mp hv
  have hn := (mem_erase.mp hd).1
  exact mirror_nonhorizontal N (fun hy => mirror_not_distinguishes N hn hy he)

theorem mirror_max_eq (N : ℕ) (hn : 2 ≤ N) :
    maxOverlap (mirrorPatch N) mirrorGroup = 2 := by
  refine le_antisymm (mirror_max_le _) ?_
  let v : Site := (-2, 4)
  have hx : ((-2, 2) : Site) ∈ mirrorPatch N := mirror_nested hn (by decide)
  have hy : ((-4, 6) : Site) ∈ mirrorPatch N := mirror_nested hn (by decide)
  have hd : v ∈ goodDirs (mirrorPatch N) mirrorGroup := by
    refine mem_filter.mpr ⟨?_, ?_⟩
    · refine mem_erase.mpr ⟨by decide, ?_⟩
      exact mem_image.mpr ⟨((-4, 6), (-2, 2)), mem_product.mpr ⟨hy, hx⟩, rfl⟩
    · refine ⟨{(-2, 2)}, singleton_subset_iff.mpr (mem_filter.mpr ⟨hx, hy⟩), ?_⟩
      intro g hg
      simp only [mirrorGroup, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl <;>
        simp only [shift, image_singleton, singleton_inj, mirrorRef_apply,
          AddEquiv.refl_apply, v] <;> decide
  refine le_trans ?_ (le_sup (f := fun w => (overlap (mirrorPatch N) w).card) hd)
  have hsub : ({(-2, 2), (0, 2)} : Patch) ⊆ overlap (mirrorPatch N) v := by
    intro x hx'
    have hb : ({(-2, 2), (0, 2)} : Patch) ⊆ overlap (mirrorPatch 2) (-2, 4) := by decide
    obtain ⟨ha, hb'⟩ := mem_filter.mp (hb hx')
    exact mem_filter.mpr ⟨mirror_nested hn ha, mirror_nested hn hb'⟩
  exact le_trans (by decide : 2 ≤ ({(-2, 2), (0, 2)} : Patch).card) (card_le_card hsub)

theorem mirror_dim_bound (N : ℕ) :
    dimD (mirrorPatch N) mirrorGroup ≤ 4 * (mirrorPatch N).card ^ 2 := by
  refine (upper_effective (mirror_pointGroup N)).trans ?_
  rw [mul_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (mirror_max_le N))

end LEL
