import FlatBand.Bloch

namespace FlatBand

open Finset

/-- A flat energy `-n` forces at least `2*n*(n-1)` distinct same-sublattice
displacements. Every displacement shared by both sublattices raises that
bound by one. -/
theorem union_lower (G : Cell) (n : ℕ) (hg : Valid G) (hf : G.FlatAt (-(n : ℂ))) :
    2 * (n ^ 2 - n) + (G.a ∩ G.b).card ≤ (G.a ∪ G.b).card := by
  obtain ⟨h₀, hΓ⟩ := lower_identities G.a G.b G.c n hg.zeroA hg.zeroB hg.revB
    ((flat_iff G n).mp hf)
  have bound := lower_arithmetic _ _ _ _ hΓ
  have := card_union_add_card_inter G.a G.b
  have hsub : n ≤ n ^ 2 := by nlinarith
  omega

def shell (r : ℕ) : Finset ℤ := (Icc (-(r : ℤ)) (r : ℤ)).erase 0

theorem shell_card (r : ℕ) : (shell r).card = 2*r := by
  rw [shell, card_erase_of_mem (by simp), Int.card_Icc]
  omega

theorem power_parity (k : ℤ) :
    (-1 : ℂ) ^ k = 1 - 2 * (if k % 2 = 1 then (1 : ℂ) else 0) := by
  by_cases ho : k % 2 = 1
  · have hev : Even (k - 1) := Int.even_iff.mpr (by omega)
    rw [if_pos ho, show k = k - 1 + 1 by omega, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      hev.neg_one_zpow, zpow_one]
    ring
  · have hev : Even k := Int.even_iff.mpr (by omega)
    rw [if_neg ho, hev.neg_one_zpow, mul_zero, sub_zero]

/-- The alternating sum at the zone edge is an integer. -/
def alternating (s : Finset ℤ) : ℤ :=
  s.card - 2 * ((s.filter fun k => k % 2 = 1).card : ℤ)

theorem alternating_cast (s : Finset ℤ) : symb s (-1) = (alternating s : ℂ) := by
  simp only [symb, power_parity, sum_sub_distrib, ← mul_sum, sum_boole]
  simp [alternating]

theorem alternating_mod (s : Finset ℤ) (hr : ∀ k : ℤ, k ∈ s ↔ -k ∈ s) :
    alternating s % 4 = (s.card : ℤ) % 4 := by
  let t := s.filter fun k => k % 2 = 1
  have rev (k : ℤ) : k ∈ t ↔ -k ∈ t := by
    simp only [t, mem_filter]
    exact and_congr (hr k) (by omega)
  have bij : (t.filter (fun k => 0 < k)).card = (t.filter (fun k => ¬0 < k)).card := by
    apply card_bij (fun k _ => -k)
    · intro k hk
      obtain ⟨hkt, hp⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(rev k).mp hkt, by omega⟩
    · intro x _ y _ h
      exact neg_injective h
    · intro k hk
      obtain ⟨hkt, hp⟩ := mem_filter.mp hk
      have ho := (mem_filter.mp hkt).2
      exact ⟨-k, mem_filter.mpr ⟨(rev k).mp hkt, by omega⟩, neg_neg k⟩
  have sum := filter_card_add_filter_neg_card_eq_card (s := t) (fun k => 0 < k)
  change ((s.card : ℤ) - 2 * t.card) % 4 = _
  omega

theorem alternating_shell (r : ℕ) (hr : r % 2 = 0) :
    symb (shell r) (-1) = 0 := by
  let flip := fun k : ℤ => if 0 < k then (r : ℤ) + 1 - k else -(r : ℤ) - 1 - k
  have mem (k : ℤ) (hk : k ∈ shell r) : flip k ∈ shell r := by
    simp only [shell, mem_erase, mem_Icc, flip] at hk ⊢
    split <;> omega
  have inv (k : ℤ) (hk : k ∈ shell r) : flip (flip k) = k := by
    simp only [shell, mem_erase, mem_Icc] at hk
    simp only [flip]
    split_ifs <;> omega
  have anti : symb (shell r) (-1) = -symb (shell r) (-1) := by
    unfold symb
    rw [← sum_neg_distrib]
    apply sum_bij' (fun k _ => flip k) (fun k _ => flip k) mem mem inv inv
    intro k _
    rw [power_parity, power_parity]
    have hflip : (flip k) % 2 = 1 ↔ k % 2 ≠ 1 := by
      unfold flip
      split <;> omega
    by_cases hp : k % 2 = 1
    · rw [if_pos hp, if_neg (mt hflip.mp (by simp [hp]))]
      ring
    · rw [if_neg hp, if_pos (hflip.mpr hp)]
      ring
  linear_combination anti / 2

theorem square_mod (k : ℤ) : k ^ 2 % 8 = (k % 4) ^ 2 % 8 := by
  have h : k = k % 4 + 4 * (k / 4) := by omega
  have eq : k ^ 2 = (k % 4) ^ 2 + 8 * ((k % 4) * (k / 4) + 2 * (k / 4) ^ 2) := by
    linear_combination (k + (k % 4 + 4 * (k / 4))) * h
  omega

theorem not_square_five (k : ℤ) : k ^ 2 % 8 ≠ 5 := by
  rw [square_mod]
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h <;> rw [h] <;> norm_num

/-- At the limiting radius the two diagonal symbols add to zero at z = -1.
The flat-band determinant would make an integer square equal to 5 modulo 8. -/
theorem radius_three_mod_four (G : Cell) (n : ℕ) (hn : n % 4 = 3)
    (hg : Valid G) (hf : G.FlatAt (-(n : ℂ))) :
    ∃ k ∈ G.a ∪ G.b, n ^ 2 - n + 1 ≤ k.natAbs := by
  let r := n ^ 2 - n
  have hsq : (n : ℤ) ^ 2 % 8 = 1 := by
    rw [square_mod, show (n : ℤ) % 4 = 3 by omega]
    norm_num
  have hn2 : (n : ℤ) ^ 2 = (↑(n ^ 2) : ℤ) := by simp
  have hsub : n ≤ n ^ 2 := by nlinarith
  have hr : r % 4 = 2 := by omega
  by_contra no
  have sub : G.a ∪ G.b ⊆ shell r := by
    intro k hk
    have hne : k ≠ 0 := by
      rintro rfl
      exact (mem_union.mp hk).elim hg.zeroA hg.zeroB
    have hsmall : ¬ r + 1 ≤ k.natAbs := fun h => no ⟨k, hk, h⟩
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have le := card_le_card sub
  have lb := union_lower G n hg hf
  have card := shell_card r
  have full := eq_of_subset_of_card_le sub (by omega)
  have det := (flat_iff G n).mp hf
  have c0 := (lower_identities G.a G.b G.c n hg.zeroA hg.zeroB hg.revB det).1
  have total := card_union_add_card_inter G.a G.b
  obtain ⟨hdisj, hab⟩ := (sharp_lower_eq_iff G.a G.b G.c n hg.zeroA hg.zeroB hg.revB det).mp
    (by omega)
  have ha : G.a.card = r := by omega
  have sum : symb G.a (-1) + symb G.b (-1) = 0 := by
    unfold symb
    rw [← sum_union (disjoint_iff_inter_eq_empty.mpr hdisj), full]
    exact alternating_shell r (by omega)
  have hdet := det (-1) (by simp)
  have hneg := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans sum)
  rw [hneg, show (-1 : ℂ)⁻¹ = -1 by simp, alternating_cast, alternating_cast] at hdet
  have hi : (alternating G.a + (n : ℤ)) * (-alternating G.a + n) =
      alternating G.c * alternating G.c := by exact_mod_cast hdet
  have eq : alternating G.c ^ 2 = (n : ℤ) ^ 2 - alternating G.a ^ 2 := by
    linear_combination -hi
  have hm : alternating G.a % 4 = 2 := by
    rw [alternating_mod G.a hg.revA, ha]
    omega
  have ha2 : alternating G.a ^ 2 % 8 = 4 := by
    rw [square_mod, hm]
    norm_num
  apply not_square_five (alternating G.c)
  omega

/-- At least one same-sublattice edge spans seven cells at energy `-3`. -/
theorem radius_lower (G : Cell) (hg : Valid G) (hf : G.FlatAt (-3)) :
    ∃ k ∈ G.a ∪ G.b, 7 ≤ k.natAbs := by
  exact radius_three_mod_four G 3 (by decide) hg (by simpa using hf)

/-- The elementary counting bound already forces range at least
`n*(n-1)` for every n ≥ 2. -/
theorem radius_base (G : Cell) (n : ℕ) (hn : 2 ≤ n)
    (hg : Valid G) (hf : G.FlatAt (-(n : ℂ))) :
    ∃ k ∈ G.a ∪ G.b, n ^ 2 - n ≤ k.natAbs := by
  have hpos : n < n ^ 2 := by nlinarith
  by_contra no
  let r := n ^ 2 - n - 1
  have sub : G.a ∪ G.b ⊆ shell r := by
    intro k hk
    have hne : k ≠ 0 := by
      rintro rfl
      exact (mem_union.mp hk).elim hg.zeroA hg.zeroB
    have hsmall : ¬ n ^ 2 - n ≤ k.natAbs := fun h => no ⟨k, hk, h⟩
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have le := card_le_card sub
  have lb := union_lower G n hg hf
  have card := shell_card r
  omega

/-- The explicit three-mark example respects the same upper bound for
all edge types, including edges between different sublattices. -/
theorem radius_attained :
    ∀ k ∈ exampleThree.cell.a ∪ exampleThree.cell.b ∪ exampleThree.cell.c,
      k.natAbs ≤ 7 := by
  intro k hk
  have hp (i : Fin 3) : 0 ≤ sampleP i ∧ sampleP i ≤ 7 := by
    unfold sampleP
    split <;> omega
  have hq (i : Fin 3) : 0 ≤ sampleQ i ∧ sampleQ i ≤ 7 := by
    unfold sampleQ
    split <;> omega
  simp only [Marks.cell, exampleThree, mem_union, mem_inside, mem_between] at hk
  rcases hk with ((⟨i,j,_,rfl⟩ | ⟨i,j,_,rfl⟩) | ⟨i,j,rfl⟩)
  · have := hp i
    have := hp j
    omega
  · have := hq i
    have := hq j
    omega
  · have := hp i
    have := hq j
    omega

end FlatBand
