import LEL.Model
import LEL.Hexagon
import LEL.SymmetryComplete

/-!
# Translation overlaps for general patches

A nearest-neighbour bond contributes twice to the sum of the six
overlap sizes, once in each direction. Connectivity supplies at least
`z - 1` such bonds by growing a patch from the origin.
-/

namespace LEL

open Finset

/-- The six nonzero unit translations of the triangular lattice. -/
def NN (u : Site) : Prop := u ∈ (hex 1).erase 0

theorem NN.ne_zero {u : Site} (hu : NN u) : u ≠ 0 := (mem_erase.mp hu).1

theorem NN.neg {u : Site} (hu : NN u) : NN (-u) := by
  have hx := (mem_erase.mp hu).2
  refine mem_erase.mpr ⟨neg_ne_zero.mpr hu.ne_zero, ?_⟩
  simp only [hex_mem_bounds, Prod.fst_neg, Prod.snd_neg] at hx ⊢
  omega

theorem NN.orbit {u : Site} (hu : NN u) : ∃ n : ℕ, rotN n (1, 0) = u :=
  unitHex_orbit ((hex_mem 1 _).mp (mem_erase.mp hu).2) hu.ne_zero

theorem nn_card : ((hex 1).erase 0).card = 6 := by
  have h : (0 : Site) ∈ hex 1 := by rw [hex_mem]; decide
  rw [card_erase_of_mem h, hex_card]

/-- Cut formulation of nearest-neighbour connectivity with the origin present.
Every proper subpatch that contains the origin has a bond to its complement. -/
def ConnectedPatch (S : Patch) : Prop :=
  0 ∈ S ∧ ∀ T : Patch, T ⊆ S → 0 ∈ T → T ≠ S →
    ∃ x ∈ T, ∃ v : Site, NN v ∧ x + v ∈ S ∧ x + v ∉ T

/-- A connected patch can be built by adding one adjacent site at a time. -/
theorem ConnectedPatch.build {S : Patch} (h : ConnectedPatch S)
    {P : Patch → Prop} (seed : P {0})
    (step : ∀ T : Patch, T ⊆ S → P T → ∀ x ∈ T, ∀ v : Site,
      NN v → x + v ∈ S → x + v ∉ T → P (insert (x + v) T)) : P S := by
  have aux : ∀ n : ℕ, ∀ T : Patch, T ⊆ S → 0 ∈ T → P T →
      S.card - T.card = n → P S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hsub hzero hT hsize
      by_cases e : T = S
      · exact e ▸ hT
      obtain ⟨x, hx, v, hv, hy, hnew⟩ := h.2 T hsub hzero e
      have hsub' := insert_subset hy hsub
      have hl := card_le_card hsub'
      rw [card_insert_of_not_mem hnew] at hl
      refine ih (S.card - (insert (x + v) T).card) ?_ _ hsub'
        (mem_insert_of_mem hzero) (step T hsub hT x hx v hv hy hnew) rfl
      rw [card_insert_of_not_mem hnew]
      omega
  exact aux _ {0} (singleton_subset_iff.mpr h.1) (mem_singleton_self _) seed rfl

/-- Reachability by a finite nearest-neighbour walk inside the patch. -/
inductive Reached (S : Patch) : Site → Prop
  | origin (h : 0 ∈ S) : Reached S 0
  | step {x v : Site} (hx : Reached S x) (hv : NN v) (hy : x + v ∈ S) :
      Reached S (x + v)

theorem Reached.mono {S T : Patch} {x : Site} (h : Reached S x) (hs : S ⊆ T) :
    Reached T x := by
  induction h with
  | origin h0 => exact .origin (hs h0)
  | step _ hv hy ih => exact .step ih hv (hs hy)

/-- The cut condition is equivalent to path connectivity from the center. -/
theorem connectedPatch_iff (S : Patch) :
    ConnectedPatch S ↔ 0 ∈ S ∧ ∀ x ∈ S, Reached S x := by
  constructor
  · intro h
    refine ⟨h.1, h.build (P := fun T => ∀ x ∈ T, Reached S x) ?_ ?_⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      exact .origin h.1
    · intro T _ hT x hx v hv hy _ u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact .step (hT x hx) hv hy
      · exact hT u hu
  · rintro ⟨h0, hwalk⟩
    refine ⟨h0, ?_⟩
    intro T hT hzero hne
    by_contra hn
    apply hne
    refine Subset.antisymm hT ?_
    intro x hx
    suffices ∀ y, Reached S y → y ∈ T from this x (hwalk x hx)
    intro y hy
    induction hy with
    | origin _ => exact hzero
    | @step a v _ hv hb ih =>
      by_contra hb'
      exact hn ⟨a, ih, v, hv, hb, hb'⟩

private theorem hex_predecessor {r : ℕ} {x : Site} (hx : x ∈ hex (r + 1)) (hne : x ≠ 0) :
    ∃ v : Site, NN v ∧ x - v ∈ hex r := by
  have ha : NN (1, 0) := by unfold NN; rw [mem_erase, hex_mem]; decide
  have hb : NN (0, 1) := by unfold NN; rw [mem_erase, hex_mem]; decide
  have hc : NN (1, -1) := by unfold NN; rw [mem_erase, hex_mem]; decide
  change x ≠ (0, 0) at hne
  simp only [Ne, Prod.ext_iff] at hne
  rw [hex_mem_bounds] at hx
  have hcases : (0 < x.1 ∧ 0 ≤ x.2) ∨ (0 < x.2 ∧ 0 ≤ x.1) ∨
      (x.1 < 0 ∧ x.2 ≤ 0) ∨ (x.2 < 0 ∧ x.1 ≤ 0) ∨
      (0 < x.1 ∧ x.2 < 0) ∨ (x.1 < 0 ∧ 0 < x.2) := by omega
  rcases hcases with h | h | h | h | h | h
  · refine ⟨_, ha, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, hb, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, ha.neg, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega
  · refine ⟨_, hb.neg, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega
  · refine ⟨_, hc, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub]
    omega
  · refine ⟨_, hc.neg, ?_⟩
    simp only [hex_mem_bounds, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    omega

/-- The regular hexagons, including the singleton at radius zero, are connected. -/
theorem hex_connected (r : ℕ) : ConnectedPatch (hex r) := by
  have h0 : ∀ n, (0 : Site) ∈ hex n := by
    intro n
    change ((0, 0) : Site) ∈ hex n
    simp only [hex_mem_bounds]
    omega
  rw [connectedPatch_iff]
  refine ⟨h0 _, ?_⟩
  induction r with
  | zero =>
    intro x hx
    have e : x = (0, 0) := by
      rw [hex_mem_bounds] at hx
      simp only [Prod.ext_iff]
      omega
    rw [e]
    exact .origin (h0 _)
  | succ r ih =>
    intro x hx
    by_cases e : x = 0
    · rw [e]
      exact .origin (h0 _)
    obtain ⟨v, hv, hp⟩ := hex_predecessor hx e
    have hsub : hex r ⊆ hex (r + 1) := by
      intro a ha
      rw [hex_mem_bounds] at ha ⊢
      omega
    have hh := ((ih _ hp).mono hsub).step hv (by rw [sub_add_cancel]; exact hx)
    rwa [sub_add_cancel] at hh

private def starts (S : Patch) (v : Site) := S.filter (fun x => x + v ∈ S)

private def directedBonds (S : Patch) : ℕ :=
  ∑ v ∈ (hex 1).erase 0, (starts S v).card

private theorem starts_mono {S T : Patch} (h : S ⊆ T) (v : Site) :
    starts S v ⊆ starts T v := by
  intro x hx
  obtain ⟨a, b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h a, h b⟩

private theorem starts_grow {S T : Patch} (h : S ⊆ T) {x v : Site}
    (hx : x ∈ T) (hy : x + v ∈ T) (hnew : x ∉ S ∨ x + v ∉ S) :
    (starts S v).card + 1 ≤ (starts T v).card := by
  apply card_lt_card
  refine ⟨starts_mono h v, fun he => ?_⟩
  have hh := mem_filter.mp (he (mem_filter.mpr ⟨hx, hy⟩))
  exact hnew.elim (fun hn => hn hh.1) (fun hn => hn hh.2)

private theorem bonds_grow {S : Patch} {x v : Site} (hx : x ∈ S)
    (hv : NN v) (hnew : x + v ∉ S) :
    directedBonds S + 2 ≤ directedBonds (insert (x + v) S) := by
  let T := insert (x + v) S
  have hsub : S ⊆ T := subset_insert _ _
  have hxy : x + v ∈ T := mem_insert_self _ _
  have hforward := starts_grow hsub (hsub hx) hxy (Or.inr hnew)
  have hbackward := starts_grow (v := -v) hsub hxy
    (by rw [add_neg_cancel_right]; exact hsub hx) (Or.inl hnew)
  have hdiff : v ≠ -v := by
    intro he
    apply hv.ne_zero
    change v = (0, 0)
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at he ⊢
    omega
  have hsum : (∑ u ∈ (hex 1).erase 0, ((starts S u).card +
        (if u = v then 1 else 0) + (if u = -v then 1 else 0))) ≤ directedBonds T := by
    apply sum_le_sum
    intro u _
    by_cases a : u = v
    · subst u
      simpa only [if_pos rfl, if_neg hdiff, Nat.add_zero] using hforward
    by_cases b : u = -v
    · subst u
      simpa only [if_neg a, if_pos rfl, Nat.add_zero] using hbackward
    simpa only [if_neg a, if_neg b, Nat.add_zero] using card_le_card (starts_mono hsub u)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (show v ∈ (hex 1).erase 0 from hv),
    if_pos (show -v ∈ (hex 1).erase 0 from hv.neg)] at hsum
  exact hsum

private theorem max_overlap (S : Patch) :
    ∃ v : Site, NN v ∧ directedBonds S ≤ 6 * (starts S v).card := by
  have hn : ((hex 1).erase 0).Nonempty := card_pos.mp (by rw [nn_card]; decide)
  obtain ⟨v, hv, hm⟩ := exists_max_image _ (fun u => (starts S u).card) hn
  refine ⟨v, hv, ?_⟩
  have hle : directedBonds S ≤ ∑ _u ∈ (hex 1).erase 0, (starts S v).card :=
    sum_le_sum hm
  rw [sum_const, nn_card, smul_eq_mul] at hle
  exact hle

/-- At least one of the three unoriented bond directions accounts for
    at least a third of the edges of a spanning tree. -/
theorem ConnectedPatch.overlap {S : Patch} (h : ConnectedPatch S) :
    ∃ v : Site, NN v ∧ S.card - 1 ≤ 3 * (S.filter (fun x => x + v ∈ S)).card := by
  have he : 2 * (S.card - 1) ≤ directedBonds S := by
    refine h.build (P := fun T => 2 * (T.card - 1) ≤ directedBonds T) ?_ ?_
    · simp
    intro T _ hT x hx v hv _ hnew
    have hinc := bonds_grow hx hv hnew
    rw [card_insert_of_not_mem hnew]
    omega
  obtain ⟨v, hv, hmax⟩ := max_overlap S
  refine ⟨v, hv, ?_⟩
  unfold starts at hmax
  omega

/-- Even with disconnected components, one neighbour per noncentral site
    suffices to get a factor of six. -/
theorem neighbour_overlap {S : Patch}
    (h : ∀ x ∈ S, x ≠ 0 → ∃ v : Site, NN v ∧ x + v ∈ S) :
    ∃ v : Site, NN v ∧ S.card - 1 ≤ 6 * (S.filter (fun x => x + v ∈ S)).card := by
  obtain ⟨v, hv, hmax⟩ := max_overlap S
  have hsub : S ⊆ insert 0 (((hex 1).erase 0).biUnion (starts S)) := by
    intro x hx
    by_cases e : x = 0
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨u, hu, hy⟩ := h x hx e
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hx, hy⟩⟩))
  have he := (card_le_card hsub).trans (card_insert_le _ _)
  have hl : (((hex 1).erase 0).biUnion (starts S)).card ≤ directedBonds S := card_biUnion_le
  refine ⟨v, hv, le_trans ?_ hmax⟩
  omega

/-- Rotation symmetry propagates the first edge from the origin to the
    whole first shell. -/
theorem ConnectedPatch.contains_hex_one {S : Patch} {G : Finset Sym}
    (h : ConnectedPatch S) (hz : 2 ≤ S.card) (hs : Stable S G) (hg : cSix ⊆ G) :
    hex 1 ⊆ S := by
  have hn : ({0} : Patch) ≠ S := by
    intro he
    rw [← he, card_singleton] at hz
    omega
  obtain ⟨x, hx, v, hv, hy, _⟩ :=
    h.2 {0} (singleton_subset_iff.mpr h.1) (mem_singleton_self _) hn
  rw [mem_singleton.mp hx, zero_add] at hy
  obtain ⟨n, rfl⟩ := hv.orbit
  have hunit := (hs _ (hg (rotN_mem_cSix n)) (1, 0)).mp hy
  intro u hu
  by_cases e : u = 0
  · exact e ▸ h.1
  obtain ⟨m, rfl⟩ := NN.orbit (mem_erase.mpr ⟨e, hu⟩)
  exact (hs _ (hg (rotN_mem_cSix m)) (1, 0)).mpr hunit

/-- In the rotationally symmetric case the direction can be fixed in advance. -/
theorem ConnectedPatch.unit_overlap {S : Patch} {G : Finset Sym}
    (h : ConnectedPatch S) (hs : Stable S G) (hg : cSix ⊆ G) :
    S.card - 1 ≤ 3 * (S.filter (fun x => x + ((1, 0) : Site) ∈ S)).card := by
  obtain ⟨v, hv, hle⟩ := h.overlap
  obtain ⟨n, rfl⟩ := hv.orbit
  let g := rotN n
  have hmem := hs g (hg (rotN_mem_cSix n))
  refine le_trans hle (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn g.symm _ g.symm.injective.injOn
  intro x hx
  obtain ⟨hx, hy⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨(hmem _).mp ?_, (hmem _).mp ?_⟩
  · rw [AddEquiv.apply_symm_apply]
    exact hx
  · rw [map_add, AddEquiv.apply_symm_apply]
    exact hy

end LEL
