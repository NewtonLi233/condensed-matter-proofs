import LEL.PairWitnessGeometry

/-!
# A two-site test for effective overlaps

Singletons are included as the case p = q. The statement also holds
for any collection of allowed symmetries with identity contained in
a finite ambient group.
-/

noncomputable section
namespace LEL
open Finset PairGeometry

variable {S T : Patch} {G K : Finset Sym}

/-- If the two radii differ, a group element matching the unordered pair
    cannot exchange the sites. -/
private theorem pair_first (H : PointGroup T K) {p q v : Site} {g : Sym}
    (hg : g ∈ K) (hne : radiusSq K p ≠ radiusSq K q)
    (hq : radiusSq K (q+v) = radiusSq K q)
    (he : ({p, q} : Patch).image g = shift {p, q} v) : g p = p+v := by
  have hm : g p ∈ shift {p, q} v := by
    rw [← he]
    exact mem_image_of_mem g (mem_insert_self _ _)
  simp only [shift, image_insert, image_singleton, mem_insert, mem_singleton] at hm
  rcases hm with h | h
  · exact h
  · exact False.elim (hne ((radiusSq_preserved H g hg p).symm.trans
      ((congrArg (radiusSq K) h).trans hq)))

/-- From possibly different matches for every pair recover a single match
    for the whole support. -/
theorem common_match_of_pairs (H : PointGroup T K)
    (h1 : AddEquiv.refl Site ∈ G) (hGK : G ⊆ K) (A : Patch) (v : Site)
    (hm : ∀ p ∈ A, ∀ q ∈ A, ∃ g ∈ G, ({p,q} : Patch).image g = shift {p,q} v) :
    ∃ g ∈ G, A.image g = shift A v := by
  by_cases hv : v = 0
  · exact ⟨_, h1, by simp [hv]⟩
  rcases A.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact ⟨_, h1, by simp [he, shift]⟩
  have hsingle (x : Site) (hx : x ∈ A) : ∃ g ∈ G, g x = x+v := by
    obtain ⟨g, hg, e⟩ := hm x hx x hx
    exact ⟨g, hg, by simpa [shift] using e⟩
  have hr (x : Site) (hx : x ∈ A) : radiusSq K (x+v) = radiusSq K x := by
    obtain ⟨g, hg, e⟩ := hsingle x hx
    rw [← e]
    exact radiusSq_preserved H g (hGK hg) x
  by_cases hd : ∃ q ∈ A, radiusSq K q ≠ radiusSq K p
  · obtain ⟨q, hq, hdiff⟩ := hd
    obtain ⟨g, hg, e⟩ := hm p hp q hq
    have gp := pair_first H (hGK hg) (Ne.symm hdiff) (hr q hq) e
    have gq := pair_first H (hGK hg) hdiff (hr p hp) (by rw [pair_comm q p]; exact e)
    have hne : q ≠ p := fun h => hdiff (congrArg _ h)
    refine ⟨g, hg, image_congr ?_⟩
    intro x hx
    exact forced_match H hv hne (hr p hp) (hr q hq) (hr x hx) g gp gq
  push_neg at hd
  by_cases hdiff : ∃ q ∈ A, q ≠ p
  · obtain ⟨q, hq, hne⟩ := hdiff
    have he : A = {p,q} := by
      refine Subset.antisymm ?_ (insert_subset hp (singleton_subset_iff.mpr hq))
      intro x hx
      rw [mem_insert, mem_singleton]
      exact two_at_radius H hv hne (hr p hp) (hr q hq) (hr x hx) (hd q hq) (hd x hx)
    rw [he]
    exact hm p hp q hq
  push_neg at hdiff
  obtain ⟨g, hg, gp⟩ := hsingle p hp
  refine ⟨g, hg, image_congr ?_⟩
  intro x hx
  rw [hdiff x hx]
  exact gp

/-- The ambient finite group supplies an invariant positive form. The
    collection G of allowed matches need not itself be closed under composition. -/
theorem distinguishes_pair_iff_of_subset (H : PointGroup T K)
    (h1 : AddEquiv.refl Site ∈ G) (hGK : G ⊆ K) (S : Patch) (v : Site) :
    distinguishes S G v ↔ ∃ p ∈ overlap S v, ∃ q ∈ overlap S v,
      ∀ g ∈ G, ({p,q} : Patch).image g ≠ shift {p,q} v := by
  constructor
  · rintro ⟨A, hA, hdist⟩
    by_contra! hm
    obtain ⟨g, hg, he⟩ := common_match_of_pairs H h1 hGK A v
      (fun p hp q hq => hm p (hA hp) q (hA hq))
    exact hdist g hg he
  · rintro ⟨p, hp, q, hq, hd⟩
    exact ⟨{p,q}, insert_subset hp (singleton_subset_iff.mpr hq), hd⟩

/-- For every finite two-dimensional lattice point group, a distinguishing
    support exists exactly when a singleton or an unordered pair distinguishes. -/
theorem distinguishes_pair_iff (H : PointGroup S G) (v : Site) :
    distinguishes S G v ↔ ∃ p ∈ overlap S v, ∃ q ∈ overlap S v,
      ∀ g ∈ G, ({p,q} : Patch).image g ≠ shift {p,q} v :=
  distinguishes_pair_iff_of_subset H H.one (Subset.refl _) S v

/-- The triangular-lattice specialization does not require the patch to
    be stable under the matching maps. -/
theorem distinguishes_pair_iff_dSix (S : Patch) (G : Finset Sym)
    (h1 : AddEquiv.refl Site ∈ G) (hG : G ⊆ dSix) (v : Site) :
    distinguishes S G v ↔ ∃ p ∈ overlap S v, ∃ q ∈ overlap S v,
      ∀ g ∈ G, ({p,q} : Patch).image g ≠ shift {p,q} v := by
  have H : PointGroup ∅ dSix := ⟨dSix_id, dSix_mul, by intro g _ x; simp⟩
  exact distinguishes_pair_iff_of_subset H h1 hG S v

end LEL
