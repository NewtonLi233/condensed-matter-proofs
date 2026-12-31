import LEL.Model

/-!
# Counting invariant binary patterns

A fixed subset is a union of cycles. We prove this directly by splitting
off one cycle at a time. The carrier is a finite patch of the infinite
lattice, so all permutation hypotheses are local to that patch.
-/

namespace LEL
open Finset

/-- Number of invariant subsets, including the empty subset. -/
def fixedCount (P : Patch) (f : Site → Site) : ℕ :=
  (P.powerset.filter (fun A => A.image f = A)).card

@[simp] theorem fixedCount_empty (f : Site → Site) : fixedCount ∅ f = 1 := by
  simp [fixedCount, filter_singleton]

@[simp] theorem fixedCount_id (P : Patch) : fixedCount P id = 2 ^ P.card := by
  simp [fixedCount]

/-- Fixed subsets on two disjoint invariant patches can be chosen independently. -/
theorem fixedCount_disjoint (P Q : Patch) (f : Site → Site)
    (hdis : Disjoint P Q) (hi : Set.InjOn f ↑(P ∪ Q : Patch))
    (hp : P.image f = P) (hq : Q.image f = Q) :
    fixedCount (P ∪ Q) f = fixedCount P f * fixedCount Q f := by
  unfold fixedCount
  rw [← card_product]
  refine card_nbij' (fun A => (A ∩ P, A ∩ Q)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    have hiP : Set.InjOn f (↑A ∪ ↑P : Set Site) :=
      hi.mono (Set.union_subset hA.1 (show (P : Set Site) ⊆ ↑(P ∪ Q : Patch) from subset_union_left))
    have hiQ : Set.InjOn f (↑A ∪ ↑Q : Set Site) :=
      hi.mono (Set.union_subset hA.1 (show (Q : Set Site) ⊆ ↑(P ∪ Q : Patch) from subset_union_right))
    simp only [mem_product, mem_filter, mem_powerset, image_inter_of_injOn A P hiP,
      image_inter_of_injOn A Q hiQ, hA.2, hp, hq]
    exact ⟨⟨inter_subset_right, trivial⟩, ⟨inter_subset_right, trivial⟩⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h
    simp only [mem_filter, mem_powerset, image_union, h.1.2, h.2.2]
    exact ⟨union_subset_union h.1.1 h.2.1, trivial⟩
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    exact (inter_union_distrib_left A P Q).symm.trans (inter_eq_left.mpr hA.1)
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h
    have hAQ : A ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (hdis.mono_left h.1.1)
    have hBP : B ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left h.2.1)
    simp only [union_inter_distrib_right, inter_eq_left.mpr h.1.1, inter_eq_left.mpr h.2.1,
      hAQ, hBP, union_empty, empty_union]

private theorem fixedCount_cycle (B : Patch) (f : Site → Site)
    (hb : B.Nonempty) (he : B.image f = B)
    (hcycle : ∀ A : Patch, A ⊆ B → A.Nonempty → (∀ x ∈ A, f x ∈ A) → B ⊆ A) :
    fixedCount B f = 2 := by
  have hs : (B.powerset.filter (fun A => A.image f = A)) = {∅, B} := by
    ext A
    simp only [mem_filter, mem_powerset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsub, h⟩
      rcases A.eq_empty_or_nonempty with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Subset.antisymm hsub (hcycle A hsub ha (image_subset_iff.mp h.le)))
    · rintro (rfl | rfl)
      · exact ⟨empty_subset _, image_empty _⟩
      · exact ⟨Subset.refl _, he⟩
  rw [fixedCount, hs]
  simp [Ne.symm hb.ne_empty]

/-- Removing one nonempty cycle reduces the exponent by exactly one. -/
private theorem fixedCount_step (P B : Patch) (f : Site → Site)
    (hclosed : ∀ x ∈ P, f x ∈ P) (hi : Set.InjOn f ↑P)
    (hb : B.Nonempty) (hsub : B ⊆ P) (he : B.image f = B)
    (hcycle : ∀ A : Patch, A ⊆ B → A.Nonempty → (∀ x ∈ A, f x ∈ A) → B ⊆ A) :
    (∀ x ∈ P \ B, f x ∈ P \ B) ∧ fixedCount P f = fixedCount (P \ B) f * 2 := by
  have hP : P.image f = P := eq_of_subset_of_card_le (image_subset_iff.mpr hclosed)
    (card_image_of_injOn hi).symm.le
  have hR : (P \ B).image f = P \ B := by rw [image_sdiff_of_injOn hi hsub, hP, he]
  have h' := fixedCount_disjoint (P \ B) B f sdiff_disjoint
    (by rw [sdiff_union_of_subset hsub]; exact hi) hR he
  rw [sdiff_union_of_subset hsub, fixedCount_cycle B f hb he hcycle] at h'
  exact ⟨image_subset_iff.mp hR.le, h'⟩

/-- For an involution, singleton cycles contribute one independent bit
    each and every remaining pair contributes one more bit. -/
theorem fixedCount_involution (P : Patch) (f : Site → Site)
    (hclosed : ∀ x ∈ P, f x ∈ P) (hsq : ∀ x ∈ P, f (f x) = x) :
    fixedCount P f = 2 ^ ((P.card + (P.filter (fun x => f x = x)).card) / 2) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst P
      simp
    have hi : Set.InjOn f ↑P := by
      intro a ha b hb e
      exact (hsq a ha).symm.trans ((congrArg f e).trans (hsq b hb))
    let B : Patch := {x, f x}
    have hb : B.Nonempty := ⟨x, mem_insert_self _ _⟩
    have hsub : B ⊆ P := insert_subset hx (singleton_subset_iff.mpr (hclosed x hx))
    have hf := hsq x hx
    have he : B.image f = B := by
      simp only [B, image_insert, image_singleton, hf]
      exact pair_comm _ _
    have hcycle : ∀ A : Patch, A ⊆ B → A.Nonempty → (∀ y ∈ A, f y ∈ A) → B ⊆ A := by
      rintro A ha ⟨y, hy⟩ hc
      have hxa : x ∈ A := by
        have h := ha hy
        simp only [B, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact hy
        · exact hf ▸ hc _ hy
      exact insert_subset hxa (singleton_subset_iff.mpr (hc _ hxa))
    obtain ⟨hR, hcount⟩ := fixedCount_step P B f hclosed hi hb hsub he hcycle
    have hfixed : B.card + (B.filter (fun y => f y = y)).card = 2 := by
      by_cases h : f x = x
      · simp [B, h, filter_singleton]
      · simp [B, hf, h, Ne.symm h, filter_insert, filter_singleton]
    have hsplit : ((P \ B).filter (fun y => f y = y)).card +
        (B.filter (fun y => f y = y)).card = (P.filter (fun y => f y = y)).card := by
      rw [← card_union_of_disjoint (sdiff_disjoint.mono (filter_subset _ _) (filter_subset _ _)),
        ← filter_union, sdiff_union_of_subset hsub]
    have hsize := card_sdiff_add_card_eq_card hsub
    have hexp : (P.card + (P.filter (fun y => f y = y)).card) / 2 =
        ((P \ B).card + ((P \ B).filter (fun y => f y = y)).card) / 2 + 1 := by omega
    rw [hcount, ih _ (sdiff_ssubset hsub hb) hR (fun y hy => hsq y (sdiff_subset hy)),
      hexp, pow_succ]

private theorem iterates_in (A : Patch) (f : Site → Site) (hc : ∀ x ∈ A, f x ∈ A)
    (x : Site) (hx : x ∈ A) (n : ℕ) : f^[n] x ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hc _ ih

/-- If every orbit has minimal period p, the invariant subsets have one
    independent choice for each block of p sites. -/
theorem fixedCount_uniform (P : Patch) (f : Site → Site) (p : ℕ) (hp : 0 < p)
    (hclosed : ∀ x ∈ P, f x ∈ P) (hperiod : ∀ x ∈ P, f^[p] x = x)
    (hfree : ∀ x ∈ P, ∀ n : ℕ, 0 < n → n < p → f^[n] x ≠ x) :
    fixedCount P f = 2 ^ (P.card / p) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst P
      simp
    have hi : Set.InjOn f ↑P := by
      intro a ha b hb e
      have h := congrArg (f^[p-1]) e
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hperiod a ha, hperiod b hb] at h
      exact h
    let B : Patch := (range p).image (fun i => f^[i] x)
    have hxB : x ∈ B := mem_image.mpr ⟨0, mem_range.mpr hp, rfl⟩
    have hsub : B ⊆ P := image_subset_iff.mpr fun i _ => iterates_in P f hclosed x hx i
    have hcard : B.card = p := by
      unfold B
      rw [card_image_of_injOn, card_range]
      intro i hi' j hj' e
      have hne (a b : ℕ) (hab : a < b) (hbp : b < p) (he : f^[a] x = f^[b] x) : False := by
        apply hfree x hx (b-a) (by omega) (by omega)
        have he' := congrArg (f^[p-a]) he
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega : a ≤ p),
          show p-a+b = b-a+p by omega, Function.iterate_add_apply, hperiod x hx] at he'
        exact he'.symm
      exact le_antisymm (le_of_not_gt fun h => hne _ _ h (mem_range.mp hi') e.symm)
        (le_of_not_gt fun h => hne _ _ h (mem_range.mp hj') e)
    have he : B.image f = B := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
        (card_image_of_injOn (hi.mono (show (B : Set Site) ⊆ ↑P from hsub))).symm.le
      intro y hy
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hy
      have hip := mem_range.mp hi'
      rw [← Function.iterate_succ_apply' f i x]
      by_cases hs : i + 1 < p
      · exact mem_image.mpr ⟨i+1, mem_range.mpr hs, rfl⟩
      · rw [show i.succ = p by omega, hperiod x hx]
        exact hxB
    have hcycle : ∀ A : Patch, A ⊆ B → A.Nonempty → (∀ y ∈ A, f y ∈ A) → B ⊆ A := by
      rintro A ha ⟨y, hy⟩ hc
      obtain ⟨i, hi', rfl⟩ := mem_image.mp (ha hy)
      have hxa := iterates_in A f hc _ hy (p-i)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi').le,
        hperiod x hx] at hxa
      exact image_subset_iff.mpr fun j _ => iterates_in A f hc x hxa j
    obtain ⟨hR, hcount⟩ :=
      fixedCount_step P B f hclosed hi ⟨x, hxB⟩ hsub he hcycle
    have hsize := card_sdiff_add_card_eq_card hsub
    rw [hcount, ih _ (sdiff_ssubset hsub ⟨x, hxB⟩) hR
      (fun y hy => hperiod y (sdiff_subset hy)) (fun y hy => hfree y (sdiff_subset hy)),
      ← hsize, hcard, Nat.add_div_right _ hp, pow_succ]

/-- A fixed-point-free permutation with cube equal to the identity has
    one independent bit per three sites. -/
theorem fixedCount_third (P : Patch) (f : Site → Site)
    (hclosed : ∀ x ∈ P, f x ∈ P) (hcube : ∀ x ∈ P, f (f (f x)) = x)
    (hfree : ∀ x ∈ P, f x ≠ x) :
    fixedCount P f = 2 ^ (P.card / 3) := by
  apply fixedCount_uniform P f 3 (by decide) hclosed (fun x hx => hcube x hx)
  intro x hx n hn hlt
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · exact hfree x hx
  · intro e
    have h2 : f (f x) = x := e
    exact hfree x hx ((congrArg f h2).symm.trans (hcube x hx))

end LEL
