import LEL.Kernel

/-!
# Upper bound by the largest overlap

A support with no other placement has coefficient zero in every displacement.
This gives an upper bound even if no symmetry is imposed.
-/

noncomputable section
namespace LEL
open Finset Module
open scoped Classical

def overlap (S : Patch) (v : Site) : Patch := S.filter (fun x => x + v ∈ S)

def directions (S : Patch) : Patch :=
  ((S ×ˢ S).image (fun p => p.1 - p.2)).erase 0

def mobile (S : Patch) : Finset Patch :=
  (directions S).biUnion (fun v => (overlap S v).powerset)

theorem mem_mobile {S : Patch} {A B : Pattern S}
    (ht : Translates A.val B.val) (hne : A ≠ B) : A.val ∈ mobile S := by
  obtain ⟨v,hv⟩ := ht
  have h0 : v ≠ 0 := by
    intro e
    apply hne
    apply Subtype.ext
    simpa only [e,shift_zero] using hv
  have ha : A.val.Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    apply hne
    apply Subtype.ext
    simpa only [e,shift,image_empty] using hv
  have hd (p : Site) (hp : p ∈ A.val) : p + v ∈ S := by
    apply inside B
    rw [← hv]
    exact mem_image_of_mem _ hp
  obtain ⟨p,hp⟩ := ha
  have hdir : v ∈ directions S := by
    refine mem_erase.mpr ⟨h0, mem_image.mpr ⟨(p+v,p),mem_product.mpr ⟨hd p hp,inside A hp⟩,?_⟩⟩
    exact add_sub_cancel_left p v
  exact mem_biUnion.mpr ⟨v,hdir,mem_powerset.mpr fun q hq =>
    mem_filter.mpr ⟨inside A hq,hd q hq⟩⟩

theorem zero_outside_mobile {S : Patch} {c : Land S} (h : balanced c)
    (A : Pattern S) (ha : A.val ∉ mobile S) : c A = 0 := by
  have hb := h A
  rw [sum_eq_single A] at hb
  · simpa only [if_pos (Translates.refl _)] using hb
  · intro B _ hne
    exact if_neg fun ht => ha (mem_mobile ht.symm (Ne.symm hne))
  · simp

theorem mobile_card_bound (S : Patch) (M : ℕ)
    (hm : ∀ v : Site, v ≠ 0 → (overlap S v).card ≤ M) :
    (mobile S).card ≤ S.card ^ 2 * 2 ^ M := by
  have hd : (directions S).card ≤ S.card ^ 2 := by
    unfold directions
    refine (card_le_card (erase_subset _ _)).trans (card_image_le.trans ?_)
    rw [card_product, sq]
  calc
    _ ≤ ∑ v ∈ directions S, (overlap S v).powerset.card := card_biUnion_le
    _ ≤ ∑ _v ∈ directions S, 2 ^ M := by
      apply sum_le_sum
      intro v hv
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hm v (mem_erase.mp hv).1)
    _ = (directions S).card * 2 ^ M := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hd

def mobileIndex (S : Patch) : Finset (Pattern S) :=
  univ.filter (fun A => A.val ∈ mobile S)

def restrictMobile (S : Patch) (G : Finset Sym) :
    delta S G →ₗ[ℝ] (↥(mobileIndex S) → ℝ) where
  toFun f A := (expansion S).symm f.val A.val
  map_add' f k := by ext; simp
  map_smul' t f := by ext; simp

theorem coeff_balanced {S : Patch} {G : Finset Sym} (f : delta S G) :
    balanced ((expansion S).symm f.val) := by
  rw [← null_iff_balanced, expand_coeff]
  exact f.property.2

theorem restrictMobile_injective (S : Patch) (G : Finset Sym) :
    Function.Injective (restrictMobile S G) := by
  intro f k e
  apply Subtype.ext
  apply (expansion S).symm.injective
  funext A
  by_cases ha : A.val ∈ mobile S
  · exact congrFun e ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  · rw [zero_outside_mobile (coeff_balanced f) A ha,
        zero_outside_mobile (coeff_balanced k) A ha]

theorem dimD_le_overlap (S : Patch) (G : Finset Sym) (M : ℕ)
    (hm : ∀ v : Site, v ≠ 0 → (overlap S v).card ≤ M) :
    dimD S G ≤ S.card ^ 2 * 2 ^ M := by
  have h := LinearMap.finrank_le_finrank_of_injective (restrictMobile_injective S G)
  rw [finrank_pi, Fintype.card_coe] at h
  refine h.trans (le_trans ?_ (mobile_card_bound S M hm))
  exact card_le_card_of_injOn Subtype.val (fun _ ha => (mem_filter.mp ha).2)
    Subtype.val_injective.injOn

end LEL
