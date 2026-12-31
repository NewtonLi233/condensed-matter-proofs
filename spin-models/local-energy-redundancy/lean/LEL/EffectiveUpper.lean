import LEL.Lower

/-!
# The overlap relevant after point symmetry is imposed

A translation counts only when some support in the overlap moves to a
different point-group orbit. This qualification handles arbitrary thin or
disconnected patches, even when the largest overlap is a symmetry copy.
-/
noncomputable section
namespace LEL
open Finset Module
open scoped Classical

variable {S : Patch} {G : Finset Sym}

/-- A displacement vector that can distinguish two placements of a support. -/
def distinguishes (S : Patch) (G : Finset Sym) (v : Site) : Prop :=
  ∃ A : Patch, A ⊆ overlap S v ∧ ∀ g ∈ G, A.image g ≠ shift A v

def goodDirs (S : Patch) (G : Finset Sym) : Patch :=
  (directions S).filter (distinguishes S G)

def maxOverlap (S : Patch) (G : Finset Sym) : ℕ :=
  (goodDirs S G).sup (fun v => (overlap S v).card)

def eligible (S : Patch) (G : Finset Sym) : Finset Patch :=
  (goodDirs S G).biUnion (fun v => (overlap S v).powerset)

theorem diff_eligible (H : PointGroup S G) {A B : Pattern S}
    (ht : Translates A.val B.val) (hne : ∀ g ∈ G, A.val.image g ≠ B.val) :
    A.val ∈ eligible S G := by
  obtain ⟨v,he⟩ := ht
  have hv : v ≠ 0 := by
    intro hh
    apply hne _ H.one
    simpa [hh] using he
  have hn : A.val.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    apply hne _ H.one
    simpa only [h,shift,image_empty] using he
  have hstep (p : Site) (hp : p ∈ A.val) : p+v ∈ S := by
    apply inside B
    rw [← he]
    exact mem_image_of_mem _ hp
  have hs : A.val ⊆ overlap S v :=
    fun p hp => mem_filter.mpr ⟨inside A hp,hstep p hp⟩
  obtain ⟨p,hp⟩ := hn
  have hd : v ∈ directions S :=
    mem_erase.mpr ⟨hv,mem_image.mpr ⟨(p+v,p),mem_product.mpr ⟨hstep p hp,inside A hp⟩,
      add_sub_cancel_left p v⟩⟩
  have hd' : v ∈ goodDirs S G := mem_filter.mpr
    ⟨hd,A.val,hs,by rw [he]; exact hne⟩
  exact mem_biUnion.mpr ⟨_,hd',mem_powerset.mpr hs⟩

theorem zero_ineligible (H : PointGroup S G) {c : Land S} (hi : Invariant G c)
    (hb : balanced c) (A : Pattern S) (ha : A.val ∉ eligible S G) : c A = 0 := by
  have hc (B : Pattern S) (h : Translates B.val A.val) : c B = c A := by
    by_contra he
    exact ha (diff_eligible H h.symm fun g hg e => he (hi _ hg _ _ e).symm)
  have hz := hb A
  rw [← sum_filter] at hz
  have eq : (∑ B ∈ tkey A, c B) = ∑ _B ∈ tkey A, c A :=
    sum_congr rfl (fun B h => hc B (mem_filter.mp h).2)
  change (∑ B ∈ tkey A, c B) = 0 at hz
  rw [eq,sum_const,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr (card_pos.mpr (key_nonempty' A)).ne')
where
  key_nonempty' (B : Pattern S) : (tkey B).Nonempty :=
    ⟨B,mem_filter.mpr ⟨mem_univ _,Translates.refl _⟩⟩

theorem eligible_bound (S : Patch) (G : Finset Sym) :
    (eligible S G).card ≤ S.card^2 * 2^(maxOverlap S G) := by
  have h : (goodDirs S G).card ≤ S.card^2 := by
    unfold goodDirs directions
    refine (card_le_card (filter_subset _ _)).trans
      ((card_le_card (erase_subset _ _)).trans (card_image_le.trans ?_))
    rw [card_product,sq]
  calc
    _ ≤ ∑ v ∈ goodDirs S G, (overlap S v).powerset.card := card_biUnion_le
    _ ≤ ∑ _ ∈ goodDirs S G, 2^(maxOverlap S G) := by
      apply sum_le_sum
      intro v hv
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide)
        (le_sup (f := fun v => (overlap S v).card) hv)
    _ = (goodDirs S G).card * 2^(maxOverlap S G) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem upper_effective (H : PointGroup S G) :
    dimD S G ≤ S.card^2 * 2^(maxOverlap S G) := by
  let T := univ.filter (fun A : Pattern S => A.val ∈ eligible S G)
  let L : delta S G →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun f A => readCoeff S G A.val f
      map_add' := by intro a b; funext A; exact map_add _ _ _
      map_smul' := by intro t a; funext A; exact map_smul _ _ _ }
  have hinv (f : delta S G) : Invariant G ((expansion S).symm f.val) :=
    (invariant_expand_iff H.stable _).mp (by rw [expand_coeff]; exact f.property.1)
  have hinj : Function.Injective L := by
    intro f k e
    apply Subtype.ext
    apply (expansion S).symm.injective
    funext A
    by_cases ha : A.val ∈ eligible S G
    · exact congrFun e ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    · rw [zero_ineligible H (hinv f) (coeff_balanced f) A ha,
          zero_ineligible H (hinv k) (coeff_balanced k) A ha]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi, Fintype.card_coe] at h
  refine h.trans (le_trans ?_ (eligible_bound S G))
  exact card_le_card_of_injOn Subtype.val (fun _ ha => (mem_filter.mp ha).2)
    Subtype.val_injective.injOn

end LEL
