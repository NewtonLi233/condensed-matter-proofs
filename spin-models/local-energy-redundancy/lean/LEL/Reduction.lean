import LEL.Character
import LEL.Canonical
import LEL.CountFinal
import LEL.GroupSum

/-!
# Trace reduction for hexagonal clusters

The empty monomial contributes one to each fixed set and cancels. The class
count for every nonempty fixed shape is reduced to a unique canonical placement.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

theorem image_undo (A : Patch) (g : Sym) :
    (A.image g).image g.symm = A := by
  simp only [image_image, Function.comp_def, AddEquiv.symm_apply_apply, image_id']

theorem image_redo (A : Patch) (g : Sym) :
    (A.image g.symm).image g = A := image_undo A g.symm

theorem character_inverse (S : Patch) (g : Sym) : character S g.symm = character S g := by
  have loc : localFixed S g.symm = localFixed S g := by
    apply filter_congr
    intro A _
    constructor
    · intro h
      have he := image_redo A g
      rw [h] at he
      exact he
    · intro h
      have he := image_undo A g
      rw [h] at he
      exact he
  have glob : shapeFixed S g.symm = shapeFixed S g := by
    unfold shapeFixed
    congr 1
    apply filter_congr
    intro A _
    constructor
    · intro h
      have he := h.image g
      rw [image_redo] at he
      exact he.symm
    · intro h
      have he := h.image g.symm
      rw [image_undo] at he
      exact he.symm
  rw [character, character, loc, glob]

def rotateShape (w : Sym) (U : Set Patch) : Set Patch :=
  {A | A.image w.symm ∈ U}

theorem rotate_shape (w : Sym) (A : Patch) :
    rotateShape w (shape A) = shape (A.image w) := by
  ext B
  change Translates (B.image w.symm) A ↔ Translates B (A.image w)
  rw [← translates_image_iff (B.image w.symm) A w, image_redo]

theorem rotateShape_injective (w : Sym) : Function.Injective (rotateShape w) := by
  intro A B h
  ext X
  have he : X.image w ∈ rotateShape w A ↔ X.image w ∈ rotateShape w B := by rw [h]
  change (X.image w).image w.symm ∈ A ↔ (X.image w).image w.symm ∈ B at he
  rwa [image_undo] at he

theorem character_conjugate {S : Patch} (w : Sym) (hw : ∀ p, w p ∈ S ↔ p ∈ S) (g : Sym) :
    character S ((w.symm.trans g).trans w) = character S g := by
  let k := (w.symm.trans g).trans w
  have sub (A : Patch) : A.image w ⊆ S ↔ A ⊆ S := by
    constructor
    · intro h p hp
      exact (hw _).mp (h (mem_image_of_mem _ hp))
    · intro h p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact (hw _).mpr (h ha)
  have eq (A : Patch) : (A.image w).image k = (A.image g).image w := by
    simp only [k,image_image,Function.comp_def,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  have surj (A : Patch) : ∃ B : Patch, B.image w = A := ⟨_,image_redo A w⟩
  have loc : localFixed S k = (localFixed S g).image (fun A => A.image w) := by
    ext B
    obtain ⟨A,rfl⟩ := surj B
    rw [mem_image]
    simp only [(image_injective w.injective).eq_iff, exists_eq_right]
    simp only [localFixed,mem_filter,mem_powerset,sub,eq,(image_injective w.injective).eq_iff]
  have glob : shapeFixed S k = (shapeFixed S g).image (rotateShape w) := by
    ext U
    constructor
    · intro hu
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hu
      obtain ⟨A,rfl⟩ := surj B
      simp only [mem_filter,mem_powerset,sub,eq,translates_image_iff] at hB
      exact mem_image.mpr ⟨_,mem_image.mpr
        ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hB.1,hB.2⟩,rfl⟩,rotate_shape w A⟩
    · intro hu
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hu
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hV
      rw [rotate_shape]
      refine mem_image.mpr ⟨A.image w,?_,rfl⟩
      simpa only [mem_filter,mem_powerset,sub,eq,translates_image_iff] using hA
  change character S k = _
  rw [character, character, loc, glob,card_image_of_injective _ (rotateShape_injective w),
    card_image_of_injective _ (image_injective w.injective)]

theorem hex_character_conj (r : ℕ) (g : Sym) :
    character (hex r) ((rot60.symm.trans g).trans rot60) = character (hex r) g := by
  apply character_conjugate
  intro p
  rw [hex_mem,hex_mem]
  exact cSix_preserves _ (rotN_mem_cSix 1) p r

theorem loc_count (r : ℕ) (g : Sym) : (localFixed (hex r) g).card = ev r g + 1 := by
  have hem : (∅ : Patch) ∈ localFixed (hex r) g := by simp [localFixed]
  have he : (localFixed (hex r) g).erase ∅ =
      ((hex r).powerset.erase ∅).filter (fun A => A.image g = A) := by
    ext A
    simp only [localFixed,mem_filter,mem_erase,and_assoc]
  rw [← card_erase_add_one hem,he]
  unfold ev countNE
  congr 2
  ext A
  simp only [mem_filter]

theorem shape_empty_iff (A : Patch) : shape A = shape ∅ ↔ A = ∅ := by
  rw [shape_eq]
  constructor
  · rintro ⟨v,h⟩
    exact image_eq_empty.mp h
  · rintro rfl; exact Translates.refl _

theorem shape_canonical (r : ℕ) (g : Sym) (Q : Patch → Prop)
    (hc : Canonical r g Q) (hq : ∀ A, Q A → Translates (A.image g) A) :
    (shapeFixed (hex r) g).card = countNE (hex r) Q + 1 := by
  have hem : shape ∅ ∈ shapeFixed (hex r) g := by
    refine mem_image.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩,rfl⟩
    rw [image_empty]
    exact Translates.refl _
  rw [← card_erase_add_one hem]
  congr 1
  symm
  unfold countNE
  apply card_bij (fun A _ => shape A)
  · intro A h
    obtain ⟨ha,hQ⟩ := mem_filter.mp h
    obtain ⟨hne,hsub⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨mt (shape_empty_iff A).mp hne,mem_image.mpr
      ⟨_,mem_filter.mpr ⟨hsub,hq _ hQ⟩,rfl⟩⟩
  · intro A ha B hb he
    obtain ⟨ha',hA⟩ := mem_filter.mp ha
    obtain ⟨hb',hB⟩ := mem_filter.mp hb
    obtain ⟨hn,hsub⟩ := mem_erase.mp ha'
    have hs := mem_powerset.mp hsub
    have hu := hc A (nonempty_iff_ne_empty.mpr hn) hs (hq A hA)
    exact hu.unique ⟨Translates.refl _,hs,hA⟩
      ⟨(shape_eq _ _).mp he,mem_powerset.mp (mem_erase.mp hb').2,hB⟩
  · intro U hU
    obtain ⟨hne,hmem⟩ := mem_erase.mp hU
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hmem
    obtain ⟨hsub,ht⟩ := mem_filter.mp hA
    have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (mt (shape_empty_iff A).mpr hne)
    obtain ⟨B,⟨ht',hs,hQ⟩,_⟩ := hc A ha (mem_powerset.mp hsub) ht
    have he := (shape_eq A B).mpr ht'
    refine ⟨B,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_powerset.mpr hs⟩,hQ⟩,he.symm⟩
    intro e
    exact hne (he.trans (congrArg shape e))

theorem char_canonical (r : ℕ) (g : Sym) (Q : Patch → Prop)
    (hc : Canonical r g Q) (hq : ∀ A, Q A → Translates (A.image g) A) :
    character (hex r) g = (ev r g : ℤ) - (countNE (hex r) Q : ℤ) := by
  rw [character,loc_count,shape_canonical r g Q hc hq]
  omega

end LEL
