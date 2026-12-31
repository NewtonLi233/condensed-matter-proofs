import LEL.Kernel

/-!
# Point symmetries on local supports

The finite point group acts by permuting the sites, with no action on spins.
Both the Boolean change of basis and the kernel condition respect this action.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

variable {S : Patch} {G : Finset Sym}

def Stable.transform (hs : Stable S G) (g : ↥G) (A : Pattern S) : Pattern S :=
  ⟨A.val.image g.val, mem_powerset.mpr (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hs _ g.property p).mpr (inside A hp))⟩

theorem Stable.transform_inj (hs : Stable S G) (g : ↥G) :
    Function.Injective (hs.transform g) := by
  intro A B e
  exact Subtype.ext (image_injective g.val.injective (congrArg Subtype.val e))

def Stable.perm (hs : Stable S G) (g : ↥G) : Equiv.Perm (Pattern S) :=
  Equiv.ofBijective (hs.transform g)
    ⟨hs.transform_inj g, Finite.surjective_of_injective (hs.transform_inj g)⟩

theorem Stable.perm_val (hs : Stable S G) (g : ↥G) (A : Pattern S) :
    (hs.perm g A).val = A.val.image g.val := rfl

def PointGroup.left (H : PointGroup S G) (g : ↥G) : Equiv.Perm ↥G := by
  let l : ↥G → ↥G := fun k => ⟨g.val.trans k.val, H.mul _ g.property _ k.property⟩
  have hi : Function.Injective l := by
    intro a b e
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := g.val.surjective x
    exact AddEquiv.congr_fun (congrArg Subtype.val e) y
  exact Equiv.ofBijective l ⟨hi, Finite.surjective_of_injective hi⟩

theorem PointGroup.comp (H : PointGroup S G) (g k : ↥G) (A : Pattern S) :
    H.stable.perm k (H.stable.perm g A) = H.stable.perm (H.left g k) A := by
  apply Subtype.ext
  simp only [Stable.perm_val, image_image]
  rfl

theorem Translates.image {A B : Patch} (h : Translates A B) (g : Sym) :
    Translates (A.image g) (B.image g) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨g v, by simp only [shift, image_image, Function.comp_def, map_add]⟩

theorem translates_image_iff (A B : Patch) (g : Sym) :
    Translates (A.image g) (B.image g) ↔ Translates A B := by
  refine ⟨fun h => ?_, fun h => h.image g⟩
  simpa only [image_image, Function.comp_def, AddEquiv.symm_apply_apply, image_id']
    using h.image g.symm

theorem invariant_iff_perm (hs : Stable S G) (c : Land S) :
    Invariant G c ↔ ∀ g : ↥G, ∀ A, c A = c (hs.perm g A) := by
  constructor
  · intro h g A
    exact h _ g.property A _ rfl
  · intro h g hg A B e
    have he : hs.perm ⟨g,hg⟩ A = B := Subtype.ext e
    exact (h ⟨g,hg⟩ A).trans (congrArg c he)

def pull (hs : Stable S G) (g : ↥G) : Land S →ₗ[ℝ] Land S where
  toFun c A := c (hs.perm g A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem expand_pull (hs : Stable S G) (g : ↥G) (c : Land S) :
    expand S (pull hs g c) = pull hs g (expand S c) := by
  funext X
  change expand S (pull hs g c) X = expand S c (hs.perm g X)
  rw [expand_apply, expand_apply]
  apply Fintype.sum_equiv (hs.perm g)
  intro A
  simp only [Stable.perm_val, image_subset_image_iff g.val.injective]
  rfl

theorem invariant_expand_iff (hs : Stable S G) (c : Land S) :
    Invariant G (expand S c) ↔ Invariant G c := by
  rw [invariant_iff_perm hs, invariant_iff_perm hs]
  constructor
  · intro h g
    have hc : expand S c = expand S (pull hs g c) := (funext (h g)).trans
      (expand_pull hs g c).symm
    exact congrFun (expand_injective S hc)
  · intro h g
    have hc : c = pull hs g c := funext (h g)
    exact congrFun ((congrArg (expand S) hc).trans (expand_pull hs g c))

theorem balanced_pull (hs : Stable S G) (g : ↥G) {c : Land S} (h : balanced c) :
    balanced (pull hs g c) := by
  intro A
  refine Eq.trans ?_ (h (hs.perm g A))
  apply Fintype.sum_equiv (hs.perm g)
  intro B
  simp only [Stable.perm_val, translates_image_iff]
  rfl

def symSum (hs : Stable S G) : Land S →ₗ[ℝ] Land S :=
  ∑ g : ↥G, pull hs g

theorem symSum_apply (hs : Stable S G) (c : Land S) (A : Pattern S) :
    symSum hs c A = ∑ g : ↥G, c (hs.perm g A) := by
  simp only [symSum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem invariant_symSum (H : PointGroup S G) (c : Land S) :
    Invariant G (symSum H.stable c) := by
  rw [invariant_iff_perm H.stable]
  intro g A
  rw [symSum_apply, symSum_apply]
  symm
  exact Fintype.sum_equiv (H.left g) _ _ (fun k => congrArg c (H.comp g k A))

theorem balanced_symSum (hs : Stable S G) {c : Land S} (h : balanced c) :
    balanced (symSum hs c) := by
  intro A
  simp only [symSum_apply, ite_sum_zero]
  rw [sum_comm]
  exact sum_eq_zero fun g _ => balanced_pull hs g h A

theorem mem_delta_expand (hs : Stable S G) (c : Land S) :
    expand S c ∈ delta S G ↔ Invariant G c ∧ balanced c :=
  and_congr (invariant_expand_iff hs c) (null_iff_balanced c)

theorem symSum_eq (hs : Stable S G) {c : Land S} (h : Invariant G c) :
    symSum hs c = (G.card : ℝ) • c := by
  funext A
  rw [symSum_apply]
  have he := (invariant_iff_perm hs c).mp h
  simp only [← he, sum_const, card_univ, Fintype.card_coe, Pi.smul_apply, nsmul_eq_mul,
    smul_eq_mul]

end LEL
