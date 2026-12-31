import LEL.Projector

/-!
# Dimensions by counting fixed local supports and fixed translation classes

For a symmetry g a translation class is fixed if g takes one (hence every)
representative to some translate. The identity contribution is the unrestricted
dimension. All other contributions may have either sign.
-/

noncomputable section
namespace LEL
open Finset
open scoped Classical

variable {S : Patch} {G : Finset Sym}

def shape (A : Patch) : Set Patch := { B | Translates B A }

theorem shape_eq (A B : Patch) : shape A = shape B ↔ Translates A B := by
  constructor
  · intro e
    have h : A ∈ shape A := Translates.refl _
    rw [e] at h
    exact h
  · intro h
    ext C
    exact ⟨fun (t : Translates C A) => t.trans h,
           fun (t : Translates C B) => t.trans h.symm⟩

def localFixed (S : Patch) (g : Sym) : Finset Patch :=
  S.powerset.filter (fun A => A.image g = A)

def shapeFixed (S : Patch) (g : Sym) : Finset (Set Patch) :=
  (S.powerset.filter (fun A => Translates (A.image g) A)).image shape

def character (S : Patch) (g : Sym) : ℤ :=
  ((localFixed S g).card : ℤ) - ((shapeFixed S g).card : ℤ)

theorem fixed_patterns_card (hs : Stable S G) (g : ↥G) :
    (univ.filter (fun A : Pattern S => hs.perm g A = A)).card = (localFixed S g.val).card := by
  apply card_bij (fun A _ => A.val)
  · intro A h
    exact mem_filter.mpr ⟨A.property,congrArg Subtype.val (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro B hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    exact ⟨⟨B,h1⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext h2⟩,rfl⟩

theorem fixed_anchors_card (hs : Stable S G) (g : ↥G) :
    (univ.filter (fun A : Pattern S => hs.perm g A = anchor A)).card =
      (shapeFixed S g.val).card := by
  apply card_bij (fun A _ => shape A.val)
  · intro A h
    refine mem_image.mpr ⟨A.val,mem_filter.mpr ⟨A.property,?_⟩, rfl⟩
    change Translates (hs.perm g A).val A.val
    rw [(mem_filter.mp h).2]
    exact anchor_trans A
  · intro A ha B hb he
    apply (hs.perm g).injective
    rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    exact anchor_eq ((shape_eq _ _).mp he)
  · intro T ht
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hP,hfix⟩ := mem_filter.mp hp
    let B : Pattern S := ⟨P,hP⟩
    obtain ⟨A,hA⟩ := (hs.perm g).surjective (anchor B)
    have he : Translates A.val B.val := by
      apply (translates_image_iff A.val B.val g.val).mp
      change Translates (hs.perm g A).val (B.val.image g.val)
      rw [hA]
      exact (anchor_trans B).trans hfix.symm
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,hA.trans (anchor_eq he).symm⟩,
      (shape_eq _ _).mpr he⟩

theorem diagonal_trace (f : Module.End ℝ (Land S)) :
    LinearMap.trace ℝ (Land S) f =
      ∑ A : Pattern S, f (fun B => if B = A then 1 else 0) A := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Pattern S)),
    LinearMap.toMatrix_eq_toMatrix']
  change (∑ A : Pattern S, LinearMap.toMatrix' f A A) = _
  simp only [LinearMap.toMatrix'_apply]

theorem pull_trace (hs : Stable S G) (g : ↥G) :
    LinearMap.trace ℝ (Land S) (pull hs g) = ((localFixed S g.val).card : ℝ) := by
  rw [diagonal_trace, ← fixed_patterns_card hs g, ← sum_boole]
  rfl

theorem pulled_trace (hs : Stable S G) (g : ↥G) :
    LinearMap.trace ℝ (Land S) ((pull hs g).comp (removeTotals S)) =
      (character S g.val : ℝ) := by
  rw [diagonal_trace]
  unfold character
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← fixed_patterns_card hs g,
    ← fixed_anchors_card hs g, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  change removeTotals S (fun B => if B = A then 1 else 0) (hs.perm g A) = _
  rw [removeTotals_apply, sum_eq_single A]
  · simp [eq_comm]
  · intro B _ h
    simp [h]
  · simp

theorem kernelSum_decomp (H : PointGroup S G) :
    kernelSum H = ∑ g : ↥G, (pull H.stable g).comp (removeTotals S) := by
  ext c A
  simp only [kernelSum,symSum,LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply]

/-- A point-group trace formula for the actual space of vanishing Hamiltonians. -/
theorem dimension_sum (H : PointGroup S G) :
    (G.card : ℤ) * (dimD S G : ℤ) = ∑ g ∈ G, character S g := by
  have ht := (kernelSum_trace H).symm
  rw [kernelSum_decomp,map_sum] at ht
  simp only [pulled_trace] at ht
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast, Int.cast_sum,ht]
  exact sum_coe_sort G (fun g => (character S g : ℝ))

end LEL
