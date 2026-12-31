import LEL.Actions
import Mathlib.LinearAlgebra.Trace

/-!
# A projection onto the physical displacement space

Within each translation class choose any one local placement. Subtract
the sum of the class there, then average over the finite point group.
The choice need not be equivariant.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

variable {S : Patch} {G : Finset Sym}

theorem key_nonempty (A : Pattern S) : (tkey A).Nonempty :=
  ⟨A,mem_filter.mpr ⟨mem_univ _,Translates.refl _⟩⟩

def anchor (A : Pattern S) : Pattern S := Classical.choose (key_nonempty A)

theorem anchor_trans (A : Pattern S) : Translates (anchor A).val A.val :=
  (mem_filter.mp (Classical.choose_spec (key_nonempty A))).2

theorem anchor_eq {A B : Pattern S} (h : Translates A.val B.val) :
    anchor A = anchor B := by
  have he := (tkey_eq A B).mpr h
  exact congrArg (fun t : {k : Finset (Pattern S) // k.Nonempty} =>
    Classical.choose t.property) (show (⟨tkey A,key_nonempty A⟩ : {k : Finset (Pattern S) // k.Nonempty})
      = ⟨tkey B,key_nonempty B⟩ from Subtype.ext he)

/-- Send every basis vector to the basis vector at the chosen representative. -/
def collapse (S : Patch) : Land S →ₗ[ℝ] Land S where
  toFun c A := ∑ B : Pattern S, if anchor B = A then c B else 0
  map_add' a b := by
    funext A
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    split <;> simp
  map_smul' t a := by
    funext A
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro B _
    split <;> simp

def removeTotals (S : Patch) : Land S →ₗ[ℝ] Land S := LinearMap.id - collapse S

theorem removeTotals_apply (c : Land S) (A : Pattern S) :
    removeTotals S c A = c A - ∑ B : Pattern S, if anchor B = A then c B else 0 := rfl

theorem removeTotals_balanced (c : Land S) : balanced (removeTotals S c) := by
  intro X
  have distribute (A : Pattern S) (a b : ℝ) :
      (if Translates A.val X.val then a-b else 0) =
      (if Translates A.val X.val then a else 0) - (if Translates A.val X.val then b else 0) := by
    split <;> simp
  simp only [removeTotals_apply,distribute,sum_sub_distrib,ite_sum_zero]
  apply sub_eq_zero.mpr
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_eq_single (anchor A)]
  · have he : Translates (anchor A).val X.val ↔ Translates A.val X.val :=
      ⟨fun h => (anchor_trans A).symm.trans h, fun h => (anchor_trans A).trans h⟩
    simp only [he, if_pos rfl, if_true]
  · intro B _ h
    simp only [if_neg (Ne.symm h),ite_self]
  · simp

theorem removeTotals_id {c : Land S} (h : balanced c) : removeTotals S c = c := by
  funext A
  rw [removeTotals_apply]
  suffices hs : (∑ B : Pattern S, if anchor B = A then c B else 0) = 0 from sub_eq_self.mpr hs
  by_cases hx : anchor A = A
  · refine Eq.trans ?_ (h A)
    apply sum_congr rfl
    intro B _
    have he : anchor B = A ↔ Translates B.val A.val := by
      constructor
      · intro e
        exact e ▸ (anchor_trans B).symm
      · intro t
        exact (anchor_eq t).trans hx
    simp only [he]
  · apply sum_eq_zero
    intro B _
    apply if_neg
    intro hb
    have he : anchor (anchor B) = anchor B := anchor_eq (anchor_trans B)
    rw [hb] at he
    exact hx he

def kernelSum (H : PointGroup S G) : Module.End ℝ (Land S) :=
  (symSum H.stable).comp (removeTotals S)

theorem kernelSum_mem (H : PointGroup S G) (f : Land S) :
    (expansion S).conj (kernelSum H) f ∈ delta S G := by
  rw [LinearEquiv.conj_apply_apply]
  exact (mem_delta_expand H.stable _).mpr ⟨invariant_symSum H _,
    balanced_symSum _ (removeTotals_balanced _)⟩

theorem kernelSum_on_delta (H : PointGroup S G) {f : Land S} (hf : f ∈ delta S G) :
    (expansion S).conj (kernelSum H) f = (G.card : ℝ) • f := by
  have h := (mem_delta_expand H.stable ((expansion S).symm f)).mp (by
    rw [expand_coeff]; exact hf)
  rw [LinearEquiv.conj_apply_apply,kernelSum,LinearMap.comp_apply,
    removeTotals_id h.2,symSum_eq H.stable h.1,map_smul,LinearEquiv.apply_symm_apply]

theorem group_card_ne_zero (H : PointGroup S G) : (G.card : ℝ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,H.one⟩).ne'

theorem kernelSum_trace (H : PointGroup S G) :
    LinearMap.trace ℝ (Land S) (kernelSum H) = (G.card : ℝ) * (dimD S G : ℝ) := by
  let L := (expansion S).conj (kernelSum H)
  have hp : LinearMap.IsProj (delta S G) ((G.card : ℝ)⁻¹ • L) := by
    constructor
    · intro f
      exact (delta S G).smul_mem _ (kernelSum_mem H f)
    · intro f hf
      change (G.card : ℝ)⁻¹ • ((expansion S).conj (kernelSum H) f) = f
      rw [kernelSum_on_delta H hf,inv_smul_smul₀ (group_card_ne_zero H)]
  have ht := hp.trace
  unfold L at ht
  rw [map_smul,LinearMap.trace_conj',smul_eq_mul] at ht
  change _ = (G.card : ℝ) * (Module.finrank ℝ (delta S G) : ℝ)
  rw [← ht, mul_inv_cancel_left₀ (group_card_ne_zero H)]

end LEL
