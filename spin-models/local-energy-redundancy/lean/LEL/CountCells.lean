import LEL.CountBasic
import LEL.CellCounts

/-!
# Identifying support predicates with fixed subsets of overlaps

Moving a support by a unit step and keeping it inside a regular hexagon
cuts out the edge patch. A third turn or a mirror can force a second step
to fit as well, cutting out the triangle patch.
-/

noncomputable section
namespace LEL.Count
open Finset

theorem rot_mem (n : ℕ) : rotN n ∈ dSix :=
  cSix_subset_dSix (rotN_mem_cSix n)

theorem swap_mem : axisSwap ∈ dSix :=
  mem_dSix.mpr (Or.inr ⟨_, cSix_id, rfl⟩)

theorem edge_iff (r : ℕ) (A : Patch) :
    (A ⊆ hex r ∧ fits r A stepE) ↔ A ⊆ edgePatch r := by
  rw [fits_iff]
  exact ⟨fun h x hx => (edgePatch_mem r x).mpr ⟨h.1 hx, h.2 x hx⟩,
    fun h => ⟨fun x hx => ((edgePatch_mem r x).mp (h hx)).1,
      fun x hx => ((edgePatch_mem r x).mp (h hx)).2⟩⟩

theorem triangle_iff (r : ℕ) (A : Patch) :
    (A ⊆ hex r ∧ fits r A stepE ∧ fits r A stepF) ↔ A ⊆ trianglePatch r := by
  rw [fits_iff, fits_iff]
  exact ⟨fun h x hx => (trianglePatch_mem r x).mpr ⟨h.1 hx, h.2.1 x hx, h.2.2 x hx⟩,
    fun h => ⟨fun x hx => ((trianglePatch_mem r x).mp (h hx)).1,
      fun x hx => ((trianglePatch_mem r x).mp (h hx)).2.1,
      fun x hx => ((trianglePatch_mem r x).mp (h hx)).2.2⟩⟩

theorem cnt_edge (r : ℕ) : cnt r (inDir r stepE) = 2^(3*r*r+r)-1 := by
  rw [cnt_subsets r (inDir r stepE) (edgePatch r) (edge_iff r), edgePatch_card]

theorem cnt_triangle (r : ℕ) :
    cnt r (fun A => inDir r stepE A ∧ inDir r stepF A) = 2^(3*r*r)-1 := by
  rw [cnt_subsets r (fun A => inDir r stepE A ∧ inDir r stepF A)
    (trianglePatch r) (triangle_iff r), trianglePatch_card]

theorem cnt_edge_move (r : ℕ) (g : Sym) (hg : g ∈ dSix) (f : Site → Site)
    (hf : ∀ p, f p = g p - stepE) :
    cnt r (moved g stepE) = (fixedCount (edgePatch r) f : ℤ) - 1 := by
  apply cnt_fixed
  intro A
  rw [← edge_iff, ← moved_affine A g stepE f hf]
  exact ⟨fun h => ⟨⟨h.1, moved_fits hg h.1 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem cnt_half (r : ℕ) :
    cnt r (moved (rotN 3) stepE) = 2^((3*r*r+r)/2)-1 := by
  rw [cnt_edge_move _ _ (rot_mem 3) edgeHalf, fixedCount_edgeHalf,
    Nat.cast_pow, Nat.cast_ofNat]
  intro p
  simp only [rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply, stepE,
    edgeHalf, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

theorem cnt_axis (r : ℕ) :
    cnt r (fun A => held (rot60.trans axisSwap) A ∧ fits r A stepE)
      = 2^((3*r*r+r+2*r)/2)-1 := by
  rw [cnt_fixed _ _ (edgePatch r) edgeAxis, fixedCount_edgeAxis,
    Nat.cast_pow, Nat.cast_ofNat]
  intro A
  rw [← edge_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem cnt_normal (r : ℕ) :
    cnt r (moved axisSwap (stepE-stepF)) = 2^((3*r*r+r+2*((r+1)/2))/2)-1 := by
  let j := (rotN 4).trans axisSwap
  have hj : j ∈ dSix := dSix_mul _ (rot_mem 4) _ swap_mem
  have hc (p : Site) : j (rot60 p) = rot60 (axisSwap p) := by
    simp only [j, rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply,
      axisSwap_apply, Prod.ext_iff]
    omega
  have hf (p : Site) : edgeNormal p = j p - stepE := by
    simp only [j, rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply,
      axisSwap_apply, edgeNormal, stepE, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    omega
  rw [cnt_moved_symm r rot60 (rot_mem 1) axisSwap j (stepE-stepF) stepE (by decide) hc,
    cnt_edge_move _ _ hj edgeNormal hf, fixedCount_edgeNormal, Nat.cast_pow, Nat.cast_ofNat]

theorem cnt_turn (r : ℕ) :
    cnt r (moved (rotN 2) stepE) = 2^(r*r)-1 := by
  rw [cnt_fixed _ _ (trianglePatch r) triTurn, fixedCount_triTurn,
    Nat.cast_pow, Nat.cast_ofNat]
  intro A
  have hf (p : Site) : triTurn p = rotN 2 p - stepE := by
    simp only [rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply, stepE,
      triTurn, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    omega
  rw [← triangle_iff, ← moved_affine A (rotN 2) stepE triTurn hf]
  refine ⟨fun h => ?_, fun h => ⟨h.1.1, h.2⟩⟩
  have he := moved_fits (rot_mem 2) h.1 h.2
  have ht := (fits_image r A (rotN 2) (rot_mem 2) stepE).mpr he
  rw [show A.image (rotN 2) = shift A stepE from h.2, fits_shift_iff,
    show stepE + rotN 2 stepE = stepF by decide] at ht
  exact ⟨⟨h.1, he, ht⟩, h.2⟩

theorem cnt_mirror (r : ℕ) :
    cnt r (fun A => held axisSwap A ∧ fits r A stepE) = 2^((3*r*r+r)/2)-1 := by
  rw [cnt_fixed _ _ (trianglePatch r) triMirror, fixedCount_triMirror,
    Nat.cast_pow, Nat.cast_ofNat]
  intro A
  rw [← triangle_iff]
  refine ⟨fun h => ?_, fun h => ⟨h.1.1, h.2, h.1.2.1⟩⟩
  have ht := (fits_image r A axisSwap swap_mem stepE).mpr h.2.2
  rw [show A.image axisSwap = A from h.2.1, show axisSwap stepE = stepF by decide] at ht
  exact ⟨⟨h.1, h.2.2, ht⟩, h.2.1⟩

/-- The involution A ↦ -(A+e) exchanges the two offset cases of the mirror. -/
theorem cnt_other_mirror (r : ℕ) :
    cnt r (fun A => moved axisSwap (stepE-stepF) A ∧ fits r A stepE)
      = 2^((3*r*r+r)/2)-1 := by
  let j := fun p : Site => axisSwap p - (stepE-stepF)
  have hc : axisSwap ∘ edgeHalf = edgeHalf ∘ j := by
    funext p
    simp only [Function.comp_apply, j, edgeHalf, axisSwap_apply, stepE, stepF,
      Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]
    omega
  have hi : Function.LeftInverse edgeHalf edgeHalf := edgeHalf_sq
  have hswap (A : Patch) :
      moved axisSwap (stepE-stepF) A ↔ held axisSwap (A.image edgeHalf) := by
    rw [moved_affine A axisSwap _ j (fun _ => rfl), held, image_image, hc, ← image_image]
    exact (image_injective hi.injective).eq_iff.symm
  have he (A : Patch) (ha : A ⊆ hex r) (het : fits r A stepE) :
      A.image edgeHalf ⊆ hex r ∧ fits r (A.image edgeHalf) stepE := by
    have h := (edge_iff r A).mp ⟨ha, het⟩
    exact (edge_iff _ _).mpr (image_subset_iff.mpr
      (fun x hx => (edgeHalf_preserves r x).mpr (h hx)))
  rw [← cnt_mirror]
  apply cnt_bij _ _ _ edgeHalf edgeHalf hi hi
  · intro A hA h
    have h' := he A hA h.2
    exact ⟨h'.1, (hswap A).mp h.1, h'.2⟩
  · intro A hA h
    have h' := he A hA h.2
    refine ⟨h'.1, (hswap _).mpr ?_, h'.2⟩
    rw [image_image, hi.id, image_id]
    exact h.1

end LEL.Count
