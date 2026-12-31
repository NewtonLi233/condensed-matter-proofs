import LEL.Symmetry

/-!
# Completeness of the triangular lattice point groups

A lattice automorphism is determined by the images of the two axial
basis vectors. Checking the three edges of one unit triangle suffices
to certify a symmetry. There are six choices for the first edge and
two for the second. Their orientation distinguishes the two cosets.
-/

namespace LEL

local notation "AutΛ" => ((ℤ × ℤ) ≃+ (ℤ × ℤ))

/-- Membership in the closed unit hexagon of the axial lattice. -/
def unitHex (x : ℤ × ℤ) : Prop :=
  |x.1| ≤ 1 ∧ |x.2| ≤ 1 ∧ |x.1 + x.2| ≤ 1

/-- Signed area in units of the oriented axial basis parallelogram. -/
def axialDet (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

private theorem by_axes {g h : AutΛ}
    (hx : g (1, 0) = h (1, 0)) (hy : g (0, 1) = h (0, 1)) : g = h := by
  apply AddEquiv.ext
  rintro ⟨a, b⟩
  have hdecomp : (a, b) = a • ((1, 0) : ℤ × ℤ) + b • ((0, 1) : ℤ × ℤ) := by
    change (a, b) = (a * 1 + b * 0, a * 0 + b * 1)
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [hdecomp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hx, hy]

/-- The nonzero points of the unit hexagon form one orbit of the rotation group. -/
theorem unitHex_orbit {x : ℤ × ℤ} (hx : unitHex x) (hne : x ≠ 0) :
    ∃ n : ℕ, rotN n (1, 0) = x := by
  have h : x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, 1) ∨ x = (-1, 0) ∨
      x = (0, -1) ∨ x = (1, -1) := by
    change x ≠ (0, 0) at hne
    simp only [unitHex, abs_le] at hx
    simp only [Ne, Prod.ext_iff] at hne ⊢
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private theorem fixes_first_axis (g : AutΛ) (hx : g (1, 0) = (1, 0))
    (hy : unitHex (g (0, 1))) (hd : unitHex (g ((1, 0) - (0, 1)))) :
    g = AddEquiv.refl (ℤ × ℤ) ∨ g = rot60.trans axisSwap := by
  have h0 : g (0, 1) ≠ (0, 0) := (map_ne_zero_iff g g.injective).mpr (by decide)
  have h1 : g (0, 1) ≠ (1, 0) := by
    intro he
    exact (by decide : ((0, 1) : ℤ × ℤ) ≠ (1, 0)) (g.injective (he.trans hx.symm))
  have h : g (0, 1) = (0, 1) ∨ g (0, 1) = (1, -1) := by
    rw [map_sub, hx] at hd
    simp only [unitHex, abs_le, Prod.fst_sub, Prod.snd_sub] at hy hd
    simp only [Ne, Prod.ext_iff] at h0 h1 ⊢
    omega
  rcases h with he | he
  · exact Or.inl (by_axes hx he)
  · exact Or.inr (by_axes hx he)

/-- Every additive automorphism taking the three edges of one unit triangle
    into the unit hexagon is a rotation or a reflected rotation. -/
theorem dSix_of_unitTriangle (g : AutΛ) (hx : unitHex (g (1, 0)))
    (hy : unitHex (g (0, 1))) (hd : unitHex (g ((1, 0) - (0, 1)))) :
    g ∈ dSix := by
  obtain ⟨n, hn⟩ := unitHex_orbit hx ((map_ne_zero_iff g g.injective).mpr (by decide))
  let r := rotN n
  have hr : r ∈ cSix := rotN_mem_cSix n
  have hback : ∀ x, unitHex x → unitHex (r.symm x) := by
    intro x h
    apply (cSix_preserves r hr (r.symm x) 1).mp
    rw [AddEquiv.apply_symm_apply]
    exact h
  have hfix : g.trans r.symm (1, 0) = (1, 0) := by
    rw [AddEquiv.trans_apply, ← hn]
    exact r.symm_apply_apply _
  have hmem : g.trans r.symm ∈ dSix := by
    rcases fixes_first_axis _ hfix (hback _ hy) (hback _ hd) with he | he
    · rw [he]
      exact dSix_id
    · rw [he]
      exact mem_dSix.mpr (Or.inr ⟨rot60, rotN_mem_cSix 1, rfl⟩)
  have heq : (g.trans r.symm).trans r = g :=
    AddEquiv.ext fun x => r.apply_symm_apply (g x)
  rw [← heq]
  exact dSix_mul _ hmem _ (cSix_subset_dSix hr)

/-- The twelve listed symmetries exhaust the unit-hexagon stabilizer. -/
theorem dSix_iff_unitHex (g : AutΛ) :
    g ∈ dSix ↔ ∀ x, unitHex (g x) ↔ unitHex x := by
  constructor
  · intro hg x
    exact dSix_preserves g hg x 1
  · intro h
    apply dSix_of_unitTriangle
    all_goals apply (h _).mpr; unfold unitHex; decide

private theorem rot60_area (x y : ℤ × ℤ) : axialDet (rot60 x) (rot60 y) = axialDet x y := by
  simp only [axialDet, rot60_apply, Int.neg_mul, Int.mul_neg, Int.mul_add, Int.add_mul]
  omega

private theorem swap_area (x y : ℤ × ℤ) :
    axialDet (axisSwap x) (axisSwap y) = -axialDet x y := by
  simp only [axialDet, axisSwap_apply]
  omega

theorem cSix_preserves_axialDet (g : AutΛ) (hg : g ∈ cSix) (x y : ℤ × ℤ) :
    axialDet (g x) (g y) = axialDet x y := by
  obtain ⟨n, -, rfl⟩ := mem_cSix.mp hg
  clear hg
  induction n with
  | zero => rfl
  | succ n ih => exact (rot60_area (rotN n x) (rotN n y)).trans ih

/-- The six rotations are precisely the orientation-preserving members. -/
theorem cSix_iff_unitHex_orientation (g : AutΛ) :
    g ∈ cSix ↔ (∀ x, unitHex (g x) ↔ unitHex x) ∧ axialDet (g (1, 0)) (g (0, 1)) = 1 := by
  constructor
  · intro hg
    refine ⟨(dSix_iff_unitHex g).mp (cSix_subset_dSix hg), ?_⟩
    rw [cSix_preserves_axialDet g hg]
    rfl
  · rintro ⟨hp, ha⟩
    rcases mem_dSix.mp ((dSix_iff_unitHex g).mpr hp) with hc | ⟨h, hh, rfl⟩
    · exact hc
    · rw [AddEquiv.trans_apply, AddEquiv.trans_apply, swap_area,
          cSix_preserves_axialDet h hh] at ha
      exact False.elim ((by decide : -axialDet (1, 0) (0, 1) ≠ 1) ha)

theorem dSix_symm (g : AutΛ) (hg : g ∈ dSix) : g.symm ∈ dSix := by
  apply (dSix_iff_unitHex _).mpr
  intro x
  have h := (dSix_iff_unitHex g).mp hg (g.symm x)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

theorem cSix_symm (g : AutΛ) (hg : g ∈ cSix) : g.symm ∈ cSix := by
  apply (cSix_iff_unitHex_orientation _).mpr
  refine ⟨(dSix_iff_unitHex _).mp (dSix_symm g (cSix_subset_dSix hg)), ?_⟩
  rw [← cSix_preserves_axialDet g hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

end LEL
