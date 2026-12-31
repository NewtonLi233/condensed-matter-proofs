import LEL.CountCells

/-!
# The six character values for the hexagonal window

For a point symmetry g we compare fixed supports with one canonical
placement per translation class fixed by g. Their difference is the
trace of g on the displacement space. The counts include every radius.
-/

noncomputable section
namespace LEL
open Count Finset

private theorem middle_step {r : ℕ} {A : Patch}
    (he : inDir r stepE A) (hd : inDir r (stepF-stepE) A) : inDir r stepF A := by
  apply (fits_iff _ _ _).mpr
  intro x hx
  have h₁ := (fits_iff _ _ _).mp he x hx
  have h₂ := (fits_iff _ _ _).mp hd x hx
  simp only [hex_mem_bounds, stepE, stepF, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
  omega

private theorem next_direction (r : ℕ) (A : Patch) (u v : Site) (hu : rot60 u = v) :
    inDir r v (A.image rot60) ↔ inDir r u A := by
  subst v
  exact fits_image r A rot60 (rot_mem 1) u

/-- Three unit steps, with just two adjacent pair intersections remaining. -/
theorem diff_id (r : ℕ) :
    (ev r (AddEquiv.refl Site) : ℤ) - (countNE (hex r) (canonId r) : ℤ) =
      3*(2^(3*r*r+r)-1) - 2*(2^(3*r*r)-1) := by
  let P := inDir r stepE
  let Q := inDir r stepF
  let U := inDir r (stepF-stepE)
  let I := held (AddEquiv.refl Site)
  have hi (A : Patch) : I A := image_id
  have hdiff : cnt r I - cnt r (canonId r) = cnt r (fun A => P A ∨ Q A ∨ U A) := by
    have h := cnt_drop r I (fun A => P A ∨ Q A ∨ U A)
    have hl : cnt r (fun A => I A ∧ ¬(P A ∨ Q A ∨ U A)) = cnt r (canonId r) := by
      apply cnt_congr
      intro A _ _
      simp only [hi A, true_and, not_or, P, Q, U, inDir, canonId]
    have hr : cnt r (fun A => I A ∧ (P A ∨ Q A ∨ U A)) =
        cnt r (fun A => P A ∨ Q A ∨ U A) := by
      apply cnt_congr
      intro A _ _
      exact and_iff_right (hi A)
    rwa [hl, hr] at h
  have hPQ (A : Patch) : Q (A.image rot60) ↔ P A :=
    next_direction r A stepE stepF (by decide)
  have hQU (A : Patch) : U (A.image rot60) ↔ Q A :=
    next_direction r A stepF (stepF-stepE) (by decide)
  have ePQ := cnt_symm r rot60 (rot_mem 1) P Q hPQ
  have eQU := cnt_symm r rot60 (rot_mem 1) Q U hQU
  have eT := cnt_symm r rot60 (rot_mem 1) (fun A => P A ∧ Q A)
    (fun A => Q A ∧ U A) (fun A => and_congr (hPQ A) (hQU A))
  have emid : cnt r (fun A => P A ∧ (Q A ∨ U A)) = cnt r (fun A => P A ∧ Q A) := by
    apply cnt_congr
    intro A _ _
    exact ⟨fun h => ⟨h.1, h.2.elim id (middle_step h.1)⟩,
      fun h => ⟨h.1, Or.inl h.2⟩⟩
  change cnt r I - cnt r (canonId r) = _
  rw [hdiff, cnt_or r P _, cnt_or r Q U, emid, ← eT, ← eQU, ← ePQ]
  unfold P Q
  rw [cnt_edge, cnt_triangle]
  ring

/-- The canonical placement for a sixth turn is already fixed. -/
theorem diff_60 (r : ℕ) :
    (ev r rot60 : ℤ) - (countNE (hex r) canon60 : ℤ) = 0 := sub_self _

/-- A third turn has two additional offsets, related by the half-turn. -/
theorem diff_120 (r : ℕ) :
    (ev r (rotN 2) : ℤ) - (countNE (hex r) canon120 : ℤ) = -2*(2^(r*r)-1) := by
  let P := held (rotN 2)
  let Q := moved (rotN 2) stepE
  let U := moved (rotN 2) (-stepE)
  have h₁ : cnt r (fun A => P A ∨ Q A ∨ U A) =
      cnt r P + cnt r (fun A => Q A ∨ U A) := by
    apply cnt_disj
    intro A ha hp hu
    rcases hu with h | h
    · exact held_ne ha (by decide : stepE ≠ 0) hp h
    · exact held_ne ha (by decide : -stepE ≠ 0) hp h
  have h₂ : cnt r (fun A => Q A ∨ U A) = cnt r Q + cnt r U :=
    cnt_disj r Q U (fun _ ha => moved_ne ha (by decide : stepE ≠ -stepE))
  have e : cnt r Q = cnt r U :=
    cnt_moved_symm r (rotN 3) (rot_mem 3) (rotN 2) (rotN 2) _ _ (by decide) (fun _ => rfl)
  change cnt r P - cnt r (fun A => P A ∨ Q A ∨ U A) = _
  rw [h₁, h₂, ← e]
  unfold Q
  rw [cnt_turn]
  ring

/-- The three nonzero half-turn offsets are exchanged by sixth turns. -/
theorem diff_180 (r : ℕ) :
    (ev r (rotN 3) : ℤ) - (countNE (hex r) canon180 : ℤ) =
      -3*(2^((3*r*r+r)/2)-1) := by
  let P := held (rotN 3)
  let Q := moved (rotN 3) stepE
  let U := moved (rotN 3) stepF
  let V := moved (rotN 3) (stepF-stepE)
  have h₁ : cnt r (fun A => P A ∨ Q A ∨ U A ∨ V A) =
      cnt r P + cnt r (fun A => Q A ∨ U A ∨ V A) := by
    apply cnt_disj
    intro A ha hp hu
    rcases hu with h | h | h
    · exact held_ne ha (by decide : stepE ≠ 0) hp h
    · exact held_ne ha (by decide : stepF ≠ 0) hp h
    · exact held_ne ha (by decide : stepF-stepE ≠ 0) hp h
  have h₂ : cnt r (fun A => Q A ∨ U A ∨ V A) =
      cnt r Q + cnt r (fun A => U A ∨ V A) := by
    apply cnt_disj
    intro A ha hq hu
    rcases hu with h | h
    · exact moved_ne ha (by decide : stepE ≠ stepF) hq h
    · exact moved_ne ha (by decide : stepE ≠ stepF-stepE) hq h
  have h₃ : cnt r (fun A => U A ∨ V A) = cnt r U + cnt r V :=
    cnt_disj r U V (fun _ ha => moved_ne ha (by decide : stepF ≠ stepF-stepE))
  have e₁ : cnt r Q = cnt r U :=
    cnt_moved_symm r rot60 (rot_mem 1) (rotN 3) (rotN 3) _ _ (by decide) (fun _ => rfl)
  have e₂ : cnt r U = cnt r V :=
    cnt_moved_symm r rot60 (rot_mem 1) (rotN 3) (rotN 3) _ _ (by decide) (fun _ => rfl)
  change cnt r P - cnt r (fun A => P A ∨ Q A ∨ U A ∨ V A) = _
  rw [h₁, h₂, h₃, ← e₂, ← e₁]
  unfold Q
  rw [cnt_half]
  ring

/-- The axial mirror leaves the horizontal step invariant. -/
theorem diff_axis (r : ℕ) :
    (ev r (rot60.trans axisSwap) : ℤ) - (countNE (hex r) (canonAxis r) : ℤ) =
      2^((3*r*r+r+2*r)/2)-1 :=
  (cnt_drop r (held (rot60.trans axisSwap)) (fun A => fits r A stepE)).trans (cnt_axis r)

/-- The other mirror combines two triangle contributions and one reversed edge. -/
theorem diff_swap (r : ℕ) :
    (ev r axisSwap : ℤ) - (countNE (hex r) (canonSwap r) : ℤ) =
      2*(2^((3*r*r+r)/2)-1) - (2^((3*r*r+r+2*((r+1)/2))/2)-1) := by
  let P := held axisSwap
  let Q := moved axisSwap (stepE-stepF)
  let U := fun A => fits r A stepE
  have hd (A : Patch) (ha : A.Nonempty) (p : P A) (q : Q A) :=
    held_ne ha (by decide : stepE-stepF ≠ 0) p q
  have h₁ := cnt_disj r P Q hd
  have h₂ := cnt_drop r (fun A => P A ∨ Q A) U
  have h₃ : cnt r (fun A => (P A ∨ Q A) ∧ U A) =
      cnt r (fun A => P A ∧ U A) + cnt r (fun A => Q A ∧ U A) := by
    rw [show (fun A => (P A ∨ Q A) ∧ U A) = (fun A => (P A ∧ U A) ∨ (Q A ∧ U A))
      from funext (fun _ => propext or_and_right)]
    exact cnt_disj _ _ _ (fun A ha p q => hd A ha p.1 q.1)
  have hp : cnt r (fun A => P A ∧ U A) = 2^((3*r*r+r)/2)-1 := cnt_mirror r
  have hq : cnt r (fun A => Q A ∧ U A) = 2^((3*r*r+r)/2)-1 := cnt_other_mirror r
  have hc : cnt r Q = 2^((3*r*r+r+2*((r+1)/2))/2)-1 := cnt_normal r
  rw [h₁, h₃, hp, hq, hc] at h₂
  change cnt r P - cnt r (fun A => (P A ∨ Q A) ∧ ¬U A) = _
  omega

end LEL
