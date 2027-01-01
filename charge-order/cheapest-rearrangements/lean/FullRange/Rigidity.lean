import FullRange.Basic

namespace FullRange

/-- A function invariant under a unit step along the diagonal reduces to
its restriction to the horizontal axis. -/
theorem diagonal_factor {n : ℕ} [NeZero n] {f : ZMod n × ZMod n → ℝ}
    (h : ∀ x y, f (x+1,y+1) = f (x,y)) (x y : ZMod n) :
    f (x,y) = f (x-y,0) := by
  have hstep (k : ℕ) : f (x-y+k, (k : ZMod n)) = f (x-y,0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, h, ih]
  simpa only [ZMod.natCast_zmod_val, sub_add_cancel] using hstep y.val

/-- A period-three sequence on a finite ring factors through its residue
class modulo three. -/
theorem period_three_factor {n : ℕ} [NeZero n] (hdiv : 3 ∣ n) {g : ZMod n → ℝ}
    (h : ∀ r, g (r+3) = g r) (x : ZMod n) :
    g x = g (((ZMod.castHom hdiv (ZMod 3) x).val : ℕ) : ZMod n) := by
  have hn (k : ℕ) : g (k : ZMod n) = g (((k : ZMod 3).val : ℕ) : ZMod n) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 3
      · rw [ZMod.val_natCast_of_lt hk]
      · have e := ih (k-3) (by omega)
        have hk' : k - 3 + 3 = k := by omega
        rw [← hk', Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, h,
          ZMod.natCast_self, add_zero]
        exact e
  have hcast : ZMod.castHom hdiv (ZMod 3) x = (x.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast]
  simpa only [ZMod.natCast_zmod_val] using hn x.val

variable {q : ℕ}

theorem color_add (p u : Torus q) : color (p+u) = color p + color u := by
  unfold color
  rw [Prod.fst_add, Prod.snd_add, show p.1+u.1-(p.2+u.2) = p.1-p.2+(u.1-u.2) by abel, map_add]

theorem color_sub (p u : Torus q) : color (p-u) = color p - color u := by
  unfold color
  rw [Prod.fst_sub, Prod.snd_sub, show p.1-u.1-(p.2-u.2) = p.1-p.2-(u.1-u.2) by abel, map_sub]

theorem color_units : color (q:=q) (1,0) = 1 ∧ color (q:=q) (0,1) = -1 := by
  simp only [color, sub_zero, zero_sub, map_neg, map_one, and_self]

theorem crystal_binary (r : ZMod 3) : Binary (crystal (q:=q) r) := by
  intro p
  unfold crystal
  split <;> simp

/-- The three residues encountered around a triangle contain r exactly once. -/
theorem three_color_indicator (p r : ZMod 3) :
    (if p = r then (1 : ℝ) else 0) + (if p+1 = r then 1 else 0) +
      (if p-1 = r then 1 else 0) = 1 := by
  have h : ∀ a b : ZMod 3,
      (if a = b then (1 : ℕ) else 0) + (if a+1 = b then 1 else 0) +
        (if a-1 = b then 1 else 0) = 1 := by decide
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    congrArg (fun n : ℕ => (n : ℝ)) (h p r)

theorem crystal_perfect (r : ZMod 3) : Perfect (crystal (q:=q) r) (1,0) (0,1) := by
  intro p
  obtain ⟨hu,hv⟩ := color_units (q:=q)
  have h := three_color_indicator (color p) r
  simp only [crystal, color_add, color_sub, hu, hv, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨h, by linarith only [h]⟩

variable [NeZero q]

/-- Every site belongs to three translated upward triangles. -/
theorem crystal_count (r : ZMod 3) :
    3 * count (crystal (q:=q) r) = (Fintype.card (Torus q) : ℝ) := by
  have hs := Fintype.sum_congr _ _ (fun p : Torus q => (crystal_perfect r p).1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shift, sum_shift,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  unfold count at hs ⊢
  linarith only [hs]

omit [NeZero q] in
/-- The two unit triangles sharing an edge have identical sums. Cancel
the two sites on the common edge to obtain diagonal invariance. -/
theorem perfect_diagonal {f : Torus q → ℝ} (hp : Perfect f (1,0) (0,1))
    (x y : ZMod (3*q)) : f (x+1,y+1) = f (x,y) := by
  have h₁ := (hp (x,y)).1
  have h₂ := (hp (x+1,y+1)).2
  change f (x,y) + f (x+1,y+0) + f (x+0,y+1) = 1 at h₁
  change f (x+1,y+1) + f (x+1-1,y+1-0) + f (x+1-0,y+1-1) = 1 at h₂
  simp only [add_zero, sub_zero, add_sub_cancel_right] at h₁ h₂
  linarith only [h₁, h₂]

/-- Translating the horizontal three-term relation by one site gives
the period three identity, without assuming binary occupation. -/
theorem perfect_horizontal {f : Torus q → ℝ} (hp : Perfect f (1,0) (0,1))
    (r : ZMod (3*q)) : f (r+3,0) = f (r,0) := by
  have ht (s : ZMod (3*q)) : f (s,0) + f (s+1,0) + f (s+2,0) = 1 := by
    have h := (hp (s+1,0)).1
    change f (s+1,0) + f (s+1+1,0+0) + f (s+1+0,0+1) = 1 at h
    rw [zero_add, add_zero, zero_add, show s+1+1=s+2 by ring,
      diagonal_factor (perfect_diagonal hp) (s+1) 1, add_sub_cancel_right] at h
    linarith only [h]
  have h := ht (r+1)
  rw [show r+1+1=r+2 by ring, show r+1+2=r+3 by ring] at h
  linarith only [h, ht r]

theorem perfect_color_factor {f : Torus q → ℝ} (hp : Perfect f (1,0) (0,1))
    (p : Torus q) : f p = f (((color p).val : ZMod (3*q)),0) := by
  obtain ⟨x,y⟩ := p
  rw [diagonal_factor (perfect_diagonal hp)]
  exact period_three_factor (dvd_mul_right 3 q) (g:=fun r => f (r,0))
    (perfect_horizontal hp) (x-y)

theorem binary_three_colors {g : ZMod 3 → ℝ} (hg : Binary g)
    (hs : g 0 + g 1 + g 2 = 1) :
    ∃ r : ZMod 3, ∀ p, g p = if p = r then 1 else 0 := by
  have h : ∀ p : ZMod 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  rcases hg 0 with ha | ha <;> rcases hg 1 with hb | hb <;>
    rcases hg 2 with hc | hc <;> try linarith only [ha, hb, hc, hs]
  · refine ⟨2, ?_⟩
    intro p
    rcases h p with rfl | rfl | rfl <;> simp [ha,hb,hc, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  · refine ⟨1, ?_⟩
    intro p
    rcases h p with rfl | rfl | rfl <;> simp [ha,hb,hc, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  · refine ⟨0, ?_⟩
    intro p
    rcases h p with rfl | rfl | rfl <;> simp [ha,hb,hc, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]

theorem perfect_iff {f : Torus q → ℝ} (hf : Binary f) :
    Perfect f (1,0) (0,1) ↔ ∃ r : ZMod 3, f = crystal r := by
  constructor
  · intro hp
    let g := fun c : ZMod 3 => f ((c.val : ZMod (3*q)),0)
    have hg : Binary g := fun _ => hf _
    have hs := (hp (0,0)).1
    rw [perfect_color_factor hp (0,0), perfect_color_factor hp ((0,0)+(1,0)),
      perfect_color_factor hp ((0,0)+(0,1))] at hs
    have hzero : color (q:=q) (0,0) = 0 := by simp only [color, sub_zero, map_zero]
    rw [color_add, color_add, hzero, zero_add, zero_add, (color_units (q:=q)).1,
      (color_units (q:=q)).2, show (-1 : ZMod 3) = 2 by decide] at hs
    obtain ⟨r,hr⟩ := binary_three_colors hg hs
    refine ⟨r, ?_⟩
    funext p
    exact (perfect_color_factor hp p).trans (hr (color p))
  · rintro ⟨r,rfl⟩
    exact crystal_perfect r

omit [NeZero q] in
/-- The three translated crystals are different as labeled occupations. -/
theorem crystal_injective : Function.Injective (crystal (q:=q)) := by
  intro r s he
  let z : Torus q := ((r.val : ZMod (3*q)),0)
  have hz : color z = r := by
    simp only [color, z, sub_zero, map_natCast, ZMod.natCast_zmod_val]
  have h := congrFun he z
  by_contra hrs
  simp only [crystal, hz, if_true, if_neg hrs, one_ne_zero] at h

end FullRange

