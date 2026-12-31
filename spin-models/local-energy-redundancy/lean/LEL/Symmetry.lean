import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Card

/-!
# Triangular lattice point groups

The axial coordinates correspond to unit vectors making a 60 degree angle.
The third coordinate is minus the sum of the two displayed coordinates.
A positive sixth turn cyclically permutes the three coordinates and negates
them. Swapping the displayed coordinates gives a reflection.
-/

namespace LEL

local notation "AutΛ" => ((ℤ × ℤ) ≃+ (ℤ × ℤ))

/-- A counterclockwise sixth turn about the origin. -/
def rot60 : AutΛ where
  toFun x := (-x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, -x.1)
  left_inv x := by apply Prod.ext <;> dsimp <;> omega
  right_inv x := by apply Prod.ext <;> dsimp <;> omega
  map_add' x y := by apply Prod.ext <;> dsimp <;> omega

/-- Reflection in the bisector of the two axial basis vectors. -/
def axisSwap : AutΛ where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem rot60_apply (x : ℤ × ℤ) : rot60 x = (-x.2, x.1 + x.2) := rfl

theorem axisSwap_apply (x : ℤ × ℤ) : axisSwap x = (x.2, x.1) := rfl

/-- Rotation through `n` sixth turns, with composition in application order. -/
def rotN : ℕ → AutΛ
  | 0 => AddEquiv.refl (ℤ × ℤ)
  | n + 1 => (rotN n).trans rot60

theorem rotN_add (n m : ℕ) : rotN (n + m) = (rotN n).trans (rotN m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, rotN, ih, rotN]; rfl

theorem rotN_six : rotN 6 = AddEquiv.refl (ℤ × ℤ) := by
  apply AddEquiv.ext
  intro x
  simp only [rotN, AddEquiv.trans_apply, rot60_apply, AddEquiv.refl_apply]
  apply Prod.ext <;> dsimp <;> omega

theorem axisSwap_square : axisSwap.trans axisSwap = AddEquiv.refl (ℤ × ℤ) := rfl

theorem axisSwap_rot60 : axisSwap.trans rot60 = (rotN 5).trans axisSwap := by
  apply AddEquiv.ext
  intro x
  simp only [rotN, AddEquiv.trans_apply, axisSwap_apply, rot60_apply, AddEquiv.refl_apply]
  apply Prod.ext <;> dsimp <;> omega

open scoped Classical

/-- The six rotations of the triangular lattice. -/
noncomputable def cSix : Finset AutΛ := (Finset.range 6).image rotN

/-- All rotations and reflected rotations of the triangular lattice. -/
noncomputable def dSix : Finset AutΛ :=
  cSix ∪ cSix.image (fun g => g.trans axisSwap)

theorem mem_cSix {g : AutΛ} : g ∈ cSix ↔ ∃ n : ℕ, n < 6 ∧ rotN n = g := by
  simp only [cSix, Finset.mem_image, Finset.mem_range]

theorem mem_dSix {g : AutΛ} :
    g ∈ dSix ↔ g ∈ cSix ∨ ∃ h ∈ cSix, h.trans axisSwap = g := by
  simp only [dSix, Finset.mem_union, Finset.mem_image]

theorem rotN_mem_cSix (n : ℕ) : rotN n ∈ cSix := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · exact mem_cSix.mpr ⟨n, hn, rfl⟩
    · have hr : rotN n = rotN (n - 6) := by
        calc
          rotN n = rotN (n - 6 + 6) := congrArg rotN (by omega)
          _ = (rotN (n - 6)).trans (rotN 6) := rotN_add _ _
          _ = rotN (n - 6) := by rw [rotN_six]; rfl
      rw [hr]
      exact ih _ (by omega)

theorem cSix_id : AddEquiv.refl (ℤ × ℤ) ∈ cSix := rotN_mem_cSix 0

theorem cSix_mul : ∀ g ∈ cSix, ∀ h ∈ cSix, g.trans h ∈ cSix := by
  intro g hg h hh
  obtain ⟨n, _, rfl⟩ := mem_cSix.mp hg
  obtain ⟨m, _, rfl⟩ := mem_cSix.mp hh
  rw [← rotN_add]
  exact rotN_mem_cSix _

theorem cSix_subset_dSix : cSix ⊆ dSix :=
  fun _ h => mem_dSix.mpr (Or.inl h)

theorem dSix_id : AddEquiv.refl (ℤ × ℤ) ∈ dSix := cSix_subset_dSix cSix_id

private theorem postRot {g : AutΛ} (hg : g ∈ dSix) : g.trans rot60 ∈ dSix := by
  rcases mem_dSix.mp hg with hc | ⟨h, hh, rfl⟩
  · exact cSix_subset_dSix (cSix_mul _ hc _ (rotN_mem_cSix 1))
  · change h.trans (axisSwap.trans rot60) ∈ dSix
    rw [axisSwap_rot60]
    exact mem_dSix.mpr (Or.inr ⟨_, cSix_mul h hh _ (rotN_mem_cSix 5), rfl⟩)

private theorem postSwap {g : AutΛ} (hg : g ∈ dSix) : g.trans axisSwap ∈ dSix := by
  rcases mem_dSix.mp hg with hc | ⟨h, hh, rfl⟩
  · exact mem_dSix.mpr (Or.inr ⟨g, hc, rfl⟩)
  · exact cSix_subset_dSix hh

theorem dSix_mul : ∀ g ∈ dSix, ∀ h ∈ dSix, g.trans h ∈ dSix := by
  intro g hg h hh
  have hr : ∀ a ∈ cSix, g.trans a ∈ dSix := by
    intro a ha
    obtain ⟨n, -, rfl⟩ := mem_cSix.mp ha
    clear ha
    induction n with
    | zero => exact hg
    | succ n ih => exact postRot ih
  rcases mem_dSix.mp hh with hc | ⟨a, ha, rfl⟩
  · exact hr h hc
  · exact postSwap (hr a ha)

-- The point (1,2) lies on no reflection axis. Its orbit distinguishes
-- the maps. Both small finite checks reduce inside the Lean kernel.
private theorem rot_test : ∀ i j : Fin 6,
    rotN i.val (1, 2) = rotN j.val (1, 2) → i = j := by decide

private theorem mirror_test : ∀ i j : Fin 6,
    rotN i.val (1, 2) ≠ axisSwap (rotN j.val (1, 2)) := by decide

theorem cSix_card : cSix.card = 6 := by
  unfold cSix
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  exact congrArg Fin.val
    (rot_test ⟨i, Finset.mem_range.mp hi⟩ ⟨j, Finset.mem_range.mp hj⟩
      (AddEquiv.congr_fun e (1, 2)))

theorem dSix_card : dSix.card = 12 := by
  have hinj : Function.Injective (fun g : AutΛ => g.trans axisSwap) := by
    intro g h e
    exact AddEquiv.ext fun x => axisSwap.injective (AddEquiv.congr_fun e x)
  have hdis : Disjoint cSix (cSix.image (fun g => g.trans axisSwap)) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨i, hi, e⟩ := mem_cSix.mp hg
    obtain ⟨j, hj, rfl⟩ := mem_cSix.mp hh
    exact mirror_test ⟨i, hi⟩ ⟨j, hj⟩ (AddEquiv.congr_fun e (1, 2))
  unfold dSix
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hinj, cSix_card]

private def inside (x : ℤ × ℤ) (r : ℕ) : Prop :=
  |x.1| ≤ (r : ℤ) ∧ |x.2| ≤ (r : ℤ) ∧ |x.1 + x.2| ≤ (r : ℤ)

private theorem rot_inside (x : ℤ × ℤ) (r : ℕ) : inside (rot60 x) r ↔ inside x r := by
  simp only [inside, rot60_apply, abs_neg, show -x.2 + (x.1 + x.2) = x.1 by omega]
  exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩

private theorem swap_inside (x : ℤ × ℤ) (r : ℕ) : inside (axisSwap x) r ↔ inside x r := by
  simp only [inside, axisSwap_apply, add_comm x.2 x.1]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

theorem cSix_preserves : ∀ g ∈ cSix, ∀ (x : ℤ × ℤ) (r : ℕ),
    (|(g x).1| ≤ (r : ℤ) ∧ |(g x).2| ≤ (r : ℤ) ∧ |(g x).1 + (g x).2| ≤ (r : ℤ)) ↔
    (|x.1| ≤ (r : ℤ) ∧ |x.2| ≤ (r : ℤ) ∧ |x.1 + x.2| ≤ (r : ℤ)) := by
  intro g hg x r
  obtain ⟨n, -, rfl⟩ := mem_cSix.mp hg
  clear hg
  change inside (rotN n x) r ↔ inside x r
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (rot_inside (rotN n x) r).trans ih

theorem dSix_preserves : ∀ g ∈ dSix, ∀ (x : ℤ × ℤ) (r : ℕ),
    (|(g x).1| ≤ (r : ℤ) ∧ |(g x).2| ≤ (r : ℤ) ∧ |(g x).1 + (g x).2| ≤ (r : ℤ)) ↔
    (|x.1| ≤ (r : ℤ) ∧ |x.2| ≤ (r : ℤ) ∧ |x.1 + x.2| ≤ (r : ℤ)) := by
  intro g hg x r
  rcases mem_dSix.mp hg with hc | ⟨h, hh, rfl⟩
  · exact cSix_preserves g hc x r
  · exact (swap_inside (h x) r).trans (cSix_preserves h hh x r)

end LEL
