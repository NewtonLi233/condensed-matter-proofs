import Stripe.HubbardOccupation

/-!
# The six integer crystals with two particles per triangle

An exact triangular constraint forces at most three different site values.
If any site holds two particles, its two forward neighbours must be empty,
and the field is twice a one-color crystal. Otherwise it is binary.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {m : ℕ}

def doubleOcc (f : Cell L → ℝ) : Cell L → ℝ := fun x => 2 * f x

def doubleCandidates (hL : 3 ∣ L) : Finset (Cell L → ℝ) :=
  (kCandidates hL 1).image doubleOcc

omit [NeZero L] in
theorem doubleOcc_injective : Function.Injective (doubleOcc (L := L)) := by
  intro f g h
  funext x
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (congrFun h x)

omit [NeZero L] in
theorem IsBinary.double_occ (hf : IsBinary f) : IsTwoFlavor (doubleOcc f) := by
  constructor
  · intro x
    rcases hf x with h|h
    · exact ⟨0,by simp [doubleOcc,h]⟩
    · exact ⟨2,by simp [doubleOcc,h]⟩
  · intro x
    unfold doubleOcc
    linarith only [hf.le_one x]

theorem doubleOcc_loss (f : Cell L → ℝ) : kLoss (doubleOcc f) 2 = 0 ↔ kLoss f 1 = 0 := by
  rw [kLoss_zero,kLoss_zero]
  apply forall_congr'
  intro p
  simp only [triUp,triDown,doubleOcc,Nat.cast_ofNat,Nat.cast_one]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]

theorem doubleCandidates_card (hL : 3 ∣ L) : (doubleCandidates hL).card = 3 := by
  rw [doubleCandidates,card_image_of_injective _ doubleOcc_injective,kCandidates_card]
  decide

theorem doubleCandidates_iff (hL : 3 ∣ L) (f : Cell L → ℝ) :
    f ∈ doubleCandidates hL ↔ IsTwoFlavor f ∧ kLoss f 2 = 0 ∧
      doublons f = volume L * density f := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hl⟩ := (kCandidates_iff hL 1 g).mp hg
    refine ⟨hb.double_occ,(doubleOcc_loss _).mpr hl,
      hb.double_occ.doublons_full_iff.mpr ?_⟩
    intro x
    rcases hb x with e|e <;> simp [doubleOcc,e]
  · rintro ⟨hf,hl,hp⟩
    let g := fun x => f x / 2
    have he : doubleOcc g = f := by funext x; unfold doubleOcc g; ring
    have hg : IsBinary g := by
      intro x
      rcases (hf.doublons_full_iff.mp hp x) with e|e <;> norm_num [g,e]
    refine mem_image.mpr ⟨g,(kCandidates_iff hL 1 g).mpr ⟨hg,?_⟩,he⟩
    rw [← doubleOcc_loss,he,hl]

theorem triangle_values (hl : kLoss f m = 0) (p q : Cell L) :
    f q = f p ∨ f q = f (p+(1,0)) ∨ f q = f (p+(0,1)) := by
  rw [kLoss_zero,kTri_iff_lattice] at hl
  obtain ⟨x,rfl⟩ := red_surj_cell p
  obtain ⟨y,rfl⟩ := red_surj_cell q
  have ha : kColor (x+(1,0)) = kColor x + 1 := by simp [kColor]; ring
  have hb : kColor (x+(0,1)) = kColor x - 1 := by simp [kColor]; ring
  have hh : ∀ t u : ZMod 3, u = t ∨ u = t+1 ∨ u = t-1 := by decide
  have h : kColor y = kColor x ∨ kColor y = kColor (x+(1,0)) ∨
      kColor y = kColor (x+(0,1)) := by
    rw [ha,hb]
    exact hh _ _
  rcases h with h|h|h
  · exact Or.inl (kColor_constant hl _ _ h)
  · right; left
    simpa only [periodicLift,red_add_box,show red L (1,0) = (1,0) by simp [red]] using
      kColor_constant hl _ _ h
  · right; right
    simpa only [periodicLift,red_add_box,show red L (0,1) = (0,1) by simp [red]] using
      kColor_constant hl _ _ h

theorem two_triangle_classify (hf : IsOccupation f) (hl : kLoss f 2 = 0) :
    IsBinary f ∨ doublons f = volume L * density f := by
  have h2 : IsTwoFlavor f := ⟨hf,fun x => by simpa using hf.le_triangle hl x⟩
  by_cases he : ∃ x, f x = 2
  · obtain ⟨x,hx⟩ := he
    have ht := ((kLoss_zero _ _).mp hl x).1
    simp only [triUp,Nat.cast_ofNat,hx] at ht
    have hz : f (x+(1,0)) = 0 ∧ f (x+(0,1)) = 0 := by
      constructor <;> linarith only [ht,hf.nonneg (x+(1,0)),hf.nonneg (x+(0,1))]
    right
    apply h2.doublons_full_iff.mpr
    intro q
    rcases triangle_values hl x q with h|h|h
    · exact Or.inr (h.trans hx)
    · exact Or.inl (h.trans hz.1)
    · exact Or.inl (h.trans hz.2)
  · left
    intro x
    rcases h2.trichotomy x with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (he ⟨x,h⟩).elim

theorem doubleCandidates_disjoint (hL : 3 ∣ L) :
    Disjoint (kCandidates hL 2) (doubleCandidates hL) := by
  apply Finset.disjoint_left.mpr
  intro f h h'
  obtain ⟨hf,hl⟩ := (kCandidates_iff _ _ _).mp h
  have he := ((doubleCandidates_iff hL f).mp h').2.2
  rw [hf.doublons_zero,kLoss_density _ _ hl,kDensity,Nat.cast_ofNat] at he
  exact (mul_pos (volume_pos L) (by norm_num : (0:ℝ) < 2/3)).ne he

theorem two_triangle_candidates (hL : 3 ∣ L) (f : Cell L → ℝ) :
    f ∈ kCandidates hL 2 ∪ doubleCandidates hL ↔ IsOccupation f ∧ kLoss f 2 = 0 := by
  rw [mem_union,kCandidates_iff,doubleCandidates_iff]
  constructor
  · rintro (⟨hf,hl⟩|⟨hf,hl,_⟩)
    · exact ⟨hf.occupation,hl⟩
    · exact ⟨hf.1,hl⟩
  · rintro ⟨hf,hl⟩
    rcases two_triangle_classify hf hl with h|h
    · exact Or.inl ⟨h,hl⟩
    · exact Or.inr ⟨⟨hf,fun x => by simpa using hf.le_triangle hl x⟩,hl,h⟩

theorem two_triangle_card (hL : 3 ∣ L) :
    (kCandidates hL 2 ∪ doubleCandidates hL).card = 6 := by
  rw [card_union_of_disjoint (doubleCandidates_disjoint hL),doubleCandidates_card,
    kCandidates_card]
  decide

end Stripe
