import LEL.Model
import LEL.Symmetry

/-!
# Sums over the triangular point groups

Inverse rotations have equal weights. Conjugation by a sixth turn
cycles the three mirror axes in each of the two reflection classes.
-/

namespace LEL
open Finset
open scoped Classical

variable {R : Type} [AddCommMonoid R]

private theorem sumRotations (f : Sym → R) :
    (∑ g ∈ cSix, f g) =
      f (AddEquiv.refl Site) + f rot60 + f (rotN 2) + f (rotN 3) + f (rotN 4) + f (rotN 5) := by
  have hinj : Set.InjOn rotN ↑(range 6) :=
    card_image_iff.mp (cSix_card.trans (card_range 6).symm)
  unfold cSix
  rw [sum_image (fun _ hx _ hy e => hinj hx hy e)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rfl

private theorem opposite_turns (n m : ℕ) (h : n + m = 6) : rotN m = (rotN n).symm := by
  have he : (rotN n).trans (rotN m) = AddEquiv.refl Site := by
    rw [← rotN_add, h, rotN_six]
  apply AddEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := (rotN n).surjective x
  rw [AddEquiv.symm_apply_apply]
  exact AddEquiv.congr_fun he y

/-- Collect the six rotations by inverse pairs. -/
theorem groupSumC (f : Sym → R) (hi : ∀ g : Sym, f g.symm = f g) :
    (∑ g ∈ cSix, f g) =
      f (AddEquiv.refl Site) + 2 • f rot60 + 2 • f (rotN 2) + f (rotN 3) := by
  rw [sumRotations, opposite_turns 1 5 rfl, opposite_turns 2 4 rfl, hi, hi,
    show rotN 1 = rot60 from rfl, two_nsmul, two_nsmul]
  ac_rfl

omit [AddCommMonoid R] in
private theorem reflected_step (f : Sym → R)
    (hr : ∀ g : Sym, f ((rot60.symm.trans g).trans rot60) = f g) (n : ℕ) :
    f ((rotN (n+2)).trans axisSwap) = f ((rotN n).trans axisSwap) := by
  have turns : rotN (n+2) = (rot60.trans (rotN n)).trans rot60 := by
    rw [show n+2 = 1+n+1 by omega, rotN_add (1+n) 1, rotN_add 1 n]
    rfl
  have rel (x : Site) : rot60 (axisSwap (rot60 x)) = axisSwap x := by
    simp only [rot60_apply, axisSwap_apply, Prod.ext_iff]
    omega
  rw [← hr ((rotN (n+2)).trans axisSwap), turns]
  apply congrArg f
  apply AddEquiv.ext
  intro x
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, rel]

private theorem sumMirrors (f : Sym → R)
    (hr : ∀ g : Sym, f ((rot60.symm.trans g).trans rot60) = f g) :
    (∑ g ∈ cSix, f (g.trans axisSwap)) =
      3 • f axisSwap + 3 • f (rot60.trans axisSwap) := by
  rw [sumRotations (fun g => f (g.trans axisSwap)),
    reflected_step f hr 2, reflected_step f hr 3, reflected_step f hr 0, reflected_step f hr 1]
  change f axisSwap + f (rot60.trans axisSwap) + f axisSwap + f (rot60.trans axisSwap) +
        f axisSwap + f (rot60.trans axisSwap) = _
  simp only [succ_nsmul, zero_nsmul, zero_add]
  ac_rfl

/-- Collect the twelve symmetries by inverse pairs and mirror classes. -/
theorem groupSumD (f : Sym → R) (hi : ∀ g : Sym, f g.symm = f g)
    (hr : ∀ g : Sym, f ((rot60.symm.trans g).trans rot60) = f g) :
    (∑ g ∈ dSix, f g) =
      f (AddEquiv.refl Site) + 2 • f rot60 + 2 • f (rotN 2) + f (rotN 3) +
      3 • f axisSwap + 3 • f (rot60.trans axisSwap) := by
  have hinj : Function.Injective (fun g : Sym => g.trans axisSwap) := by
    intro g h he
    exact AddEquiv.ext fun x => axisSwap.injective (AddEquiv.congr_fun he x)
  have hd : Disjoint cSix (cSix.image (fun g => g.trans axisSwap)) := by
    apply card_union_eq_card_add_card.mp
    rw [card_image_of_injective _ hinj, cSix_card]
    exact dSix_card
  unfold dSix
  rw [sum_union hd, sum_image (fun _ _ _ _ h => hinj h), groupSumC f hi, sumMirrors f hr,
    add_assoc _ (3 • f axisSwap) (3 • f (rot60.trans axisSwap))]

end LEL
