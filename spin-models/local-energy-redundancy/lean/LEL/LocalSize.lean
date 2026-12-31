import LEL.CountDefs
import LEL.Fixed
import LEL.GroupSum

/-!
# Exact numbers of local binary structures

The identity contributes every subset. The other rotations fix the
centre and have uniform periods on the punctured ball. Reflection axes
through sites and through bond midpoints meet the ball in different
numbers of points. These counts give the two Burnside numerators.
-/

namespace LEL
open Finset

/-- Sum of the fixed-pattern counts for the six axial rotations. -/
def localC (r : ℕ) : ℕ :=
  let z := 3*r*(r+1)+1
  2^z + 2*2^(1+(z-1)/6) + 2*2^(1+(z-1)/3) + 2^((z+1)/2)

/-- Sum of the fixed-pattern counts for all twelve lattice symmetries. -/
def localD (r : ℕ) : ℕ :=
  let z := 3*r*(r+1)+1
  localC r + 3*2^((z+2*r+1)/2) + 3*2^((z+2*(r/2)+1)/2)

/-- Restoring the empty support turns the nonconstant trace into the full trace. -/
theorem ev_plus_one (r : ℕ) (g : Sym) : ev r g + 1 = fixedCount (hex r) g := by
  let M := (hex r).powerset.filter (fun A => A.image g = A)
  have he : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), image_empty _⟩
  calc
    ev r g + 1 = (M.erase ∅).card + 1 := by
      unfold ev countNE
      apply congrArg (fun n => n + 1)
      apply congrArg Finset.card
      ext A
      simp only [M, mem_filter, mem_erase, and_assoc]
    _ = fixedCount (hex r) g := card_erase_add_one he

private theorem inverse_ev (r : ℕ) (g : Sym) : ev r g.symm + 1 = ev r g + 1 := by
  rw [ev_plus_one, ev_plus_one]
  unfold fixedCount
  apply congrArg Finset.card
  apply filter_congr
  intro A _
  have h : (A.image g.symm).image g = A := by
    simp only [image_image, show g ∘ g.symm = id from funext g.apply_symm_apply, image_id]
  constructor
  · intro ha
    exact (congrArg (Finset.image g) ha).symm.trans h
  · intro ha
    exact image_injective g.injective (h.trans ha.symm)

private theorem conjugate_ev (r : ℕ) (g : Sym) :
    ev r ((rot60.symm.trans g).trans rot60) + 1 = ev r g + 1 := by
  rw [ev_plus_one, ev_plus_one]
  let j : Sym := (rot60.symm.trans g).trans rot60
  have hs (x : Site) : rot60 x ∈ hex r ↔ x ∈ hex r := by
    rw [hex_mem, hex_mem]
    exact cSix_preserves _ (rotN_mem_cSix 1) x r
  have he (A : Patch) : (A.image rot60).image j = (A.image g).image rot60 := by
    rw [image_image, image_image]
    have eh : j ∘ rot60 = rot60 ∘ g := by
      funext x
      simp only [j, Function.comp_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [eh]
  have h (A : Patch) :
      (A.image rot60 ⊆ hex r ∧ (A.image rot60).image j = A.image rot60) ↔
        (A ⊆ hex r ∧ A.image g = A) := by
    rw [image_subset_iff, he, (image_injective rot60.injective).eq_iff]
    exact and_congr ⟨fun h _ hx => (hs _).mp (h _ hx), fun h _ hx => (hs _).mpr (h hx)⟩ Iff.rfl
  have hi (A : Patch) : (A.image rot60).image rot60.symm = A := by
    simp only [image_image, show rot60.symm ∘ rot60 = id from
      funext rot60.symm_apply_apply, image_id]
  have hi' (A : Patch) : (A.image rot60.symm).image rot60 = A := by
    simp only [image_image, show rot60 ∘ rot60.symm = id from
      funext rot60.apply_symm_apply, image_id]
  symm
  unfold fixedCount
  refine card_nbij' (fun A => A.image rot60) (fun A => A.image rot60.symm) ?_ ?_
    (fun A _ => hi A) (fun A _ => hi' A)
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    exact (h A).mpr hA
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    apply (h _).mp
    rw [hi']
    exact hA

private theorem maps_ball (r : ℕ) (g : Sym) (hg : g ∈ dSix) :
    ∀ x ∈ hex r, g x ∈ hex r := by
  intro x hx
  exact (hex_mem r _).mpr ((dSix_preserves g hg x r).mpr ((hex_mem r x).mp hx))

private theorem maps_punctured (r : ℕ) (g : Sym) (hg : g ∈ dSix) :
    ∀ x ∈ (hex r).erase 0, g x ∈ (hex r).erase 0 := by
  intro x hx
  obtain ⟨hne, hm⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨(map_ne_zero_iff g g.injective).mpr hne, maps_ball r g hg x hm⟩

private theorem origin_factor (r : ℕ) (g : Sym) (hg : g ∈ dSix) :
    fixedCount (hex r) g = 2 * fixedCount ((hex r).erase 0) g := by
  have h0 : (0 : Site) ∈ hex r := by simp
  have hs : ((hex r).erase 0).image g = (hex r).erase 0 :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (maps_punctured r g hg))
      (card_image_of_injective _ g.injective).symm.le
  have hn : fixedCount {0} g = 2 := by
    rw [fixedCount_involution {0} g (by simp) (by simp)]
    simp [filter_singleton]
  have hu : ({0} : Patch) ∪ (hex r).erase 0 = hex r := by
    rw [← insert_eq, insert_erase h0]
  have hd : Disjoint ({0} : Patch) ((hex r).erase 0) := by simp
  have ht := fixedCount_disjoint _ _ g hd g.injective.injOn (by simp) hs
  rw [hu, hn] at ht
  exact ht

private theorem turn_iterate (n k : ℕ) (x : Site) :
    (rotN n)^[k] x = rotN (n*k) x := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.mul_succ, rotN_add]
    rfl

private theorem turn_free (x : Site) (hx : x ≠ 0) (k : ℕ) (hk : 0 < k) (hlt : k < 6) :
    rotN k x ≠ x := by
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  change x ≠ (0, 0) at hx
  simp only [Ne, Prod.ext_iff] at hx
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Ne, rotN, AddEquiv.trans_apply, AddEquiv.refl_apply, rot60_apply, Prod.ext_iff] <;>
    omega

/-- Each proper divisor n of six gives a rotation with period 6/n
    on all nonzero sites. -/
theorem ev_divisor (r n p : ℕ) (hn : 0 < n) (hp : 0 < p) (hprod : n*p = 6) :
    ev r (rotN n) + 1 = 2 ^ (1 + ((hex r).card - 1)/p) := by
  have hg := cSix_subset_dSix (rotN_mem_cSix n)
  have hc := maps_punctured r _ hg
  have hperiod (x : Site) (_ : x ∈ (hex r).erase 0) : (rotN n)^[p] x = x := by
    rw [turn_iterate, hprod, rotN_six]
    rfl
  have hfree (x : Site) (hx : x ∈ (hex r).erase 0)
      (k : ℕ) (hk : 0 < k) (hkp : k < p) : (rotN n)^[k] x ≠ x := by
    rw [turn_iterate]
    apply turn_free x (mem_erase.mp hx).1 _ (Nat.mul_pos hn hk)
    exact (Nat.mul_lt_mul_of_pos_left hkp hn).trans_eq hprod
  rw [ev_plus_one, origin_factor r _ hg, fixedCount_uniform _ _ p hp hc hperiod hfree,
    card_erase_of_mem (by simp : (0 : Site) ∈ hex r), pow_add, pow_one]

private theorem axis_ball_sites (r : ℕ) :
    ((hex r).filter (fun x => rot60.trans axisSwap x = x)).card = 2*r+1 := by
  trans (Icc (-(r : ℤ)) (r : ℤ)).card
  · refine card_nbij' Prod.fst (fun a => (a, 0)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, hex_mem_bounds] at hx
      exact mem_Icc.mpr ⟨hx.1.1, hx.1.2.1⟩
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_filter, hex_mem_bounds, AddEquiv.trans_apply, rot60_apply,
        axisSwap_apply, Prod.ext_iff, and_true]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, AddEquiv.trans_apply, rot60_apply, axisSwap_apply, Prod.ext_iff] at h
      apply Prod.ext
      · rfl
      · change (0 : ℤ) = b
        omega
    · intro a _
      rfl
  · rw [Int.card_Icc]
    omega

private theorem mirror_ball_sites (r : ℕ) :
    ((hex r).filter (fun x => axisSwap x = x)).card = 2*(r/2)+1 := by
  trans (Icc (-((r : ℤ)/2)) ((r : ℤ)/2)).card
  · refine card_nbij' Prod.fst (fun a => (a, a)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, hex_mem_bounds, axisSwap_apply, Prod.ext_iff] at hx
      rw [mem_Icc]
      omega
    · intro a ha
      rw [mem_Icc] at ha
      simp only [mem_filter, hex_mem_bounds, axisSwap_apply, Prod.ext_iff, and_true]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, axisSwap_apply, Prod.ext_iff] at h
      exact Prod.ext rfl h.2.2
    · intro a _
      rfl
  · rw [Int.card_Icc]
    omega

theorem ev_axis (r : ℕ) :
    ev r (rot60.trans axisSwap) + 1 = 2 ^ (((hex r).card + 2*r + 1)/2) := by
  have hg : rot60.trans axisSwap ∈ dSix :=
    mem_dSix.mpr (Or.inr ⟨rot60, rotN_mem_cSix 1, rfl⟩)
  have hsq (x : Site) (_ : x ∈ hex r) :
      rot60.trans axisSwap (rot60.trans axisSwap x) = x := by
    simp only [AddEquiv.trans_apply, rot60_apply, axisSwap_apply, Prod.ext_iff]
    omega
  rw [ev_plus_one, fixedCount_involution _ _ (maps_ball r _ hg) hsq,
    axis_ball_sites, Nat.add_assoc _ (2*r) 1]

theorem ev_mirror (r : ℕ) :
    ev r axisSwap + 1 = 2 ^ (((hex r).card + 2*(r/2) + 1)/2) := by
  have hg : axisSwap ∈ dSix := mem_dSix.mpr (Or.inr ⟨_, cSix_id, rfl⟩)
  rw [ev_plus_one, fixedCount_involution _ _ (maps_ball r _ hg) (fun _ _ => rfl),
    mirror_ball_sites, Nat.add_assoc _ (2*(r/2)) 1]

private theorem local_rotations (r : ℕ) :
    ev r (AddEquiv.refl Site) + 1 + 2 • (ev r rot60 + 1) +
      2 • (ev r (rotN 2) + 1) + (ev r (rotN 3) + 1) = localC r := by
  have hid : ev r (AddEquiv.refl Site) + 1 = 2 ^ (hex r).card :=
    (ev_plus_one r _).trans (fixedCount_id _)
  have hexp : 1 + ((hex r).card - 1)/2 = ((hex r).card + 1)/2 := by
    rw [hex_card]
    omega
  rw [hid, show rot60 = rotN 1 from rfl, ev_divisor r 1 6 (by decide) (by decide) rfl,
    ev_divisor r 2 3 (by decide) (by decide) rfl,
    ev_divisor r 3 2 (by decide) (by decide) rfl, hexp, hex_card]
  rfl

/-- The rotation-only numerator for all local structures. -/
theorem localSumC (r : ℕ) : (∑ g ∈ cSix, (ev r g + 1)) = localC r := by
  rw [groupSumC (fun g => ev r g + 1) (inverse_ev r)]
  exact local_rotations r

/-- The full dihedral numerator for all local structures. -/
theorem localSumD (r : ℕ) : (∑ g ∈ dSix, (ev r g + 1)) = localD r := by
  rw [groupSumD (fun g => ev r g + 1) (inverse_ev r) (conjugate_ev r),
    local_rotations, ev_mirror, ev_axis, hex_card, Nat.add_right_comm]
  rfl

end LEL
