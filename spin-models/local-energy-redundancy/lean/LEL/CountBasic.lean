import LEL.CountDefs
import LEL.CanonDefs
import LEL.Fixed

/-!
# Exact arithmetic on nonempty supports

The trace differences are signed. We first prove inclusion-exclusion
and transport lemmas with values in the integers. No truncated natural
subtraction enters the calculation.
-/

noncomputable section
namespace LEL.Count
open Finset
open scoped Classical

def cnt (r : ℕ) (P : Patch → Prop) : ℤ := countNE (hex r) P

def inDir (r : ℕ) (v : Site) (A : Patch) : Prop := fits r A v

def moved (g : Sym) (v : Site) (A : Patch) : Prop := A.image g = shift A v

def held (g : Sym) (A : Patch) : Prop := A.image g = A

theorem cnt_congr (r : ℕ) {P Q : Patch → Prop}
    (h : ∀ A, A.Nonempty → A ⊆ hex r → (P A ↔ Q A)) : cnt r P = cnt r Q := by
  have e : (((hex r).powerset.erase ∅).filter P) = (((hex r).powerset.erase ∅).filter Q) := by
    apply filter_congr
    intro A hA
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hA
    exact h A (nonempty_iff_ne_empty.mpr h₁) (mem_powerset.mp h₂)
  exact congrArg (fun t : Finset Patch => (t.card : ℤ)) e

theorem cnt_or (r : ℕ) (P Q : Patch → Prop) :
    cnt r (fun A => P A ∨ Q A) =
      cnt r P + cnt r Q - cnt r (fun A => P A ∧ Q A) := by
  let B : (Patch → Prop) → Finset Patch := fun p => ((hex r).powerset.erase ∅).filter p
  have eu : B P ∪ B Q = B (fun A => P A ∨ Q A) := by
    ext A
    simp only [B, mem_union, mem_filter, and_or_left]
  have ei : B P ∩ B Q = B (fun A => P A ∧ Q A) := by
    ext A
    simp only [B, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩
  have h := card_union_add_card_inter (B P) (B Q)
  rw [eu, ei] at h
  have eq : ∀ p, cnt r p = ((B p).card : ℤ) := fun _ => rfl
  simp only [eq]
  omega

private theorem cnt_none (r : ℕ) (P : Patch → Prop)
    (h : ∀ A, A.Nonempty → P A → False) : cnt r P = 0 := by
  unfold cnt countNE
  rw [Nat.cast_eq_zero, card_eq_zero]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨A, hp⟩
  obtain ⟨ha, hb⟩ := mem_filter.mp hp
  exact h A (nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1) hb

theorem cnt_disj (r : ℕ) (P Q : Patch → Prop)
    (h : ∀ A, A.Nonempty → P A → Q A → False) :
    cnt r (fun A => P A ∨ Q A) = cnt r P + cnt r Q := by
  rw [cnt_or]
  rw [cnt_none r (fun A => P A ∧ Q A) (fun A ha hh => h A ha hh.1 hh.2), sub_zero]

theorem cnt_drop (r : ℕ) (P Q : Patch → Prop) :
    cnt r P - cnt r (fun A => P A ∧ ¬Q A) = cnt r (fun A => P A ∧ Q A) := by
  have e : cnt r P = cnt r (fun A => (P A ∧ Q A) ∨ (P A ∧ ¬Q A)) := by
    apply cnt_congr
    intro A _ _
    exact ⟨fun p => (em (Q A)).imp (And.intro p) (And.intro p),
      fun h => h.elim And.left And.left⟩
  rw [cnt_disj _ _ _ (fun _ _ a b => b.2 a.2)] at e
  omega

theorem cnt_fixed (r : ℕ) (P : Patch → Prop) (T : Patch) (f : Site → Site)
    (h : ∀ A, (A ⊆ hex r ∧ P A) ↔ (A ⊆ T ∧ A.image f = A)) :
    cnt r P = (fixedCount T f : ℤ) - 1 := by
  let M := T.powerset.filter (fun A => A.image f = A)
  have hM : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), image_empty _⟩
  have e : (((hex r).powerset.erase ∅).filter P) = M.erase ∅ := by
    ext A
    simp only [M, mem_filter, mem_erase, mem_powerset, and_assoc, h A]
  have hc : countNE (hex r) P + 1 = fixedCount T f :=
    (congrArg (fun t : Finset Patch => t.card + 1) e).trans (card_erase_add_one hM)
  unfold cnt
  omega

theorem cnt_subsets (r : ℕ) (P : Patch → Prop) (T : Patch)
    (h : ∀ A, (A ⊆ hex r ∧ P A) ↔ A ⊆ T) :
    cnt r P = (2 : ℤ) ^ T.card - 1 := by
  rw [cnt_fixed r P T id (by intro A; simp only [image_id, and_true, h A]),
    fixedCount_id, Nat.cast_pow, Nat.cast_ofNat]

theorem cnt_bij (r : ℕ) (P Q : Patch → Prop) (u v : Site → Site)
    (hvu : Function.LeftInverse v u) (huv : Function.LeftInverse u v)
    (hp : ∀ A, A ⊆ hex r → P A → A.image u ⊆ hex r ∧ Q (A.image u))
    (hq : ∀ A, A ⊆ hex r → Q A → A.image v ⊆ hex r ∧ P (A.image v)) :
    cnt r P = cnt r Q := by
  unfold cnt
  apply congrArg (fun n : ℕ => (n : ℤ))
  unfold countNE
  refine card_nbij' (fun A => A.image u) (fun A => A.image v) ?_ ?_ ?_ ?_
  · intro A ha
    simp only [mem_filter, mem_erase, mem_powerset, and_assoc, Ne, image_eq_empty] at ha ⊢
    exact ⟨ha.1, hp _ ha.2.1 ha.2.2⟩
  · intro A ha
    simp only [mem_filter, mem_erase, mem_powerset, and_assoc, Ne, image_eq_empty] at ha ⊢
    exact ⟨ha.1, hq _ ha.2.1 ha.2.2⟩
  · intro A _
    simp only [image_image, hvu.id, image_id]
  · intro A _
    simp only [image_image, huv.id, image_id]

theorem image_subset_hex (r : ℕ) (A : Patch) (g : Sym) (hg : g ∈ dSix) :
    A.image g ⊆ hex r ↔ A ⊆ hex r := by
  rw [image_subset_iff]
  exact ⟨fun h x hx => (hex_mem r x).mpr
    ((dSix_preserves g hg x r).mp ((hex_mem r _).mp (h x hx))),
    fun h x hx => (hex_mem r _).mpr
      ((dSix_preserves g hg x r).mpr ((hex_mem r _).mp (h hx)))⟩

theorem cnt_symm (r : ℕ) (k : Sym) (hk : k ∈ dSix) (P Q : Patch → Prop)
    (h : ∀ A, Q (A.image k) ↔ P A) : cnt r P = cnt r Q := by
  apply cnt_bij r P Q k k.symm k.symm_apply_apply k.apply_symm_apply
  · intro A hA hp
    exact ⟨(image_subset_hex r A k hk).mpr hA, (h _).mpr hp⟩
  · intro A hA hq
    have e : (A.image k.symm).image k = A := by
      simp only [image_image, show k ∘ k.symm = id from funext k.apply_symm_apply, image_id]
    exact ⟨(image_subset_hex r _ k hk).mp (by rwa [e]), (h _).mp (by rwa [e])⟩

theorem fits_image (r : ℕ) (A : Patch) (k : Sym) (hk : k ∈ dSix) (u : Site) :
    fits r (A.image k) (k u) ↔ fits r A u := by
  rw [fits, ← image_shift, image_subset_hex r _ k hk]
  rfl

theorem cnt_moved_symm (r : ℕ) (k : Sym) (hk : k ∈ dSix) (g j : Sym)
    (u v : Site) (hu : k u = v) (hc : ∀ p, j (k p) = k (g p)) :
    cnt r (moved g u) = cnt r (moved j v) := by
  subst v
  apply cnt_symm r k hk
  intro A
  have hh : (A.image k).image j = (A.image g).image k := by
    rw [image_image, image_image, show j ∘ k = k ∘ g from funext hc]
  rw [moved, moved, hh, ← image_shift]
  exact (image_injective k.injective).eq_iff

theorem moved_fits {r : ℕ} {A : Patch} {g : Sym} {u : Site} (hg : g ∈ dSix)
    (ha : A ⊆ hex r) (hm : moved g u A) : fits r A u := by
  rw [fits, ← show A.image g = shift A u from hm]
  exact (image_subset_hex r A g hg).mpr ha

theorem moved_ne {A : Patch} {g : Sym} {u v : Site} (ha : A.Nonempty)
    (huv : u ≠ v) (hu : moved g u A) (hv : moved g v A) : False :=
  huv (shift_inj ha (hu.symm.trans hv))

theorem held_ne {A : Patch} {g : Sym} {v : Site} (ha : A.Nonempty)
    (hv : v ≠ 0) (h₀ : held g A) (h : moved g v A) : False :=
  hv (shift_inj ha (h.symm.trans (h₀.trans (shift_zero _).symm)))

theorem moved_affine (A : Patch) (g : Sym) (u : Site) (f : Site → Site)
    (hf : ∀ p, f p = g p - u) : moved g u A ↔ A.image f = A := by
  have e : A.image f = shift (A.image g) (-u) := by
    rw [shift, image_image, show f = (fun x : Site => x + -u) ∘ g from
      funext (fun p => (hf p).trans (sub_eq_add_neg _ _))]
  rw [e, moved]
  constructor
  · intro h
    rw [h, shift_add, add_neg_cancel, shift_zero]
  · intro h
    have he := congrArg (fun B => shift B u) h
    simpa only [shift_add, neg_add_cancel, shift_zero] using he

end LEL.Count
