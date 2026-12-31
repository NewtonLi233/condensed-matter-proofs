import LEL.Translations
import LEL.Hexagon
import LEL.Symmetry

/-!
# Canonical placements of translation classes

For a symmetry `g` and a nonempty support `A`, a translation `t` with
`g A = A + t` is unique. After translating the support by `w`, the
translation becomes `t + g w - w`. The six predicates here select
representatives in the corresponding classes of offsets.
-/

namespace LEL

open Finset

def stepE : Site := (1, 0)
def stepF : Site := (0, 1)

def fits (r : ℕ) (A : Patch) (v : Site) : Prop := shift A v ⊆ hex r

def Canonical (r : ℕ) (g : Sym) (Q : Patch → Prop) : Prop :=
  ∀ A : Patch, A.Nonempty → A ⊆ hex r → Translates (A.image g) A →
    ∃! B : Patch, Translates A B ∧ B ⊆ hex r ∧ Q B

def canonId (r : ℕ) (B : Patch) : Prop :=
  ¬ fits r B stepE ∧ ¬ fits r B stepF ∧ ¬ fits r B (stepF - stepE)

def canon60 (B : Patch) : Prop := B.image rot60 = B

def canon120 (B : Patch) : Prop :=
  B.image (rotN 2) = B ∨ B.image (rotN 2) = shift B stepE ∨
    B.image (rotN 2) = shift B (-stepE)

def canon180 (B : Patch) : Prop :=
  B.image (rotN 3) = B ∨ B.image (rotN 3) = shift B stepE ∨
    B.image (rotN 3) = shift B stepF ∨ B.image (rotN 3) = shift B (stepF - stepE)

def canonAxis (r : ℕ) (B : Patch) : Prop :=
  B.image (rot60.trans axisSwap) = B ∧ ¬ fits r B stepE

def canonSwap (r : ℕ) (B : Patch) : Prop :=
  (B.image axisSwap = B ∨ B.image axisSwap = shift B (stepE - stepF)) ∧
    ¬ fits r B stepE

theorem fits_iff (r : ℕ) (A : Patch) (v : Site) :
    fits r A v ↔ ∀ x ∈ A, x + v ∈ hex r := by
  constructor
  · intro h x hx
    exact h (mem_image_of_mem _ hx)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact h x hx

theorem fits_shift_iff (r : ℕ) (A : Patch) (u v : Site) :
    fits r (shift A u) v ↔ fits r A (u + v) := by
  rw [fits, fits, shift_add]

theorem shift_inj {A : Patch} (ha : A.Nonempty) {u v : Site}
    (h : shift A u = shift A v) : u = v := by
  have hle (p : Site → ℤ) (hp : ∀ x y, p (x + y) = p x + p y)
      (i j : Site) (e : shift A i = shift A j) : p i ≤ p j := by
    obtain ⟨x, hx, hm⟩ := exists_max_image A p ha
    have hmem : x + i ∈ shift A j := by
      rw [← e]
      exact mem_image_of_mem _ hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hmem
    have he' := congrArg p he
    rw [hp, hp] at he'
    have := hm y hy
    omega
  apply Prod.ext
  · exact le_antisymm (hle Prod.fst Prod.fst_add _ _ h) (hle Prod.fst Prod.fst_add _ _ h.symm)
  · exact le_antisymm (hle Prod.snd Prod.snd_add _ _ h) (hle Prod.snd Prod.snd_add _ _ h.symm)

theorem image_shift (A : Patch) (g : Sym) (v : Site) :
    (shift A v).image g = shift (A.image g) (g v) := by
  simp only [shift, image_image, Function.comp_def, map_add]

theorem shift_image_iff {A : Patch} {g : Sym} {t : Site}
    (ha : A.Nonempty) (ht : A.image g = shift A t) (w u : Site) :
    (shift A w).image g = shift (shift A w) u ↔ t + g w = w + u := by
  rw [image_shift, ht, shift_add, shift_add]
  exact ⟨shift_inj ha, congrArg (shift A)⟩

theorem shift_fixed_iff {A : Patch} {g : Sym} {t : Site}
    (ha : A.Nonempty) (ht : A.image g = shift A t) (w : Site) :
    (shift A w).image g = shift A w ↔ t + g w = w := by
  simpa only [shift_zero, add_zero] using shift_image_iff ha ht w 0

end LEL
