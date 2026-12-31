import LEL.Model

/-!
# Seeing translations on one finite torus

If the torus projection separates differences of sites in S, equality of
two projected placements already forces a true lattice translation.
The lemma includes both empty supports and collapsed small periods.
-/
noncomputable section
namespace LEL
open Finset

def shift (A : Patch) (v : Site) : Patch := A.image (fun a => a + v)
def Translates (A B : Patch) : Prop := ∃ v, shift A v = B

@[simp] theorem shift_zero (A : Patch) : shift A 0 = A := by simp [shift]

theorem shift_add (A : Patch) (u v : Site) : shift (shift A u) v = shift A (u+v) := by
  simp only [shift, image_image, Function.comp_def, add_assoc]

theorem Translates.refl (A : Patch) : Translates A A := ⟨0, shift_zero A⟩

theorem Translates.symm {A B : Patch} (h : Translates A B) : Translates B A := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨-v, by simp [shift_add]⟩

theorem Translates.trans {A B C : Patch} (h : Translates A B) (h' : Translates B C) :
    Translates A C := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := h'
  exact ⟨u+v, (shift_add _ _ _).symm⟩

def place (n : ℕ) (A : Patch) (x : Torus n) : Finset (Torus n) :=
  A.image (fun a => x + proj n a)

@[simp] theorem place_zero (n : ℕ) (A : Patch) : place n A 0 = A.image (proj n) := by
  simp [place]

theorem place_shift (n : ℕ) (A : Patch) (x : Torus n) (v : Site) :
    place n (shift A v) x = place n A (x + proj n v) := by
  simp only [place, shift, image_image, Function.comp_def, map_add]
  congr 1
  funext a
  exact (add_comm (proj n a) (proj n v) ▸ (add_assoc x (proj n v) (proj n a)).symm :
    x + (proj n a + proj n v) = x + proj n v + proj n a)

theorem sum_places_eq {A B : Patch} (h : Translates A B) (n : ℕ)
    (f : Finset (Torus n) → ℝ) :
    (∑ x : Torus n, f (place n A x)) = ∑ x : Torus n, f (place n B x) := by
  obtain ⟨v,rfl⟩ := h
  symm
  exact Fintype.sum_equiv (Equiv.addRight (proj n v)) _ _
    (fun x => congrArg f (place_shift n A x v))

def Separates (S : Patch) (n : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    proj n (a-b) = proj n (c-d) → a-b = c-d

theorem cast_separates (n : ℕ) (a b : ℤ) (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n)
    (e : (a : ZMod (2*n+1)) = (b : ZMod (2*n+1))) : a = b := by
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b _).mp e)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem exists_separating (S : Patch) : ∃ n, Separates S n := by
  let R := S.sup (fun a => max (Int.natAbs a.1) (Int.natAbs a.2))
  have bd (a : Site) (h : a ∈ S) : a.1.natAbs ≤ R ∧ a.2.natAbs ≤ R :=
    max_le_iff.mp (le_sup (f := fun a : Site => max a.1.natAbs a.2.natAbs) h)
  refine ⟨2 * (2 * R), ?_⟩
  intro a ha b hb c hc d hd e
  have aa := bd a ha
  have bb := bd b hb
  have cc := bd c hc
  have dd := bd d hd
  apply Prod.ext
  · exact cast_separates (2*R) (a.1-b.1) (c.1-d.1) (by omega) (by omega) (congrArg Prod.fst e)
  · exact cast_separates (2*R) (a.2-b.2) (c.2-d.2) (by omega) (by omega) (congrArg Prod.snd e)

theorem placement_lifts {S A B : Patch} {n : ℕ} (sep : Separates S n)
    (ha : A ⊆ S) (hb : B ⊆ S) (x : Torus n) (e : place n A x = B.image (proj n)) :
    Translates A B := by
  classical
  by_cases hn : A.Nonempty
  · obtain ⟨a,ha'⟩ := hn
    have hp : ∀ p ∈ A, ∃ q ∈ B, proj n q = x + proj n p := by
      intro p hp
      apply mem_image.mp
      rw [← e]
      exact mem_image_of_mem _ hp
    obtain ⟨b,hb',e'⟩ := hp a ha'
    have match_sites (p : Site) (h : p ∈ A) (q : Site) (k : q ∈ B)
        (eq : proj n q = x + proj n p) : p + (b-a) = q := by
      have hdiff := sep q (hb k) b (hb hb') p (ha h) a (ha ha') (by
        rw [map_sub, map_sub, e', eq, add_sub_add_left_eq_sub])
      rw [← add_sub_assoc, ← sub_add_eq_add_sub, ← hdiff, sub_add_cancel]
    refine ⟨b-a, ?_⟩
    ext q
    constructor
    · intro h
      obtain ⟨p,hp',rfl⟩ := mem_image.mp h
      obtain ⟨z,k,eq⟩ := hp p hp'
      rwa [match_sites p hp' z k eq]
    · intro k
      have u : proj n q ∈ place n A x := by rw [e]; exact mem_image_of_mem _ k
      obtain ⟨p,h,eq⟩ := mem_image.mp u
      exact mem_image.mpr ⟨p,h,match_sites p h q k eq.symm⟩
  · have hem := not_nonempty_iff_eq_empty.mp hn
    subst A
    have eb : B = ∅ := by simpa [place] using e.symm
    exact ⟨0, by rw [shift_zero, eb]⟩

end LEL
