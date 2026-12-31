import LEL.Translations

/-!
# Exact kernel in monomial coordinates

A sum of local terms vanishes for every configuration iff the coefficients
in each lattice-translation class add to zero. A single separating torus
suffices to check this. The equivalence is independent of point symmetry.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

theorem subset_window {S : Patch} (n : ℕ) (A : Pattern S) (σ : Finset (Torus n)) (x : Torus n) :
    A.val ⊆ (window S n σ x).val ↔ place n A.val x ⊆ σ := by
  constructor
  · intro h z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (h hp)).2
  · intro h p hp
    exact mem_filter.mpr ⟨inside A hp, h (mem_image_of_mem _ hp)⟩

theorem total_expand {S : Patch} (c : Land S) (n : ℕ) (σ : Finset (Torus n)) :
    total (expand S c) n σ =
      ∑ A : Pattern S, ∑ x : Torus n, if place n A.val x ⊆ σ then c A else 0 := by
  unfold total
  simp only [expand_apply, subset_window]
  exact sum_comm

/-- The coefficient of a particular global support after summing all translations. -/
def globalCoeff {S : Patch} (c : Land S) (n : ℕ) (U : Finset (Torus n)) : ℝ :=
  ∑ A : Pattern S, ∑ x : Torus n, if place n A.val x = U then c A else 0

theorem global_expand {S : Patch} (c : Land S) (n : ℕ) (σ : Finset (Torus n)) :
    (∑ U : Finset (Torus n), if U ⊆ σ then globalCoeff c n U else 0) =
      total (expand S c) n σ := by
  rw [total_expand]
  simp only [globalCoeff, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (place n A.val x)]
  · simp
  · intro U _ h
    simp [Ne.symm h]
  · simp

theorem globalCoeff_zero {S : Patch} (c : Land S) (n : ℕ)
    (h : ∀ σ, total (expand S c) n σ = 0) : globalCoeff c n = 0 := by
  apply subset_sums_injective (fun A : Finset (Torus n) => A) Function.injective_id
  intro σ
  rw [global_expand, h]
  simp

def multiplicity (n : ℕ) (A : Patch) : ℝ :=
  ∑ x : Torus n, if place n A x = A.image (proj n) then (1 : ℝ) else 0

theorem multiplicity_pos (n : ℕ) (A : Patch) : 0 < multiplicity n A := by
  unfold multiplicity
  apply sum_pos'
  · intro x _
    split <;> simp
  · exact ⟨0, mem_univ _, by simp⟩

def balanced {S : Patch} (c : Land S) : Prop :=
  ∀ A : Pattern S, (∑ B : Pattern S, if Translates B.val A.val then c B else 0) = 0

theorem globalCoeff_class {S : Patch} (c : Land S) {n : ℕ} (h : Separates S n)
    (A : Pattern S) :
    globalCoeff c n (A.val.image (proj n)) =
      (∑ B : Pattern S, if Translates B.val A.val then c B else 0) * multiplicity n A.val := by
  unfold globalCoeff
  rw [sum_mul]
  apply sum_congr rfl
  intro B _
  by_cases hb : Translates B.val A.val
  · rw [if_pos hb]
    have ht := sum_places_eq hb n (fun U => if U = A.val.image (proj n) then c B else 0)
    rw [ht]
    simp only [multiplicity, mul_sum, mul_ite, mul_one, mul_zero]
  · rw [if_neg hb, zero_mul]
    apply sum_eq_zero
    intro x _
    exact if_neg fun e => hb (placement_lifts h (inside B) (inside A) x e)

theorem balanced_of_period {S : Patch} (c : Land S) {n : ℕ} (hs : Separates S n)
    (h : ∀ σ, total (expand S c) n σ = 0) : balanced c := by
  intro A
  have e := congrFun (globalCoeff_zero c n h) (A.val.image (proj n))
  rw [globalCoeff_class c hs A] at e
  exact (mul_eq_zero.mp e).resolve_right (multiplicity_pos n _).ne'

/-- A reindexing lemma for sums partitioned by a finite-valued key. -/
theorem sum_by_key {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (key : ι → κ) (w : ι → ℝ) :
    (∑ a ∈ univ.image key, ∑ b, if key b = a then w b else 0) = ∑ b, w b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_eq_single (key b)]
  · simp
  · intro a _ ha
    exact if_neg (Ne.symm ha)
  · exact fun h => False.elim (h (mem_image_of_mem key hb))

def tkey {S : Patch} (A : Pattern S) : Finset (Pattern S) :=
  univ.filter (fun B => Translates B.val A.val)

theorem tkey_eq {S : Patch} (B A : Pattern S) :
    tkey B = tkey A ↔ Translates B.val A.val := by
  constructor
  · intro e
    have h : B ∈ tkey B := mem_filter.mpr ⟨mem_univ _, Translates.refl _⟩
    rw [e] at h
    exact (mem_filter.mp h).2
  · intro h
    ext C
    simp only [tkey, mem_filter, mem_univ, true_and]
    exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

theorem sum_class_zero {S : Patch} {c : Land S} (h : balanced c)
    (F : Patch → ℝ) (hf : ∀ A B, Translates A B → F A = F B) :
    (∑ A : Pattern S, c A * F A.val) = 0 := by
  rw [← sum_by_key tkey]
  apply sum_eq_zero
  intro a ha
  obtain ⟨A,_,rfl⟩ := mem_image.mp ha
  refine Eq.trans ?_ ((congrArg (· * F A.val) (h A)).trans (zero_mul _))
  rw [sum_mul]
  apply sum_congr rfl
  intro B _
  simp only [tkey_eq]
  by_cases ht : Translates B.val A.val
  · rw [if_pos ht, if_pos ht, hf _ _ ht]
  · simp [ht]

theorem null_of_balanced {S : Patch} {c : Land S} (h : balanced c) : NullEnergy (expand S c) := by
  intro n σ
  let F : Patch → ℝ := fun A => ∑ x : Torus n, if place n A x ⊆ σ then (1 : ℝ) else 0
  have hi (A B : Patch) (e : Translates A B) : F A = F B :=
    sum_places_eq e n (fun U => if U ⊆ σ then (1 : ℝ) else 0)
  rw [total_expand]
  refine Eq.trans ?_ (sum_class_zero h F hi)
  apply sum_congr rfl
  intro A _
  simp only [F, mul_sum, mul_ite, mul_one, mul_zero]

theorem null_iff_balanced {S : Patch} (c : Land S) :
    NullEnergy (expand S c) ↔ balanced c := by
  obtain ⟨n,hn⟩ := exists_separating S
  exact ⟨fun h => balanced_of_period c hn (h n), null_of_balanced⟩

theorem single_torus_test {S : Patch} (f : Land S) {n : ℕ} (h : Separates S n) :
    NullEnergy f ↔ ∀ σ, total f n σ = 0 := by
  rw [← expand_coeff f]
  exact ⟨fun t => t _, fun t => null_of_balanced (balanced_of_period _ h t)⟩

end LEL
