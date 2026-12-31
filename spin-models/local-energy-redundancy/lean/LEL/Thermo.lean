import LEL.Kernel

/-!
# Periodic thermodynamic limit and arbitrary finite periodic cells

Every torus configuration repeats on all integer multiples of its period
with exactly the same energy per site. Thus uniform convergence of these
energy densities to zero forces every finite-period total to vanish.
Conversely the translation-class criterion cancels the total on every
finite abelian group, even with a non-surjective lattice homomorphism.
-/

noncomputable section
namespace LEL
open Finset
variable {S : Patch}

section Average

variable {P Q : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q]

/-- A surjective homomorphism sends the uniform distribution to the uniform
    distribution. Sum over both the lifted point and a translation in Q. -/
theorem average_pullback (π : P →+ Q) (hπ : Function.Surjective π) (u : Q → ℝ) :
    (∑ x : P, u (π x)) / (Fintype.card P : ℝ) =
      (∑ y : Q, u y) / (Fintype.card Q : ℝ) := by
  have h₁ (y : Q) : (∑ x : P, u (π x + y)) = ∑ x : P, u (π x) := by
    obtain ⟨z,rfl⟩ := hπ y
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => congrArg u (map_add π x z).symm)
  have h₂ (x : P) : (∑ y : Q, u (π x + y)) = ∑ y : Q, u y :=
    Fintype.sum_equiv (Equiv.addLeft (π x)) _ _ (fun _ => rfl)
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc
    _ = ∑ y : Q, ∑ x : P, u (π x + y) := by
      simp only [h₁, sum_const, card_univ, nsmul_eq_mul]
      exact mul_comm _ _
    _ = ∑ x : P, ∑ y : Q, u (π x + y) := sum_comm
    _ = _ := by
      simp only [h₂, sum_const, card_univ, nsmul_eq_mul]
      exact mul_comm _ _

end Average

section Period

variable {n m : ℕ}

/-- Both axial periods have length n+1. -/
theorem torus_card (n : ℕ) : Fintype.card (Torus n) = (n+1)^2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem proj_surjective (n : ℕ) : Function.Surjective (proj n) := by
  rintro ⟨a,b⟩
  refine ⟨(a.val, b.val), ?_⟩
  change (((a.val : ℤ) : ZMod (n+1)), ((b.val : ℤ) : ZMod (n+1))) = (a,b)
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Reduce a larger periodic cell modulo the original period in both coordinates. -/
def periodMap (h : n+1 ∣ m+1) : Torus m →+ Torus n :=
  let d := (ZMod.castHom h (ZMod (n+1))).toAddMonoidHom
  d.prodMap d

theorem periodMap_proj (h : n+1 ∣ m+1) (a : Site) :
    periodMap h (proj m a) = proj n a := by
  let d := ZMod.castHom h (ZMod (n+1))
  exact Prod.ext (map_intCast d a.1) (map_intCast d a.2)

theorem periodMap_surjective (h : n+1 ∣ m+1) : Function.Surjective (periodMap h) := by
  intro x
  obtain ⟨a,rfl⟩ := proj_surjective n x
  exact ⟨proj m a, periodMap_proj h a⟩

/-- Periodically repeat a specified set of up spins. -/
def repeatConfig (h : n+1 ∣ m+1) (σ : Finset (Torus n)) : Finset (Torus m) :=
  univ.filter (fun x => periodMap h x ∈ σ)

theorem window_repeat (S : Patch) (h : n+1 ∣ m+1) (σ : Finset (Torus n)) (x : Torus m) :
    window S m (repeatConfig h σ) x = window S n σ (periodMap h x) := by
  apply Subtype.ext
  ext a
  simp only [window, repeatConfig, mem_filter, mem_univ, true_and, map_add, periodMap_proj]

/-- The density is unchanged by periodic repetition, including small periods
    on which several sites of S project to the same spin. -/
theorem density_repeat (f : Land S) (h : n+1 ∣ m+1) (σ : Finset (Torus n)) :
    total f m (repeatConfig h σ) / (Fintype.card (Torus m) : ℝ) =
      total f n σ / (Fintype.card (Torus n) : ℝ) := by
  simp only [total, window_repeat]
  exact average_pullback _ (periodMap_surjective h) (fun y => f (window S n σ y))

/-- An arbitrarily large period containing an integral number of repeats. -/
theorem larger_multiple (n N : ℕ) : ∃ m : ℕ, N < m ∧ n+1 ∣ m+1 := by
  refine ⟨n + (n+1)*(N+1), ?_, ⟨N+2, ?_⟩⟩
  · have h := Nat.mul_le_mul_right (N+1) (show 1 ≤ n+1 by omega)
    omega
  · rw [show N+2 = (N+1)+1 by omega, Nat.mul_succ (n+1) (N+1)]
    omega

/-- A nonzero total on one separating cell gives a fixed nonzero magnitude of
    the energy per site on an unbounded sequence of periodic systems. -/
theorem repeating_density_gap (f : Land S) (hf : ¬NullEnergy f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ m : ℕ, N < m ∧
      ∃ τ : Finset (Torus m), |total f m τ / (Fintype.card (Torus m) : ℝ)| = ε := by
  obtain ⟨k,hk⟩ := exists_separating S
  have hfail : ¬∀ σ, total f k σ = 0 := fun h => hf ((single_torus_test f hk).mpr h)
  obtain ⟨σ,hσ⟩ := not_forall.mp hfail
  refine ⟨|total f k σ / (Fintype.card (Torus k) : ℝ)|,
    abs_pos.mpr (div_ne_zero hσ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), ?_⟩
  intro N
  obtain ⟨l,hl,hd⟩ := larger_multiple k N
  exact ⟨l,hl,repeatConfig hd σ,congrArg abs (density_repeat f hd σ)⟩

/-- Vanishing total at every period is equivalent to uniform vanishing of
    energy densities in the thermodynamic limit of periodic square cells. -/
theorem null_iff_thermodynamic (f : Land S) :
    NullEnergy f ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N < k →
      ∀ σ : Finset (Torus k), |total f k σ / (Fintype.card (Torus k) : ℝ)| < ε := by
  constructor
  · intro hf ε hε
    refine ⟨0, fun k _ σ => ?_⟩
    rwa [hf k σ, zero_div, abs_zero]
  · intro h
    by_contra hf
    obtain ⟨ε,hε,hgap⟩ := repeating_density_gap f hf
    obtain ⟨N,hN⟩ := h ε hε
    obtain ⟨l,hl,τ,hτ⟩ := hgap N
    exact (ne_of_lt (hN l hl τ)) hτ

end Period

section Quotient

variable {P : Type*} [AddCommGroup P] [DecidableEq P]

/-- A general periodic cell, described by a lattice homomorphism to P. -/
def quotientWindow (S : Patch) (π : Site →+ P) (σ : Finset P) (x : P) : Pattern S :=
  ⟨S.filter (fun a => x + π a ∈ σ), mem_powerset.mpr (filter_subset _ _)⟩

def quotientPlace (π : Site →+ P) (A : Patch) (x : P) : Finset P :=
  A.image (fun a => x + π a)

theorem subset_quotientWindow (π : Site →+ P) (A : Pattern S) (σ : Finset P) (x : P) :
    A.val ⊆ (quotientWindow S π σ x).val ↔ quotientPlace π A.val x ⊆ σ := by
  constructor
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (h ha)).2
  · intro h a ha
    exact mem_filter.mpr ⟨inside A ha, h (mem_image_of_mem _ ha)⟩

theorem quotientPlace_shift (π : Site →+ P) (A : Patch) (x : P) (v : Site) :
    quotientPlace π (shift A v) x = quotientPlace π A (x + π v) := by
  simp only [quotientPlace, shift, image_image, Function.comp_def, map_add]
  congr 1
  funext a
  rw [add_comm (π a) (π v), add_assoc]

variable [Fintype P]

def quotientTotal (f : Land S) (π : Site →+ P) (σ : Finset P) : ℝ :=
  ∑ x : P, f (quotientWindow S π σ x)

theorem quotientTotal_expand (c : Land S) (π : Site →+ P) (σ : Finset P) :
    quotientTotal (expand S c) π σ =
      ∑ A : Pattern S, ∑ x : P, if quotientPlace π A.val x ⊆ σ then c A else 0 := by
  unfold quotientTotal
  simp only [expand_apply, subset_quotientWindow]
  exact sum_comm

/-- Every displacement cancels on all finite abelian period cells.
    The homomorphism need not be surjective or separate the patch. -/
theorem NullEnergy.quotient {f : Land S} (hf : NullEnergy f)
    (π : Site →+ P) (σ : Finset P) : quotientTotal f π σ = 0 := by
  let c := (expansion S).symm f
  have hbal : balanced c := (null_iff_balanced c).mp (by rwa [show expand S c = f from expand_coeff f])
  let F := fun A : Patch => ∑ x : P, if quotientPlace π A x ⊆ σ then (1 : ℝ) else 0
  have hinv (A B : Patch) (h : Translates A B) : F A = F B := by
    obtain ⟨v,rfl⟩ := h
    symm
    exact Fintype.sum_equiv (Equiv.addRight (π v)) _ _ (fun x =>
      congrArg (fun U => if U ⊆ σ then (1 : ℝ) else 0) (quotientPlace_shift π A x v))
  rw [← show expand S c = f from expand_coeff f, quotientTotal_expand]
  refine Eq.trans ?_ (sum_class_zero hbal F hinv)
  apply sum_congr rfl
  intro A _
  simp only [F, mul_sum, mul_ite, mul_one, mul_zero]

end Quotient

/-- Testing all finite quotients and testing square tori give identical kernels. -/
theorem null_iff_finite_quotients (f : Land S) :
    NullEnergy f ↔
      ∀ (P : Type) [AddCommGroup P] [DecidableEq P] [Fintype P] (π : Site →+ P),
        Function.Surjective π → ∀ σ : Finset P, quotientTotal f π σ = 0 := by
  constructor
  · intro h P _ _ _ π _ σ
    exact h.quotient π σ
  · intro h n σ
    exact h (Torus n) (proj n) (proj_surjective n) σ

end LEL
