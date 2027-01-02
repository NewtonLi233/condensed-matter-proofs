import Stripe.KGasDefs
import Stripe.BoxPeriodic
import Mathlib.Algebra.Ring.Periodic

/-!
# The three-color quotient of the triangular lattice

Equality of up- and down-triangle counts first forces diagonal invariance.
The common counts then force period three along a row. This identifies the
entire configuration with a subset of the three colors, on both the lattice
and compatible periodic quotients.
-/
noncomputable section
namespace Stripe
open Finset

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {η : Site → ℝ} {m : ℕ}

theorem kColor_rep (q : ZMod 3) : kColor ((q.val:ℤ),0) = q := by
  simp [kColor,ZMod.natCast_zmod_val]

theorem kOcc_binary (A : KMotif) : BinaryField (kOcc A) := by
  intro p
  unfold kOcc kLocalOcc
  split <;> simp

theorem kOcc_injective : Function.Injective kOcc := by
  intro A B h
  ext q
  have he := congrFun h ((q.val:ℤ),0)
  simp only [kOcc,kColor_rep,kLocalOcc] at he
  by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp [ha,hb] at he ⊢

theorem kOcc_three (A : KMotif) (q : ZMod 3) :
    kLocalOcc A q + kLocalOcc A (q+1) + kLocalOcc A (q-1) = (A.card:ℝ) := by
  have ht : (∑ i : ZMod 3, kLocalOcc A i) = (A.card:ℝ) := by
    unfold kLocalOcc
    rw [sum_boole]
    simp
  have hs : (∑ i : ZMod 3, kLocalOcc A (q+i)) = ∑ i, kLocalOcc A i :=
    Fintype.sum_equiv (Equiv.addLeft q) _ _ (fun _ => rfl)
  have hu : (univ : Finset (ZMod 3)) = {0,1,-1} := by decide
  rw [← ht,← hs,hu,sum_insert (by decide),sum_insert (by decide),sum_singleton,
    add_zero,← sub_eq_add_neg,add_assoc]

theorem kOcc_exact (A : KMotif) : triExact (kOcc A) (1,0) (0,1) A.card := by
  intro x
  have he : kColor (x+(1,0)) = kColor x + 1 := by simp [kColor]; ring
  have hg : kColor (x+(0,1)) = kColor x - 1 := by simp [kColor]; ring
  have hd : kColor (x+(1,0)+(0,1)) = kColor x := by simp [kColor]
  simp only [triUp,triDown,kOcc,he,hg,hd,kOcc_three,and_self]

theorem kColor_constant (h : triExact η (1,0) (0,1) m) (p q : Site)
    (he : kColor p = kColor q) : η p = η q := by
  have ht : Function.Periodic η (3,0) := by
    intro x
    have eq : ((1,0):Site)+(1,0)+(1,0) = (3,0) := by decide
    rw [← eq,← add_assoc,← add_assoc,h.period]
  have hd : Function.Periodic η (1,1) := by
    intro x
    have eq : ((1,0):Site)+(0,1) = (1,1) := by decide
    rw [← eq,← add_assoc,h.diag]
  have hdec : (3:ℤ) ∣ (p.1-p.2)-(q.1-q.2) := by
    have h0 : ((q.1-q.2 : ℤ):ZMod 3) = ((p.1-p.2:ℤ):ZMod 3) := by
      rw [Int.cast_sub,Int.cast_sub]; exact he.symm
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h0)
  obtain ⟨a,ha⟩ := hdec
  have hshift : q + (p.2-q.2) • ((1,1):Site) + a • ((3,0):Site) = p := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
      simp only [zsmul_eq_mul,Int.cast_id,mul_zero,add_zero,zero_add,mul_one] <;> omega
  exact (congrArg η hshift.symm).trans ((ht.zsmul a _).trans (hd.zsmul _ _))

theorem kField_classify (hη : BinaryField η) (h : triExact η (1,0) (0,1) m) :
    ∃ A ∈ kMotifs m, η = kOcc A := by
  let A := (univ : Finset (ZMod 3)).filter (fun q => η ((q.val:ℤ),0) = 1)
  have eq : η = kOcc A := by
    funext x
    have hx := kColor_constant h (((kColor x).val:ℤ),0) x (kColor_rep _)
    simp only [kOcc,kLocalOcc,A,mem_filter,mem_univ,true_and,hx]
    rcases hη x with e|e <;> simp [e]
  have he := (h 0).1
  rw [eq,(kOcc_exact A 0).1] at he
  exact ⟨A,kMotifs_mem.mpr (by exact_mod_cast he),eq⟩

omit [NeZero L] in
theorem kLiftOcc_red (hL : 3 ∣ L) (A : KMotif) (v : Site) :
    kLiftOcc hL A (red L v) = kOcc A v := by
  unfold kLiftOcc kOcc kColor red
  simp only [map_sub,map_intCast]

omit [NeZero L] in
theorem kLiftOcc_binary (hL : 3 ∣ L) (A : KMotif) : IsBinary (kLiftOcc hL A) := by
  intro p
  unfold kLiftOcc kLocalOcc
  split <;> simp

omit [NeZero L] in
theorem kLiftOcc_injective (hL : 3 ∣ L) : Function.Injective (kLiftOcc hL) := by
  intro A B h
  apply kOcc_injective
  funext x
  rw [← kLiftOcc_red hL,← kLiftOcc_red hL,h]

theorem red_surj_cell (p : Cell L) : ∃ x, red L x = p :=
  ⟨((p.1.val:ℤ),(p.2.val:ℤ)),by simp [red,ZMod.natCast_zmod_val]⟩

omit [NeZero L] in
theorem kTri_red (f : Cell L → ℝ) (x : Site) :
    triUp (periodicLift f) (1,0) (0,1) x = triUp f (1,0) (0,1) (red L x) ∧
    triDown (periodicLift f) (1,0) (0,1) x = triDown f (1,0) (0,1) (red L x) := by
  have he : red L (1,0) = (1,0) := by simp [red]
  have hg : red L (0,1) = (0,1) := by simp [red]
  simp only [triUp,triDown,periodicLift,red_add_box,he,hg,and_self]

theorem kTri_iff_lattice (f : Cell L → ℝ) (m : ℕ) :
    triExact f (1,0) (0,1) m ↔ triExact (periodicLift f) (1,0) (0,1) m := by
  constructor
  · intro h x
    rw [(kTri_red f x).1,(kTri_red f x).2]
    exact h _
  · intro h p
    obtain ⟨x,rfl⟩ := red_surj_cell p
    rw [← (kTri_red f x).1,← (kTri_red f x).2]
    exact h _

theorem kLiftOcc_loss (hL : 3 ∣ L) (A : KMotif) : kLoss (kLiftOcc hL A) A.card = 0 := by
  rw [kLoss_zero,kTri_iff_lattice]
  have he : periodicLift (kLiftOcc hL A) = kOcc A := funext (kLiftOcc_red hL A)
  rw [he]
  exact kOcc_exact A

theorem kFinite_classify (hL : 3 ∣ L) (hf : IsBinary f) (hl : kLoss f m = 0) :
    ∃ A ∈ kMotifs m, f = kLiftOcc hL A := by
  rw [kLoss_zero,kTri_iff_lattice] at hl
  obtain ⟨A,hA,he⟩ := kField_classify hf.periodicLift hl
  refine ⟨A,hA,?_⟩
  funext p
  obtain ⟨x,rfl⟩ := red_surj_cell p
  rw [kLiftOcc_red]
  exact congrFun he x

end Stripe
