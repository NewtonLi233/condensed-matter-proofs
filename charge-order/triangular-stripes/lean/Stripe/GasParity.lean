import Stripe.GasRigidity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# The four-site parity quotient

A period-two binary gas on an even square torus is exactly the pullback of
a unique subset of the four parity classes. This includes the side-two torus.
-/
noncomputable section
namespace Stripe
open Finset

variable {L : ℕ} [NeZero L]

def parity (hL : 2 ∣ L) : Cell L →+ Cell 2 where
  toFun p := (ZMod.castHom hL (ZMod 2) p.1, ZMod.castHom hL (ZMod 2) p.2)
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,map_add, Prod.mk_add_mk]

omit [NeZero L] in
theorem parity_surjective (hL : 2 ∣ L) : Function.Surjective (parity hL) := by
  rintro ⟨x,y⟩
  refine ⟨((x.val:ZMod L),(y.val:ZMod L)),?_⟩
  change (ZMod.castHom hL (ZMod 2) _,ZMod.castHom hL (ZMod 2) _) = _
  rw [map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem kernel_axis (hL : 2 ∣ L) (x : ZMod L) (hx : ZMod.castHom hL (ZMod 2) x = 0) :
    ∃ n : ℕ, (n : ZMod L) * 2 = x := by
  have h : ((x.val : ℕ):ZMod 2) = 0 := by
    rw [← map_natCast (ZMod.castHom hL (ZMod 2)),ZMod.natCast_zmod_val,hx]
  obtain ⟨n,hn⟩ := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp h
  refine ⟨n,?_⟩
  rw [mul_comm, ← Nat.cast_ofNat (R := ZMod L) (n := 2), ← Nat.cast_mul, ← hn,
    ZMod.natCast_zmod_val]

omit [NeZero L] in
theorem periodic_nsmul (f : Cell L → ℝ) (v : Cell L)
    (hv : ∀ p, f (p+v) = f p) (p : Cell L) (n : ℕ) : f (p+n • v) = f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,← add_assoc,hv,ih]

theorem periodTwo_same {f : Cell L → ℝ} (hp : periodTwo f)
    (hL : 2 ∣ L) (p q : Cell L) (h : parity hL p = parity hL q) : f p = f q := by
  have h0 : parity hL (p-q) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨n,hn⟩ := kernel_axis hL (p-q).1 (congrArg Prod.fst h0)
  obtain ⟨m,hm⟩ := kernel_axis hL (p-q).2 (congrArg Prod.snd h0)
  have he : n • ((2,0) : Cell L) + m • ((0,2) : Cell L) = p-q := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
      simp only [nsmul_eq_mul,mul_zero,add_zero,zero_add,hn,hm]
  have e : q + n • ((2,0) : Cell L) + m • ((0,2) : Cell L) = p := by
    rw [add_assoc,he,add_sub_cancel]
  rw [← e, periodic_nsmul f _ hp.2, periodic_nsmul f _ hp.1]

abbrev Motif := Finset (Cell 2)

def localOcc (A : Motif) (q : Cell 2) : ℝ := if q ∈ A then 1 else 0

def liftOcc (hL : 2 ∣ L) (A : Motif) (p : Cell L) : ℝ := localOcc A (parity hL p)

omit [NeZero L] in
theorem liftOcc_binary (hL : 2 ∣ L) (A : Motif) : IsBinary (liftOcc hL A) := by
  intro p
  unfold liftOcc localOcc
  split <;> simp

omit [NeZero L] in
theorem liftOcc_period (hL : 2 ∣ L) (A : Motif) : periodTwo (liftOcc hL A) := by
  have he : parity hL (2,0) = 0 := by
    change (ZMod.castHom hL (ZMod 2) 2,ZMod.castHom hL (ZMod 2) 0) = (0,0)
    rw [map_ofNat,map_zero]
    decide
  have hf : parity hL (0,2) = 0 := by
    change (ZMod.castHom hL (ZMod 2) 0,ZMod.castHom hL (ZMod 2) 2) = (0,0)
    rw [map_ofNat,map_zero]
    decide
  constructor <;> intro p <;> simp only [liftOcc,map_add,he,hf,add_zero]

omit [NeZero L] in
theorem liftOcc_injective (hL : 2 ∣ L) : Function.Injective (liftOcc hL) := by
  intro A B h
  ext q
  obtain ⟨p,rfl⟩ := parity_surjective hL q
  have e := congrFun h p
  simp only [liftOcc,localOcc] at e
  by_cases hA : parity hL p ∈ A <;> by_cases hB : parity hL p ∈ B <;>
    simp [hA,hB] at e ⊢

theorem periodTwo_iff_lift (hL : 2 ∣ L) {f : Cell L → ℝ} (hf : IsBinary f) :
    periodTwo f ↔ ∃ A : Motif, f = liftOcc hL A := by
  constructor
  · intro hp
    let U := (univ : Finset (Cell L)).filter (fun p => f p = 1)
    let A := U.image (parity hL)
    refine ⟨A,?_⟩
    funext p
    have hmem : parity hL p ∈ A ↔ f p = 1 := by
      constructor
      · intro h
        obtain ⟨q,hq,e⟩ := mem_image.mp h
        exact (periodTwo_same hp hL p q e.symm).trans (mem_filter.mp hq).2
      · intro h
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases hf p with h|h <;> simp [liftOcc,localOcc,hmem,h]
  · rintro ⟨A,rfl⟩
    exact liftOcc_period hL A

theorem parity_average (hL : 2 ∣ L) (g : Cell 2 → ℝ) :
    4 * (∑ p : Cell L, g (parity hL p)) = volume L * ∑ q : Cell 2, g q := by
  have hv : ((Fintype.card (Cell 2)) : ℝ) = 4 :=
    (volume_eq 2).trans (by norm_num)
  have h1 (q : Cell 2) : (∑ p : Cell L, g (parity hL p + q)) =
      ∑ p : Cell L, g (parity hL p) := by
    obtain ⟨v,rfl⟩ := parity_surjective hL q
    simpa only [map_add] using sum_shift (fun x => g (parity hL x)) v
  have h2 (p : Cell L) : (∑ q : Cell 2, g (parity hL p + q)) = ∑ q : Cell 2, g q :=
    Fintype.sum_equiv (Equiv.addLeft (parity hL p)) _ _ (fun _ => rfl)
  have h := (Finset.sum_comm (s := (univ : Finset (Cell 2)))
    (t := (univ : Finset (Cell L))) (f := fun q p => g (parity hL p+q)))
  simp only [h1,h2, Finset.sum_const,card_univ,nsmul_eq_mul,hv] at h
  exact h

theorem liftOcc_density (hL : 2 ∣ L) (A : Motif) :
    density (liftOcc hL A) = (A.card : ℝ)/4 := by
  have h := parity_average hL (localOcc A)
  have he : (∑ q : Cell 2, localOcc A q) = (A.card:ℝ) := by
    rw [show (∑ q : Cell 2, localOcc A q) =
      ∑ q : Cell 2, if q ∈ A then (1:ℝ) else 0 from rfl,Finset.sum_boole]
    simp
  rw [he] at h
  unfold density liftOcc
  rw [div_eq_div_iff (volume_pos L).ne' (by norm_num),mul_comm _ (4:ℝ),h,mul_comm]

end Stripe
